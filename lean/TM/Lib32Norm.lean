/-
TM.Lib32Norm: the norm clause of the kernel rules from the library model of Chip.Lib32 (see TM.Lib32Bridge), with one
condition for the long norms.
* `Sum32D`: a 32-bit sum (`Chip.Sum32`) with a bound D on the depth of its tree of roundings: every term passes through at
  most D roundings on its way into the sum.  `sum32D_err`: the error is then at most ((1 + 2^-23)^D - 1) times the sizes, plus
  2^-125 for every operation at the floor of the range.  A sum of N terms in the library's sense always has depth at most N
  (`Sum32.depth`), so the condition holds by itself for N <= D; a balanced tree over 2560 terms has depth 12 (`balanced_2560`).
* The library's norm, restated word for word from Chip/LibNorm.lean (copied unchanged to copies/Chip/LibNorm.lean,
  sha256 a04d08c7ec608b10d14b4179b986c06538be7b1d92aeaea45d7cb19c8550768b; it is not compiled here because it imports
  Chip.FloatSay, whose import closure is the whole chip, 140 modules and 29,108 lines): `OneOver`, `squares`, `FactorLines`,
  `LibFactor`, `EntryLines`, `LibNormG`, `LibNorm`; tools/libnorm_compare.py checks the text byte for byte.  The mean is modelled
  either as a division by N or as the product with the rounded inverse fl(1/N), as PyTorch does on a graphics card (`OneOver`);
  the derivation below counts that rounding.  For Qwen3-4B's norm (Qwen3RMSNorm) the value before the product with the weight,
  x * rsqrt(mean + eps) rounded to 16 bits, is what the kernel rules call `K.rms`; with the stored weights 0 (gain exactly 1)
  `LibNorm` gives that value.
-/
import TM.Lib32Bridge
import Chip.LibOp
import NetSem2.Bounds2

set_option maxRecDepth 100000

open scoped BigOperators
open NetSem NetSem2 B16

namespace TM.Lib32

open Chip

/-! ## 1. Sums with a bounded depth of roundings -/

/-- **A sum in 32 bits with at most k roundings on the way of every term into the sum**: `Chip.Sum32` with the depth of its tree
of roundings (a term rounded before it is added counts one rounding, every rounded addition one more) -/
inductive Sum32D (op : ℚ → ℚ → Prop) : ℕ → List ℚ → ℚ → Prop
  | none (k : ℕ) : Sum32D op k [] 0
  | one (k : ℕ) (t : ℚ) : Sum32D op k [t] t
  | prod {k : ℕ} {t y : ℚ} : op t y → Sum32D op (k + 1) [t] y
  | add {k : ℕ} {a b : List ℚ} {x y : ℚ} : Sum32D op k a x → Sum32D op k b y → Sum32D op k (a ++ b) (x + y)
  | radd {k : ℕ} {a b : List ℚ} {x y z : ℚ} : Sum32D op k a x → Sum32D op k b y → x ≠ 0 → y ≠ 0 → op (x + y) z →
      Sum32D op (k + 1) (a ++ b) z
  | order {k : ℕ} {a b : List ℚ} {x : ℚ} : a.Perm b → Sum32D op k a x → Sum32D op k b x
  | mono {k l : ℕ} {a : List ℚ} {x : ℚ} : k ≤ l → Sum32D op k a x → Sum32D op l a x

/-- a sum with a bounded depth is a sum in the library's sense -/
theorem Sum32D.sum32 {op : ℚ → ℚ → Prop} {k : ℕ} {ts : List ℚ} {s : ℚ} (h : Sum32D op k ts s) : Sum32 op ts s := by
  induction h with
  | none _ => exact Sum32.none
  | one _ t => exact Sum32.one t
  | prod hy => exact Sum32.prod hy
  | add _ _ iha ihb => exact Sum32.add iha ihb
  | radd _ _ x0 y0 hz iha ihb => exact Sum32.radd iha ihb x0 y0 hz
  | order p _ ih => exact Sum32.order p ih
  | mono _ _ ih => exact ih

theorem Sum32.nil_zero {op : ℚ → ℚ → Prop} {ts : List ℚ} {s : ℚ} (h : Sum32 op ts s) : ts = [] → s = 0 := by
  induction h with
  | none => intro _; rfl
  | one t => intro h; exact absurd h (List.cons_ne_nil t [])
  | prod _ => intro h; exact absurd h (List.cons_ne_nil _ [])
  | add _ _ iha ihb =>
    intro h
    obtain ⟨ha, hb⟩ := List.append_eq_nil_iff.mp h
    rw [iha ha, ihb hb, add_zero]
  | radd _ _ x0 _ _ iha _ =>
    intro h
    exact absurd (iha (List.append_eq_nil_iff.mp h).1) x0
  | order p _ ih =>
    intro h
    subst h
    exact ih p.eq_nil

/-- **every sum of the library has depth at most the number of its terms** -/
theorem Sum32.depth {op : ℚ → ℚ → Prop} {ts : List ℚ} {s : ℚ} (h : Sum32 op ts s) : Sum32D op ts.length ts s := by
  induction h with
  | none => exact Sum32D.none 0
  | one t => exact Sum32D.one 1 t
  | prod hy => exact Sum32D.prod (k := 0) hy
  | @add a b x y _ _ iha ihb =>
    rw [List.length_append]
    exact Sum32D.add (Sum32D.mono (by omega) iha) (Sum32D.mono (by omega) ihb)
  | @radd a b x y z ha hb x0 y0 hz iha ihb =>
    have la : 1 ≤ a.length := by
      rcases Nat.eq_zero_or_pos a.length with h0 | h0
      · exact absurd (Sum32.nil_zero ha (List.length_eq_zero_iff.mp h0)) x0
      · exact h0
    have lb : 1 ≤ b.length := by
      rcases Nat.eq_zero_or_pos b.length with h0 | h0
      · exact absurd (Sum32.nil_zero hb (List.length_eq_zero_iff.mp h0)) y0
      · exact h0
    rw [List.length_append, show a.length + b.length = (a.length + b.length - 1) + 1 by omega]
    exact Sum32D.radd (Sum32D.mono (by omega) iha) (Sum32D.mono (by omega) ihb) x0 y0 hz
  | order p _ ih =>
    rw [← p.length_eq]
    exact Sum32D.order p ih

/-- **a balanced tree over 2560 terms has depth 12**: the condition can be met (with every addition rounded) -/
theorem balanced_depth {op : ℚ → ℚ → Prop} (hop : ∀ x, ∃ y, op x y) :
    ∀ (k : ℕ) (ts : List ℚ), ts.length ≤ 2 ^ k → ∃ s, Sum32D op k ts s := by
  intro k
  induction k with
  | zero =>
    intro ts hl
    match ts, hl with
    | [], _ => exact ⟨0, Sum32D.none 0⟩
    | [t], _ => exact ⟨t, Sum32D.one 0 t⟩
    | _ :: _ :: _, h => simp at h
  | succ k ih =>
    intro ts hl
    obtain ⟨x, hx⟩ := ih (ts.take (2 ^ k)) (by rw [List.length_take]; omega)
    obtain ⟨y, hy⟩ := ih (ts.drop (2 ^ k)) (by rw [List.length_drop, pow_succ] at *; omega)
    have hsplit : ts.take (2 ^ k) ++ ts.drop (2 ^ k) = ts := List.take_append_drop _ _
    by_cases hx0 : x = 0
    · subst hx0
      refine ⟨y, ?_⟩
      have := Sum32D.add (Sum32D.mono (Nat.le_succ k) hx) (Sum32D.mono (Nat.le_succ k) hy)
      rwa [hsplit, zero_add] at this
    · by_cases hy0 : y = 0
      · subst hy0
        refine ⟨x, ?_⟩
        have := Sum32D.add (Sum32D.mono (Nat.le_succ k) hx) (Sum32D.mono (Nat.le_succ k) hy)
        rwa [hsplit, add_zero] at this
      · obtain ⟨z, hz⟩ := hop (x + y)
        refine ⟨z, ?_⟩
        have := Sum32D.radd hx hy hx0 hy0 hz
        rwa [hsplit] at this

theorem balanced_2560 {op : ℚ → ℚ → Prop} (hop : ∀ x, ∃ y, op x y) (ts : List ℚ) (hl : ts.length = 2560) :
    ∃ s, Sum32D op 12 ts s :=
  balanced_depth hop 12 ts (by rw [hl]; norm_num)

/-! ## 2. The error of a sum of bounded depth -/

/-- the bound of `sum32D_err` for depth k, n terms that are not 0, of sizes adding up to A -/
def errK (k n : ℕ) (A : ℚ) : ℚ :=
  ((1 + 1 / 2 ^ 23 : ℚ) ^ k - 1) * A + ((2 * n - 1 : ℕ) : ℚ) / 2 ^ 125 * (1 + 1 / 2 ^ 23 : ℚ) ^ k

theorem errK_nonneg (k n : ℕ) {A : ℚ} (hA : 0 ≤ A) : 0 ≤ errK k n A := by
  unfold errK
  have h1 := one_le_G k
  have h2 : (0 : ℚ) ≤ ((2 * n - 1 : ℕ) : ℚ) / 2 ^ 125 := by positivity
  have h3 := mul_nonneg (sub_nonneg.mpr h1) hA
  have h4 := mul_nonneg h2 (le_trans (by norm_num) h1)
  linarith

theorem errK_mono {k l n : ℕ} (h : k ≤ l) {A : ℚ} (hA : 0 ≤ A) : errK k n A ≤ errK l n A := by
  unfold errK
  have g1 : (1 + 1 / 2 ^ 23 : ℚ) ^ k ≤ (1 + 1 / 2 ^ 23 : ℚ) ^ l := G_mono h
  have t1 : ((1 + 1 / 2 ^ 23 : ℚ) ^ k - 1) * A ≤ ((1 + 1 / 2 ^ 23 : ℚ) ^ l - 1) * A := mul_le_mul_of_nonneg_right (by linarith) hA
  have t2 : ((2 * n - 1 : ℕ) : ℚ) / 2 ^ 125 * (1 + 1 / 2 ^ 23 : ℚ) ^ k ≤ ((2 * n - 1 : ℕ) : ℚ) / 2 ^ 125 * (1 + 1 / 2 ^ 23 : ℚ) ^ l :=
    mul_le_mul_of_nonneg_left g1 (by positivity)
  linarith

theorem errK_add (k na nb : ℕ) {A B : ℚ} (hA : 0 ≤ A) (hB : 0 ≤ B) : errK k na A + errK k nb B ≤ errK k (na + nb) (A + B) := by
  unfold errK
  have g0 := one_le_G k
  have c : ((2 * na - 1 : ℕ) : ℚ) + ((2 * nb - 1 : ℕ) : ℚ) ≤ ((2 * (na + nb) - 1 : ℕ) : ℚ) := by
    exact_mod_cast (show 2 * na - 1 + (2 * nb - 1) ≤ 2 * (na + nb) - 1 by omega)
  have t5 : (((2 * na - 1 : ℕ) : ℚ) + ((2 * nb - 1 : ℕ) : ℚ)) / 2 ^ 125 * (1 + 1 / 2 ^ 23 : ℚ) ^ k ≤
      ((2 * (na + nb) - 1 : ℕ) : ℚ) / 2 ^ 125 * (1 + 1 / 2 ^ 23 : ℚ) ^ k :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right c (by norm_num)) (le_trans (by norm_num) g0)
  have e : ((2 * na - 1 : ℕ) : ℚ) / 2 ^ 125 * (1 + 1 / 2 ^ 23 : ℚ) ^ k + ((2 * nb - 1 : ℕ) : ℚ) / 2 ^ 125 * (1 + 1 / 2 ^ 23 : ℚ) ^ k =
      (((2 * na - 1 : ℕ) : ℚ) + ((2 * nb - 1 : ℕ) : ℚ)) / 2 ^ 125 * (1 + 1 / 2 ^ 23 : ℚ) ^ k := by ring
  have e2 : ((1 + 1 / 2 ^ 23 : ℚ) ^ k - 1) * A + ((1 + 1 / 2 ^ 23 : ℚ) ^ k - 1) * B =
      ((1 + 1 / 2 ^ 23 : ℚ) ^ k - 1) * (A + B) := by ring
  linarith

theorem nz_pos_ofK {k : ℕ} {a : List ℚ} {x : ℚ} (e : |x - a.sum| ≤ errK k (Chip.nz a) (a.map abs).sum) (x0 : x ≠ 0) :
    1 ≤ Chip.nz a := by
  by_contra h
  have h0 : Chip.nz a = 0 := by omega
  obtain ⟨s1, s2⟩ := Chip.sizes_zero (Chip.nz_zero h0)
  rw [s1, s2, h0] at e
  unfold errK at e
  norm_num at e
  exact x0 e

/-- **the error of a 32-bit sum of bounded depth** (with the limits of the format) of terms with at most 24 bits, of sizes adding
up to at most 2^126, at most 2^22 of them not 0, depth at most 2^22 -/
theorem sum32D_err {k : ℕ} {ts : List ℚ} {s : ℚ} (h : Sum32D (Lim Op32) k ts s) :
    (∀ t ∈ ts, Bits24 t) → (ts.map abs).sum ≤ 2 ^ 126 → Chip.nz ts ≤ 2 ^ 22 → k ≤ 2 ^ 22 →
    |s - ts.sum| ≤ errK k (Chip.nz ts) (ts.map abs).sum := by
  induction h with
  | none k =>
    intro _ _ _ _
    simp only [List.sum_nil, sub_zero, abs_zero, List.map_nil]
    exact errK_nonneg _ _ le_rfl
  | one k t =>
    intro _ _ _ _
    rw [List.sum_singleton, sub_self, abs_zero]
    exact errK_nonneg _ _ (Chip.sizes_nonneg _)
  | @prod k t y hy =>
    intro hb hs _ _
    by_cases t0 : t = 0
    · subst t0
      rw [Chip.Lim.zero Chip.op32_rounds hy, List.sum_singleton, sub_self, abs_zero]
      exact errK_nonneg _ _ (Chip.sizes_nonneg _)
    · have n1 : Chip.nz [t] = 1 := by unfold Chip.nz; simp [t0]
      have hts : ([t].map abs).sum = |t| := by simp
      rw [n1, hts, List.sum_singleton]
      have hE : 1 / 2 ^ 125 ≤ errK (k + 1) 1 |t| := by
        unfold errK
        have g := one_le_G (k + 1)
        have t1 : (0 : ℚ) ≤ ((1 + 1 / 2 ^ 23 : ℚ) ^ (k + 1) - 1) * |t| := mul_nonneg (by linarith) (abs_nonneg t)
        have t2 : (1 : ℚ) / 2 ^ 125 ≤ ((2 * 1 - 1 : ℕ) : ℚ) / 2 ^ 125 * (1 + 1 / 2 ^ 23 : ℚ) ^ (k + 1) := by
          have e1 : ((2 * 1 - 1 : ℕ) : ℚ) = 1 := by norm_num
          rw [e1]
          calc (1 : ℚ) / 2 ^ 125 = 1 / 2 ^ 125 * 1 := by ring
            _ ≤ 1 / 2 ^ 125 * (1 + 1 / 2 ^ 23 : ℚ) ^ (k + 1) := mul_le_mul_of_nonneg_left g (by positivity)
        linarith
      refine le_trans ?_ hE
      have ht126 : |t| ≤ 2 ^ 126 := by rw [hts] at hs; exact hs
      by_cases hlo : 1 / 2 ^ 126 ≤ |t|
      · have hin : InRange t := Or.inr ⟨hlo, ht126.trans (by norm_num)⟩
        rw [(hy.inside hin).exact (hb t (List.mem_singleton_self t)), sub_self, abs_zero]
        positivity
      · have hsm : |t| ≤ 1 / 2 ^ 126 := (not_le.mp hlo).le
        have hy2 := hy.below hsm
        calc |y - t| ≤ |y| + |t| := abs_sub _ _
          _ ≤ 1 / 2 ^ 126 + 1 / 2 ^ 126 := add_le_add hy2 hsm
          _ = 1 / 2 ^ 125 := by norm_num
  | @add k a b x y _ _ iha ihb =>
    intro hb hs hn hk
    simp only [List.map_append, List.sum_append, Chip.nz_split] at hs hn ⊢
    have A := Chip.sizes_nonneg a
    have B := Chip.sizes_nonneg b
    have ea := iha (fun t ht => hb t (List.mem_append_left b ht)) (by linarith) (by omega) hk
    have eb := ihb (fun t ht => hb t (List.mem_append_right a ht)) (by linarith) (by omega) hk
    calc |x + y - (a.sum + b.sum)| = |(x - a.sum) + (y - b.sum)| := by congr 1; ring
      _ ≤ |x - a.sum| + |y - b.sum| := abs_add_le _ _
      _ ≤ errK k (Chip.nz a) (a.map abs).sum + errK k (Chip.nz b) (b.map abs).sum := add_le_add ea eb
      _ ≤ errK k (Chip.nz a + Chip.nz b) ((a.map abs).sum + (b.map abs).sum) := errK_add _ _ _ A B
  | @radd k a b x y z _ _ x0 y0 hz iha ihb =>
    intro hb hs hn hk
    simp only [List.map_append, List.sum_append, Chip.nz_split] at hs hn ⊢
    have A := Chip.sizes_nonneg a
    have B := Chip.sizes_nonneg b
    have ea := iha (fun t ht => hb t (List.mem_append_left b ht)) (by linarith) (by omega) (by omega)
    have eb := ihb (fun t ht => hb t (List.mem_append_right a ht)) (by linarith) (by omega) (by omega)
    have na := nz_pos_ofK ea x0
    have nb := nz_pos_ofK eb y0
    obtain ⟨n, hn_def⟩ : ∃ n, n = Chip.nz a + Chip.nz b := ⟨_, rfl⟩
    rw [← hn_def]
    rw [← hn_def] at hn
    obtain ⟨P, hP⟩ : ∃ P : ℚ, P = (1 + 1 / 2 ^ 23 : ℚ) ^ k := ⟨_, rfl⟩
    have P1 : 1 ≤ P := by rw [hP]; exact one_le_G _
    have Ptop : P ≤ 16 / 9 := by rw [hP]; exact Chip.pow_top (by omega)
    obtain ⟨SA, hSA⟩ : ∃ S, S = (a.map abs).sum := ⟨_, rfl⟩
    obtain ⟨SB, hSB⟩ : ∃ S, S = (b.map abs).sum := ⟨_, rfl⟩
    rw [← hSA] at ea A
    rw [← hSB] at eb B
    rw [← hSA, ← hSB] at hs
    rw [← hSA, ← hSB]
    have ca : ((2 * Chip.nz a - 1 : ℕ) : ℚ) + ((2 * Chip.nz b - 1 : ℕ) : ℚ) = ((2 * n - 2 : ℕ) : ℚ) := by
      exact_mod_cast (show 2 * Chip.nz a - 1 + (2 * Chip.nz b - 1) = 2 * n - 2 by omega)
    have c0 : (0 : ℚ) ≤ ((2 * n - 2 : ℕ) : ℚ) := by positivity
    have eab : |x - a.sum| + |y - b.sum| ≤ (P - 1) * (SA + SB) + ((2 * n - 2 : ℕ) : ℚ) / 2 ^ 125 * P := by
      unfold errK at ea eb
      rw [← hP] at ea eb
      have e5 : ((2 * Chip.nz a - 1 : ℕ) : ℚ) / 2 ^ 125 * P + ((2 * Chip.nz b - 1 : ℕ) : ℚ) / 2 ^ 125 * P =
          ((2 * n - 2 : ℕ) : ℚ) / 2 ^ 125 * P := by rw [← ca]; ring
      have e6 : (P - 1) * SA + (P - 1) * SB = (P - 1) * (SA + SB) := by ring
      linarith
    have hsum : |a.sum + b.sum| ≤ SA + SB := by
      rw [hSA, hSB]
      exact (abs_add_le _ _).trans (add_le_add (Chip.abs_sum_le a) (Chip.abs_sum_le b))
    have hxy_le : |x + y| ≤ (SA + SB) + (|x - a.sum| + |y - b.sum|) := by
      have h1 := abs_add_le (a.sum + b.sum) ((x - a.sum) + (y - b.sum))
      rw [show a.sum + b.sum + ((x - a.sum) + (y - b.sum)) = x + y by ring] at h1
      have h3 := abs_add_le (x - a.sum) (y - b.sum)
      linarith
    have small : |x + y| ≤ 2 ^ 127 := by
      have h1 : (P - 1) * (SA + SB) ≤ 7 / 9 * 2 ^ 126 :=
        mul_le_mul (by linarith) hs (by linarith) (by norm_num)
      have h2 : ((2 * n - 2 : ℕ) : ℚ) / 2 ^ 125 * P ≤ 2 ^ 24 / 2 ^ 125 * (16 / 9) := by
        have : ((2 * n - 2 : ℕ) : ℚ) ≤ 2 ^ 24 := by exact_mod_cast (show 2 * n - 2 ≤ 2 ^ 24 by omega)
        exact mul_le_mul (div_le_div_of_nonneg_right this (by norm_num)) Ptop (by linarith) (by positivity)
      have h3 : (2:ℚ) ^ 126 + 7 / 9 * 2 ^ 126 + 2 ^ 24 / 2 ^ 125 * (16 / 9) ≤ 2 ^ 127 := by norm_num
      linarith
    have hG : (1 + 1 / 2 ^ 23 : ℚ) ^ (k + 1) = (1 + 1 / 2 ^ 23) * P := by rw [hP, pow_succ']
    have hcomb : ((2 * n - 2 : ℕ) : ℚ) + 1 ≤ ((2 * n - 1 : ℕ) : ℚ) := by
      exact_mod_cast (show 2 * n - 2 + 1 ≤ 2 * n - 1 by omega)
    have hcP : (((2 * n - 2 : ℕ) : ℚ) + 1) / 2 ^ 125 * ((1 + 1 / 2 ^ 23) * P) ≤
        ((2 * n - 1 : ℕ) : ℚ) / 2 ^ 125 * ((1 + 1 / 2 ^ 23) * P) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hcomb (by norm_num)) (by positivity)
    have hPP : P ≤ (1 + 1 / 2 ^ 23) * P := by linarith
    unfold errK
    rw [hG]
    have hj := join_err x y z a.sum b.sum
    by_cases hlo : 1 / 2 ^ 126 ≤ |x + y|
    · have hin : InRange (x + y) := Or.inr ⟨hlo, small⟩
      have hzc := (hz.inside hin).close
      have h4 : |x + y| / 2 ^ 23 ≤ ((SA + SB) + (|x - a.sum| + |y - b.sum|)) / 2 ^ 23 :=
        div_le_div_of_nonneg_right hxy_le (by norm_num)
      have h5 : ((2 * n - 2 : ℕ) : ℚ) / 2 ^ 125 * ((1 + 1 / 2 ^ 23) * P) ≤
          (((2 * n - 2 : ℕ) : ℚ) + 1) / 2 ^ 125 * ((1 + 1 / 2 ^ 23) * P) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) (by norm_num)) (by positivity)
      have hE := mul_le_mul_of_nonneg_left eab (by norm_num : (0:ℚ) ≤ 1 + 1 / 2 ^ 23)
      linarith [hzc, h4, h5, hcP, hE, hj]
    · have hsm : |x + y| ≤ 1 / 2 ^ 126 := (not_le.mp hlo).le
      have hz2 := hz.below hsm
      have hzxy : |z - (x + y)| ≤ 1 / 2 ^ 125 := by
        calc |z - (x + y)| ≤ |z| + |x + y| := abs_sub _ _
          _ ≤ 1 / 2 ^ 126 + 1 / 2 ^ 126 := add_le_add hz2 hsm
          _ = 1 / 2 ^ 125 := by norm_num
      have h6 : (P - 1) * (SA + SB) ≤ ((1 + 1 / 2 ^ 23) * P - 1) * (SA + SB) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have h7 : ((2 * n - 2 : ℕ) : ℚ) / 2 ^ 125 * P + 1 / 2 ^ 125 ≤
          (((2 * n - 2 : ℕ) : ℚ) + 1) / 2 ^ 125 * ((1 + 1 / 2 ^ 23) * P) := by
        have h8 : (((2 * n - 2 : ℕ) : ℚ) + 1) / 2 ^ 125 * P ≤ (((2 * n - 2 : ℕ) : ℚ) + 1) / 2 ^ 125 * ((1 + 1 / 2 ^ 23) * P) :=
          mul_le_mul_of_nonneg_left hPP (by positivity)
        have h9 : (((2 * n - 2 : ℕ) : ℚ) + 1) / 2 ^ 125 * P = ((2 * n - 2 : ℕ) : ℚ) / 2 ^ 125 * P + P / 2 ^ 125 := by ring
        have h10 : 1 / 2 ^ 125 ≤ P / 2 ^ 125 := div_le_div_of_nonneg_right P1 (by norm_num)
        linarith
      linarith [hj, hzxy, eab, h6, h7, hcP]
  | @order k a b x p _ ih =>
    intro hb hs hn hk
    rw [← Chip.nz_perm p, ← p.sum_eq, ← (p.map abs).sum_eq]
    exact ih (fun t ht => hb t (p.mem_iff.mp ht)) (by rw [(p.map abs).sum_eq]; exact hs) (by rw [Chip.nz_perm p]; exact hn) hk
  | @mono k l a x hkl _ ih =>
    intro hb hs hn hl
    exact (ih hb hs hn (by omega)).trans (errK_mono hkl (Chip.sizes_nonneg a))

/-! ## 3. The library's norm, word for word from Chip/LibNorm.lean (checked byte for byte by tools/libnorm_compare.py) -/

/-- **What stands for `1 / d`** where the code divides all entries of a tensor by one number `d`.  Either the library divides; then this is the true inverse, and only the quotient is rounded.  Or it multiplies with the inverse of `d`
rounded to 32 bits, as PyTorch does on a graphics card for a number of the program; then the inverse is rounded, and the product again. -/
def OneOver (d c : ℚ) : Prop := c = 1 / d ∨ Ieee32 (1 / d) c

/-- the squares of the `N` numbers of a vector -/
def squares (N : ℕ) (x : ℕ → ℚ) : List ℚ := (List.range N).map fun k => x k * x k

/-- **The lines that make the factor of a norm**, the same in both classes: `torch.rsqrt(x.pow(2).mean(-1, keepdim=True) + eps)`.  `x`: a vector of `N` numbers; `s`: the sum of its squares; `c` stands for `1 / N`; `m`: the mean;
`e`: the 32-bit number for `eps`; `t`: the argument of the inverse root; `f`: the factor. -/
structure FactorLines (L : Lib) (N : ℕ) (x : ℕ → ℚ) (f s c m e t : ℚ) : Prop where
  /-- `x.pow(2)`, and the sum in `.mean(-1, keepdim=True)`, in any order.  A square may be rounded before it is added, and below the range it may become 0.  This does happen: after a long tool call a counter of `2 ^ -80` stands in the
  stream, and its square becomes 0. -/
  sum : Sum32 (Lim Op32) (squares N x) s
  /-- the division in `mean`: by `N`, or with the rounded inverse of `N` … -/
  inv : OneOver N c
  /-- … and its result -/
  mean : Lim Ieee32 (s * c) m
  /-- `self.eps`, which is `1e-6` -/
  eps : Ieee32 (1 / 10 ^ 6) e
  /-- `... + self.eps` -/
  add : Lim Ieee32 (m + e) t
  /-- `torch.rsqrt(...)` -/
  root : f = L.rsqrt t

/-- `f` is the factor that the code finds for the vector `x` -/
def LibFactor (L : Lib) (N : ℕ) (x : ℕ → ℚ) (f : ℚ) : Prop := ∃ s c m e t, FactorLines L N x f s c m e t

/-- **The lines for one entry in `Qwen3_5RMSNorm`**, the norm before each half of a layer and behind the last layer.  `f`: the factor of the vector; `g`: the stored weight; `x`, `nx`: the entry and its result, in 16 bits. -/
structure EntryLines (f g x nx p w q : ℚ) : Prop where
  /-- `x * torch.rsqrt(...)` -/
  scale : Lim Ieee32 (x * f) p
  /-- `1.0 + self.weight.float()` -/
  gain : Lim Ieee32 (1 + g) w
  /-- `output * (1.0 + self.weight.float())` -/
  prod : Lim Ieee32 (p * w) q
  /-- `output.type_as(x)` -/
  out : Round16 q nx

/-- **`Qwen3_5RMSNorm` as the code does it**: the vector `x` of `N` numbers goes to `nx`; `g`: the stored weights. -/
def LibNormG (L : Lib) (N : ℕ) (g x nx : ℕ → ℚ) : Prop := ∃ f, LibFactor L N x f ∧ ∀ k, k < N → ∃ p w q, EntryLines f (g k) (x k) (nx k) p w q

/-- the same norm in a machine layer, where the stored weights are 0 -/
def LibNorm (L : Lib) (N : ℕ) (x nx : ℕ → ℚ) : Prop := LibNormG L N (fun _ => 0) x nx

/-! ## 4. The library's norm with a bounded depth of the sum of squares -/

/-- **the library's norm, with at most D roundings on the way of every square into the sum** (the stored weights 0) -/
def LibNormD (L : Lib) (D N : ℕ) (x nx : ℕ → ℚ) : Prop :=
  ∃ f s c m e t, FactorLines L N x f s c m e t ∧ Sum32D (Lim Op32) D (squares N x) s ∧
    ∀ k, k < N → ∃ p w q, EntryLines f 0 (x k) (nx k) p w q

theorem LibNormD.libNorm {L : Lib} {D N : ℕ} {x nx : ℕ → ℚ} (h : LibNormD L D N x nx) : LibNorm L N x nx := by
  obtain ⟨f, s, c, m, e, t, hF, -, hE⟩ := h
  exact ⟨f, ⟨s, c, m, e, t, hF⟩, hE⟩

/-- **for at most D entries the condition holds by itself** -/
theorem libNormD_of_le {L : Lib} {D N : ℕ} {x nx : ℕ → ℚ} (hN : N ≤ D) (h : LibNorm L N x nx) : LibNormD L D N x nx := by
  obtain ⟨f, ⟨s, c, m, e, t, hF⟩, hE⟩ := h
  refine ⟨f, s, c, m, e, t, hF, ?_, hE⟩
  have hd := Sum32.depth hF.sum
  have hl : (squares N x).length = N := by unfold squares; simp
  rw [hl] at hd
  exact Sum32D.mono hN hd

/-- the entries of a vector over a finite type, as rational numbers in the order of `Fintype.equivFin` -/
noncomputable def vecQ {κ : Type} [Fintype κ] (v : κ → B16) (k : ℕ) : ℚ :=
  if h : k < Fintype.card κ then qv (v ((Fintype.equivFin κ).symm ⟨k, h⟩)) else 0

theorem vecQ_at {κ : Type} [Fintype κ] (v : κ → B16) (c : κ) : vecQ v ((Fintype.equivFin κ) c).val = qv (v c) := by
  unfold vecQ
  rw [dif_pos ((Fintype.equivFin κ) c).isLt]
  simp

theorem list_range_sum (N : ℕ) (p : ℕ → ℚ) : ((List.range N).map p).sum = ∑ k ∈ Finset.range N, p k := by
  induction N with
  | zero => simp
  | succ N ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem squares_sum {κ : Type} [Fintype κ] (v : κ → B16) :
    (((squares (Fintype.card κ) (vecQ v)).sum : ℚ) : ℝ) = ∑ c, (v c).val ^ 2 := by
  unfold squares
  rw [list_range_sum, Finset.sum_range,
    ← Equiv.sum_comp (Fintype.equivFin κ) (fun i : Fin (Fintype.card κ) => vecQ v i * vecQ v i), Rat.cast_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [vecQ_at]
  rw [Rat.cast_mul, qv_val, sq]

theorem squares_abs {N : ℕ} (x : ℕ → ℚ) : ((squares N x).map abs).sum = (squares N x).sum := by
  unfold squares
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun k _ => ?_
  simp only [Function.comp_apply]
  exact abs_of_nonneg (mul_self_nonneg _)

theorem squares_bits {N : ℕ} {κ : Type} [Fintype κ] (v : κ → B16) : ∀ t ∈ squares N (vecQ v), Bits24 t := by
  intro t ht
  unfold squares at ht
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp ht
  have hb : ∀ k, BitsP 8 (vecQ v k) := fun k => by
    unfold vecQ; split_ifs
    · exact qv_bits8 _
    · exact ⟨0, 0, by norm_num, by simp⟩
  exact bits24_mul (hb k) (hb k)

theorem squares_nz_le {N : ℕ} (x : ℕ → ℚ) : Chip.nz (squares N x) ≤ N := by
  unfold Chip.nz squares
  exact (List.length_filter_le _ _).trans (by simp)

/-! ## 5. The norm clause -/

/-- **the library computes the norms**: every normalised vector of a length of `Ns`, for finite entries, is the library's norm
with the stored weights 0 (gain exactly 1), the results being `K.rms` -/
def NormLib (K : Kernel) (L : Lib) (Ns : Finset ℕ) : Prop :=
  ∀ {I κ : Type} [Fintype κ] (x : I → κ → B16) (i : I), Sz2 Ns (Fintype.card κ) → (∀ c, (x i c).fin) →
    LibNorm L (Fintype.card κ) (vecQ (x i)) (vecQ (fun c => K.rms x i c))

/-- **the condition for the long norms**: for vectors of more than D entries, every square passes through at most D roundings on
its way into the sum (for at most D entries this holds by itself, `libNormD_of_le`) -/
def NormDepth (K : Kernel) (L : Lib) (D : ℕ) (Ns : Finset ℕ) : Prop :=
  ∀ {I κ : Type} [Fintype κ] (x : I → κ → B16) (i : I), Sz2 Ns (Fintype.card κ) → (∀ c, (x i c).fin) →
    D < Fintype.card κ → LibNormD L D (Fintype.card κ) (vecQ (x i)) (vecQ (fun c => K.rms x i c))

/-- **the floor of the range**: the norm clause for results within a factor 2 above the smallest normal number.  There the
library's model lets the product x * f, which may lie just below the range, become 0 (Lib32's `Lim` says only that it stays
as small), so this part of the clause is not a consequence of the model and stays an assumption -/
def RmsFloor (K : Kernel) (Ns : Finset ℕ) : Prop :=
  ∀ {I κ : Type} [Fintype κ] (x : I → κ → B16) (i : I), Sz2 Ns (Fintype.card κ) → (∀ c, (x i c).fin) →
    (∀ c, |(x i c).val| ≤ (2:ℝ) ^ (56:ℤ)) → ∀ c, (2:ℝ) ^ (-126:ℤ) ≤ |(x i c).val / rho (1 / 1000000) (x i)| →
      |(x i c).val / rho (1 / 1000000) (x i)| < (2:ℝ) ^ (-125:ℤ) →
      ∃ t, |t - (x i c).val / rho (1 / 1000000) (x i)| ≤ (2:ℝ) ^ (-16:ℤ) * |(x i c).val / rho (1 / 1000000) (x i)| ∧
        IsRound t (K.rms x i c)

/-- the rounding factor of 200 steps -/
theorem pow200 : (1 + 1 / 2 ^ 23 : ℚ) ^ 200 - 1 ≤ 3 / 125000 := by
  have h := Chip.pow_second (n := 200) (by norm_num)
  norm_num at h ⊢
  all_goals linarith

/-- **the chain of the factor** (in the reals): from the errors of the sum of the squares, of 1/N, of the mean, of eps, of the
addition and of the inverse root, the factor f is within 1.31e-5 of 1/rho -/
theorem norm_chain {N S s c m e t f ρ : ℝ} (hN : 1 ≤ N) (hS : 0 ≤ S) (hρ : 0 < ρ) (hρ2 : ρ ^ 2 = S / N + 1 / 10 ^ 6)
    (hs : |s - S| ≤ 3 / 125000 * S + 1 / 2 ^ 100) (hc : |c - 1 / N| ≤ 1 / N / 2 ^ 24)
    (hm : |m - s * c| ≤ |s * c| / 2 ^ 24 + 1 / 2 ^ 125) (he : |e - 1 / 10 ^ 6| ≤ 1 / 10 ^ 6 / 2 ^ 24)
    (ht : |t - (m + e)| ≤ |m + e| / 2 ^ 24) (hf0 : 0 < f) (hf : |f ^ 2 * t - 1| ≤ 1 / 2 ^ 20) :
    |f * ρ - 1| ≤ 131 / 10 ^ 7 := by
  have hN0 : 0 < N := by linarith
  have hiN : 0 < 1 / N := by positivity
  have hiN1 : 1 / N ≤ 1 := by rw [div_le_one hN0]; exact hN
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = S / N := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by rw [hQ]; exact div_nonneg hS hN0.le
  rw [← hQ] at hρ2
  -- the sum times 1/N
  have hc1 : |c| ≤ 1 / N * (1 + 1 / 2 ^ 24) := by
    have h1 := abs_sub_abs_le_abs_sub c (1 / N)
    rw [abs_of_pos hiN] at h1
    have h2 : 1 / N / 2 ^ 24 = 1 / N * (1 / 2 ^ 24) := by ring
    linarith
  have hr1 : |s * c - Q| ≤ Q * (3 / 125000 * (1 + 1 / 2 ^ 24) + 1 / 2 ^ 24) + 1 / 2 ^ 100 * (1 + 1 / 2 ^ 24) := by
    have e1 : s * c - Q = (s - S) * c + S * (c - 1 / N) := by rw [hQ]; field_simp; ring
    have a1 : |(s - S) * c| ≤ (3 / 125000 * S + 1 / 2 ^ 100) * (1 / N * (1 + 1 / 2 ^ 24)) := by
      rw [abs_mul]; exact mul_le_mul hs hc1 (abs_nonneg c) (by positivity)
    have a2 : |S * (c - 1 / N)| ≤ S * (1 / N / 2 ^ 24) := by
      rw [abs_mul, abs_of_nonneg hS]; exact mul_le_mul_of_nonneg_left hc hS
    have a3 : (3 / 125000 * S + 1 / 2 ^ 100) * (1 / N * (1 + 1 / 2 ^ 24)) =
        Q * (3 / 125000 * (1 + 1 / 2 ^ 24)) + 1 / 2 ^ 100 * (1 / N) * (1 + 1 / 2 ^ 24) := by rw [hQ]; ring
    have a4 : S * (1 / N / 2 ^ 24) = Q * (1 / 2 ^ 24) := by rw [hQ]; ring
    have a5 : 1 / 2 ^ 100 * (1 / N) * (1 + 1 / 2 ^ 24) ≤ 1 / 2 ^ 100 * 1 * (1 + 1 / 2 ^ 24) := by
      have := mul_le_mul_of_nonneg_left hiN1 (by positivity : (0:ℝ) ≤ 1 / 2 ^ 100)
      exact mul_le_mul_of_nonneg_right this (by positivity)
    rw [e1]
    have := abs_add_le ((s - S) * c) (S * (c - 1 / N))
    linarith
  -- the mean
  have hsc : |s * c| ≤ Q + |s * c - Q| := by
    have := abs_sub_abs_le_abs_sub (s * c) Q; rw [abs_of_nonneg hQ0] at this; linarith
  have hmQ : |m - Q| ≤ |s * c| / 2 ^ 24 + 1 / 2 ^ 125 + |s * c - Q| := by
    have := abs_sub_le m (s * c) Q; linarith
  -- plus eps
  have hme : |(m + e) - ρ ^ 2| ≤ |m - Q| + |e - 1 / 10 ^ 6| := by
    rw [hρ2]; have := abs_add_le (m - Q) (e - 1 / 10 ^ 6)
    rw [show m - Q + (e - 1 / 10 ^ 6) = m + e - (Q + 1 / 10 ^ 6) by ring] at this; exact this
  have hmeabs : |m + e| ≤ ρ ^ 2 + |(m + e) - ρ ^ 2| := by
    have := abs_sub_abs_le_abs_sub (m + e) (ρ ^ 2); rw [abs_of_nonneg (sq_nonneg ρ)] at this; linarith
  have hte : |t - ρ ^ 2| ≤ |t - (m + e)| + |(m + e) - ρ ^ 2| := abs_sub_le t (m + e) (ρ ^ 2)
  have hQρ : Q ≤ ρ ^ 2 := by rw [hρ2]; linarith
  have hερ : 1 / 10 ^ 6 ≤ ρ ^ 2 := by rw [hρ2]; linarith
  -- the argument of the inverse root is within 1/40000 of rho^2
  have htρ : |t - ρ ^ 2| ≤ ρ ^ 2 / 40000 := by
    have tiny : 1 / 2 ^ 100 * (1 + 1 / 2 ^ 24) + 1 / 2 ^ 125 ≤ ρ ^ 2 / 10 ^ 20 := by
      have : (1:ℝ) / 2 ^ 100 * (1 + 1 / 2 ^ 24) + 1 / 2 ^ 125 ≤ 1 / 10 ^ 6 / 10 ^ 20 := by norm_num
      linarith
    have k1 : Q * (3 / 125000 * (1 + 1 / 2 ^ 24) + 1 / 2 ^ 24) ≤ ρ ^ 2 * (3 / 125000 * (1 + 1 / 2 ^ 24) + 1 / 2 ^ 24) :=
      mul_le_mul_of_nonneg_right hQρ (by positivity)
    have k2 : |e - 1 / 10 ^ 6| ≤ ρ ^ 2 / 2 ^ 24 := by
      have : 1 / 10 ^ 6 / 2 ^ 24 ≤ ρ ^ 2 / 2 ^ 24 := div_le_div_of_nonneg_right hερ (by norm_num)
      linarith
    nlinarith [abs_nonneg (s * c - Q), abs_nonneg (m - Q), abs_nonneg ((m + e) - ρ ^ 2), sq_nonneg ρ]
  -- the factor
  have hρ2pos : 0 < ρ ^ 2 := by positivity
  obtain ⟨hf1, hf2⟩ := abs_le.mp hf
  obtain ⟨ht1, ht2⟩ := abs_le.mp htρ
  have hy2hi : (f * ρ) ^ 2 ≤ 1 + 26 / 10 ^ 6 := by
    have h1 : f ^ 2 * (ρ ^ 2 * (1 - 1 / 40000)) ≤ f ^ 2 * t :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg f)
    have h2 : (f * ρ) ^ 2 * (1 - 1 / 40000) ≤ 1 + 1 / 2 ^ 20 := by nlinarith
    have h3 : (1 + (1:ℝ) / 2 ^ 20) / (1 - 1 / 40000) ≤ 1 + 26 / 10 ^ 6 := by norm_num
    have h4 : (f * ρ) ^ 2 ≤ (1 + 1 / 2 ^ 20) / (1 - 1 / 40000) := by
      rw [le_div_iff₀ (by norm_num)]; exact h2
    linarith
  have hy2lo : 1 - 26 / 10 ^ 6 ≤ (f * ρ) ^ 2 := by
    have h1 : f ^ 2 * t ≤ f ^ 2 * (ρ ^ 2 * (1 + 1 / 40000)) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg f)
    have h2 : 1 - 1 / 2 ^ 20 ≤ (f * ρ) ^ 2 * (1 + 1 / 40000) := by nlinarith
    have h3 : 1 - 26 / 10 ^ 6 ≤ (1 - (1:ℝ) / 2 ^ 20) / (1 + 1 / 40000) := by norm_num
    have h4 : (1 - 1 / 2 ^ 20) / (1 + 1 / 40000) ≤ (f * ρ) ^ 2 := by
      rw [div_le_iff₀ (by norm_num)]; exact h2
    linarith
  have hy0 : 0 < f * ρ := mul_pos hf0 hρ
  rw [abs_le]
  constructor
  · nlinarith [hy2lo, hy0]
  · nlinarith [hy2hi, hy0]

/-- **the last product**: an entry x times the factor, rounded to 32 bits, is within 2^-16 of x/rho -/
theorem scale_step {x f ρ p : ℝ} (hρ : 0 < ρ) (hfρ : |f * ρ - 1| ≤ 131 / 10 ^ 7) (hp : |p - x * f| ≤ |x * f| / 2 ^ 24) :
    |p - x / ρ| ≤ (2:ℝ) ^ (-16:ℤ) * |x / ρ| := by
  have e1 : x * f = x / ρ * (f * ρ) := by field_simp
  have e2 : x * f - x / ρ = x / ρ * (f * ρ - 1) := by rw [e1]; ring
  have h1 : |x * f - x / ρ| ≤ |x / ρ| * (131 / 10 ^ 7) := by
    rw [e2, abs_mul]; exact mul_le_mul_of_nonneg_left hfρ (abs_nonneg _)
  have h2 : |x * f| ≤ |x / ρ| * (1 + 131 / 10 ^ 7) := by
    rw [e1, abs_mul]
    have : |f * ρ| ≤ 1 + 131 / 10 ^ 7 := by
      have := abs_sub_abs_le_abs_sub (f * ρ) 1; rw [abs_one] at this; linarith
    exact mul_le_mul_of_nonneg_left this (abs_nonneg _)
  have h3 : |p - x / ρ| ≤ |p - x * f| + |x * f - x / ρ| := abs_sub_le p (x * f) (x / ρ)
  have h4 : |x / ρ| * (1 + 131 / 10 ^ 7) / 2 ^ 24 + |x / ρ| * (131 / 10 ^ 7) ≤ (2:ℝ) ^ (-16:ℤ) * |x / ρ| := by
    have : (1 + (131:ℝ) / 10 ^ 7) / 2 ^ 24 + 131 / 10 ^ 7 ≤ (2:ℝ) ^ (-16:ℤ) := by norm_num
    have hx := abs_nonneg (x / ρ)
    nlinarith
  have h5 : |x * f| / 2 ^ 24 ≤ |x / ρ| * (1 + 131 / 10 ^ 7) / 2 ^ 24 := div_le_div_of_nonneg_right h2 (by norm_num)
  linarith

theorem normLibD_all {K : Kernel} {L : Lib} {D : ℕ} {Ns : Finset ℕ} (hN : NormLib K L Ns) (hD : NormDepth K L D Ns)
    {I κ : Type} [Fintype κ] (x : I → κ → B16) (i : I) (hsz : Sz2 Ns (Fintype.card κ)) (hfin : ∀ c, (x i c).fin) :
    LibNormD L D (Fintype.card κ) (vecQ (x i)) (vecQ (fun c => K.rms x i c)) := by
  by_cases h : Fintype.card κ ≤ D
  · exact libNormD_of_le h (hN x i hsz hfin)
  · exact hD x i hsz hfin (by omega)

/-- every normalised entry is at most sqrt(d) in size (a copy of TM.Look.abs_div_rho_le_sqrt, so that this module does not
import the look-up's files) -/
theorem abs_div_rho_le_sqrt' {eps : ℝ} (heps : 0 < eps) {κ : Type} [Fintype κ] (x : κ → B16) (c : κ) :
    |(x c).val / rho eps x| ≤ Real.sqrt (Fintype.card κ) := by
  have hr := rho_pos heps x
  have hsq := rho_sq heps x
  have hcard : (0 : ℝ) < Fintype.card κ := by
    have : 0 < Fintype.card κ := Fintype.card_pos_iff.mpr ⟨c⟩
    exact_mod_cast this
  have h1 : (x c).val ^ 2 ≤ ∑ c', (x c').val ^ 2 :=
    Finset.single_le_sum (f := fun c' => (x c').val ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ c)
  have h2 : (x c).val ^ 2 ≤ Fintype.card κ * rho eps x ^ 2 := by
    rw [hsq]
    have : ∑ c', (x c').val ^ 2 ≤ Fintype.card κ * ((∑ c', (x c').val ^ 2) / Fintype.card κ + eps) := by
      rw [mul_add, mul_div_cancel₀ _ hcard.ne']
      nlinarith
    linarith
  rw [abs_div, abs_of_pos hr, div_le_iff₀ hr]
  have h3 : |(x c).val| ^ 2 ≤ (Real.sqrt (Fintype.card κ) * rho eps x) ^ 2 := by
    rw [sq_abs, mul_pow, Real.sq_sqrt hcard.le]
    exact h2
  exact (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) two_ne_zero).1 h3

/-- **the norm clause from the library, above the floor** (results of size at least 2^-125) -/
theorem rms_of_libD {K : Kernel} {L : Lib} {I κ : Type} [Fintype κ] (x : I → κ → B16) (i : I)
    (hN4096 : Fintype.card κ ≤ 4096) (hfin : ∀ c, (x i c).fin) (hxb : ∀ c, |(x i c).val| ≤ (2:ℝ) ^ (56:ℤ))
    (hL : LibNormD L 200 (Fintype.card κ) (vecQ (x i)) (vecQ (fun c => K.rms x i c))) (c : κ)
    (hne : (2:ℝ) ^ (-125:ℤ) ≤ |(x i c).val / rho (1 / 1000000) (x i)|) :
    ∃ t, |t - (x i c).val / rho (1 / 1000000) (x i)| ≤ (2:ℝ) ^ (-16:ℤ) * |(x i c).val / rho (1 / 1000000) (x i)| ∧
      IsRound t (K.rms x i c) := by
  obtain ⟨f, s, c0, m, e, t, hF, hD, hE⟩ := hL
  have heps : (0:ℝ) < 1 / 1000000 := by norm_num
  obtain ⟨N, hNdef⟩ : ∃ N, N = Fintype.card κ := ⟨_, rfl⟩
  have hN1 : 1 ≤ N := by rw [hNdef]; exact Fintype.card_pos_iff.mpr ⟨c⟩
  have hNR : (1:ℝ) ≤ N := by exact_mod_cast hN1
  have hNQ : (1:ℚ) ≤ N := by exact_mod_cast hN1
  have hN4 : N ≤ 4096 := by rw [hNdef]; exact hN4096
  -- the entry c
  obtain ⟨k, hkdef⟩ : ∃ k, k = ((Fintype.equivFin κ) c).val := ⟨_, rfl⟩
  have hk : k < Fintype.card κ := by rw [hkdef]; exact ((Fintype.equivFin κ) c).isLt
  obtain ⟨p, w, q, hEL⟩ := hE k hk
  have hxk : vecQ (x i) k = qv (x i c) := by rw [hkdef]; exact vecQ_at _ c
  have hnk : vecQ (fun c => K.rms x i c) k = qv (K.rms x i c) := by rw [hkdef]; exact vecQ_at _ c
  rw [hxk, hnk] at hEL
  -- the squares
  obtain ⟨Sq, hSq⟩ : ∃ Sq : ℚ, Sq = (squares (Fintype.card κ) (vecQ (x i))).sum := ⟨_, rfl⟩
  have hSR : ((Sq : ℚ) : ℝ) = ∑ c, (x i c).val ^ 2 := by rw [hSq]; exact squares_sum (x i)
  have hSR0 : (0:ℝ) ≤ ∑ c, (x i c).val ^ 2 := Finset.sum_nonneg fun c _ => sq_nonneg _
  have hSq0 : (0:ℚ) ≤ Sq := by
    have h : ((0:ℚ) : ℝ) ≤ ((Sq : ℚ) : ℝ) := by rw [hSR]; simpa using hSR0
    exact_mod_cast h
  have hSRle : ∑ c, (x i c).val ^ 2 ≤ 4096 * (2:ℝ) ^ (112:ℤ) := by
    have h1 : ∀ c, (x i c).val ^ 2 ≤ (2:ℝ) ^ (112:ℤ) := fun c => by
      have := hxb c
      rw [show (2:ℝ) ^ (112:ℤ) = ((2:ℝ) ^ (56:ℤ)) ^ 2 by rw [← zpow_natCast, ← zpow_mul]; norm_num, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) this 2
    calc ∑ c, (x i c).val ^ 2 ≤ ∑ _c : κ, (2:ℝ) ^ (112:ℤ) := Finset.sum_le_sum fun c _ => h1 c
      _ = (Fintype.card κ : ℝ) * (2:ℝ) ^ (112:ℤ) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ 4096 * (2:ℝ) ^ (112:ℤ) := by
          have : (Fintype.card κ : ℝ) ≤ 4096 := by exact_mod_cast hN4096
          exact mul_le_mul_of_nonneg_right this (by positivity)
  have hSqle : Sq ≤ 2 ^ 124 := by
    have : ((Sq : ℚ) : ℝ) ≤ ((2 ^ 124 : ℚ) : ℝ) := by
      rw [hSR, Rat.cast_pow, Rat.cast_ofNat]
      calc ∑ c, (x i c).val ^ 2 ≤ 4096 * (2:ℝ) ^ (112:ℤ) := hSRle
        _ = (2:ℝ) ^ 124 := by norm_num
    exact Rat.cast_le.mp this
  -- the error of the sum of the squares (depth 200)
  have hsum := sum32D_err hD (squares_bits (x i)) (by rw [squares_abs, ← hSq]; linarith)
    ((squares_nz_le _).trans (by omega)) (by norm_num)
  rw [squares_abs, ← hSq] at hsum
  have hnz := squares_nz_le (N := Fintype.card κ) (vecQ (x i))
  have hs : |s - Sq| ≤ 3 / 125000 * Sq + 1 / 2 ^ 100 := by
    refine hsum.trans ?_
    unfold errK
    have g := pow200
    have g1 : (1 + 1 / 2 ^ 23 : ℚ) ^ 200 ≤ 2 := by linarith
    have c1 : ((2 * Chip.nz (squares (Fintype.card κ) (vecQ (x i))) - 1 : ℕ) : ℚ) ≤ 8192 := by
      exact_mod_cast (show 2 * Chip.nz (squares (Fintype.card κ) (vecQ (x i))) - 1 ≤ 8192 by omega)
    have t1 : ((1 + 1 / 2 ^ 23 : ℚ) ^ 200 - 1) * Sq ≤ 3 / 125000 * Sq := mul_le_mul_of_nonneg_right g hSq0
    have t2 : ((2 * Chip.nz (squares (Fintype.card κ) (vecQ (x i))) - 1 : ℕ) : ℚ) / 2 ^ 125 * (1 + 1 / 2 ^ 23 : ℚ) ^ 200 ≤
        8192 / 2 ^ 125 * 2 := mul_le_mul (div_le_div_of_nonneg_right c1 (by norm_num)) g1 (by positivity) (by norm_num)
    have t3 : (8192 : ℚ) / 2 ^ 125 * 2 ≤ 1 / 2 ^ 100 := by norm_num
    linarith
  -- 1 / N
  have hc : |c0 - 1 / N| ≤ 1 / N / 2 ^ 24 := by
    rcases hF.inv with h | h
    · rw [← hNdef] at h; rw [h, sub_self, abs_zero]; positivity
    · rw [← hNdef] at h
      have := h.close
      rwa [abs_of_pos (by positivity : (0:ℚ) < 1 / N)] at this
  have hc0 : 0 < c0 := by
    have := abs_le.mp hc
    have h2 : (1:ℚ) / N / 2 ^ 24 < 1 / N := by
      have : (0:ℚ) < 1 / N := by positivity
      linarith [div_lt_self this (by norm_num : (1:ℚ) < 2 ^ 24)]
    linarith
  have hc1 : c0 ≤ 2 := by
    have := abs_le.mp hc
    have : (1:ℚ) / N ≤ 1 := by rw [div_le_one (by linarith)]; exact hNQ
    have : (1:ℚ) / N / 2 ^ 24 ≤ 1 := by
      calc (1:ℚ) / N / 2 ^ 24 ≤ 1 / N := div_le_self (by positivity) (by norm_num)
        _ ≤ 1 := this
    linarith
  -- the mean
  have hsS : |s| ≤ 2 * 2 ^ 124 + 1 := by
    have := abs_sub_abs_le_abs_sub s Sq; rw [abs_of_nonneg hSq0] at this
    have : (3:ℚ) / 125000 * Sq ≤ Sq := by nlinarith
    have : (1:ℚ) / 2 ^ 100 ≤ 1 := by norm_num
    linarith
  have hscle : |s * c0| ≤ 2 ^ 127 := by
    rw [abs_mul, abs_of_pos hc0]
    calc |s| * c0 ≤ (2 * 2 ^ 124 + 1) * 2 := mul_le_mul hsS hc1 hc0.le (by positivity)
      _ ≤ 2 ^ 127 := by norm_num
  have hm : |m - s * c0| ≤ |s * c0| / 2 ^ 24 + 1 / 2 ^ 125 := by
    by_cases hlo : 1 / 2 ^ 126 ≤ |s * c0|
    · have := (hF.mean.inside (Or.inr ⟨hlo, hscle⟩)).close
      have : (0:ℚ) ≤ 1 / 2 ^ 125 := by norm_num
      linarith
    · have hsm : |s * c0| ≤ 1 / 2 ^ 126 := (not_le.mp hlo).le
      have hm2 := hF.mean.below hsm
      have h3 : |m - s * c0| ≤ |m| + |s * c0| := abs_sub _ _
      have h4 : (0:ℚ) ≤ |s * c0| / 2 ^ 24 := by positivity
      have h5 : (1:ℚ) / 2 ^ 126 + 1 / 2 ^ 126 = 1 / 2 ^ 125 := by norm_num
      linarith
  have he : |e - 1 / 10 ^ 6| ≤ 1 / 10 ^ 6 / 2 ^ 24 := by
    have := hF.eps.close
    rwa [abs_of_pos (by norm_num : (0:ℚ) < 1 / 10 ^ 6)] at this
  -- the addition of eps is in the range
  have hmlo : -(1 / 2 ^ 98) ≤ m := by
    have h1 := abs_le.mp hm
    have h2 := abs_le.mp hs
    have h3 : -(1 / 2 ^ 100 : ℚ) ≤ s := by linarith
    have h4 : -(1 / 2 ^ 100 : ℚ) * 2 ≤ s * c0 := by
      rcases le_total 0 s with hs0 | hs0
      · have : 0 ≤ s * c0 := mul_nonneg hs0 hc0.le
        linarith
      · have := mul_le_mul_of_nonpos_left hc1 hs0
        nlinarith
    have h5 : |s * c0| / 2 ^ 24 ≤ 2 ^ 127 / 2 ^ 24 := div_le_div_of_nonneg_right hscle (by norm_num)
    have h6 : s * c0 - |s * c0| / 2 ^ 24 ≥ -(1 / 2 ^ 100) * 2 * (1 + 1 / 2 ^ 24) := by
      rcases le_total 0 (s * c0) with h0 | h0
      · rw [abs_of_nonneg h0]
        have : 0 ≤ s * c0 * (1 - 1 / 2 ^ 24) := mul_nonneg h0 (by norm_num)
        nlinarith
      · rw [abs_of_nonpos h0]
        nlinarith
    have h7 : (-(1 / 2 ^ 100 : ℚ)) * 2 * (1 + 1 / 2 ^ 24) - 1 / 2 ^ 125 ≥ -(1 / 2 ^ 98) := by norm_num
    linarith
  have hme_lo : 1 / 2 ^ 126 ≤ |m + e| := by
    have h1 := abs_le.mp he
    have h2 : (1:ℚ) / 10 ^ 6 - 1 / 10 ^ 6 / 2 ^ 24 - 1 / 2 ^ 98 ≥ 1 / 2 ^ 126 := by norm_num
    have h3 : 1 / 2 ^ 126 ≤ m + e := by linarith
    rw [abs_of_pos (by linarith)]; exact h3
  have hme_hi : |m + e| ≤ 2 ^ 127 := by
    have h1 := abs_le.mp hm
    have h2 := abs_le.mp he
    have h3 : |m + e| ≤ |m| + |e| := abs_add_le m e
    have h4 : |m| ≤ |s * c0| + (|s * c0| / 2 ^ 24 + 1 / 2 ^ 125) := by
      have := abs_sub_abs_le_abs_sub m (s * c0); linarith
    have h5 : |e| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith
    have h6 : |s * c0| ≤ 2 * (2 * 2 ^ 124 + 1) := by
      rw [abs_mul, abs_of_pos hc0]; exact mul_le_mul hsS hc1 hc0.le (by positivity) |>.trans (by linarith)
    have h7 : (2:ℚ) * (2 * 2 ^ 124 + 1) + (2 * (2 * 2 ^ 124 + 1) / 2 ^ 24 + 1 / 2 ^ 125) + 1 ≤ 2 ^ 127 := by norm_num
    have h8 : |s * c0| / 2 ^ 24 ≤ 2 * (2 * 2 ^ 124 + 1) / 2 ^ 24 := div_le_div_of_nonneg_right h6 (by norm_num)
    linarith
  have ht : |t - (m + e)| ≤ |m + e| / 2 ^ 24 := (hF.add.inside (Or.inr ⟨hme_lo, hme_hi⟩)).close
  -- the inverse root
  have ht20 : 1 / 2 ^ 20 ≤ t := by
    have h1 := abs_le.mp ht
    have h2 := abs_le.mp he
    have h3 : 0 < m + e := by
      have : (1:ℚ) / 10 ^ 6 - 1 / 10 ^ 6 / 2 ^ 24 - 1 / 2 ^ 98 > 0 := by norm_num
      linarith
    rw [abs_of_pos h3] at h1
    have h4 : (1:ℚ) / 2 ^ 20 ≤ (1 / 10 ^ 6 - 1 / 10 ^ 6 / 2 ^ 24 - 1 / 2 ^ 98) * (1 - 1 / 2 ^ 24) := by norm_num
    nlinarith
  obtain ⟨hf0, hf⟩ := L.rsqrt_close t ht20
  rw [← hF.root] at hf0 hf
  -- the chain in the reals
  have hρ := rho_pos heps (x i)
  have hρ2 : rho (1 / 1000000) (x i) ^ 2 = ((Sq : ℚ) : ℝ) / (N : ℝ) + 1 / 10 ^ 6 := by
    rw [rho_sq heps (x i), hSR, hNdef]; norm_num
  have hsR : |(s : ℝ) - (Sq : ℝ)| ≤ 3 / 125000 * (Sq : ℝ) + 1 / 2 ^ 100 := by
    have h := (Rat.cast_le (K := ℝ)).mpr hs; push_cast at h; linarith
  have hcR : |(c0 : ℝ) - 1 / (N : ℝ)| ≤ 1 / (N : ℝ) / 2 ^ 24 := by
    have h := (Rat.cast_le (K := ℝ)).mpr hc; push_cast at h; linarith
  have hmR : |(m : ℝ) - (s : ℝ) * (c0 : ℝ)| ≤ |(s : ℝ) * (c0 : ℝ)| / 2 ^ 24 + 1 / 2 ^ 125 := by
    have h := (Rat.cast_le (K := ℝ)).mpr hm; push_cast at h; linarith
  have heR : |(e : ℝ) - 1 / 10 ^ 6| ≤ 1 / 10 ^ 6 / 2 ^ 24 := by
    have h := (Rat.cast_le (K := ℝ)).mpr he; push_cast at h; linarith
  have htR : |(t : ℝ) - ((m : ℝ) + (e : ℝ))| ≤ |(m : ℝ) + (e : ℝ)| / 2 ^ 24 := by
    have h := (Rat.cast_le (K := ℝ)).mpr ht; push_cast at h; linarith
  have hf0R : (0 : ℝ) < (f : ℝ) := by exact_mod_cast hf0
  have hfR : |(f : ℝ) ^ 2 * (t : ℝ) - 1| ≤ 1 / 2 ^ 20 := by
    have h := (Rat.cast_le (K := ℝ)).mpr hf; push_cast at h; linarith
  have hSq0R : (0 : ℝ) ≤ (Sq : ℝ) := by exact_mod_cast hSq0
  have hfρ := norm_chain (N := (N : ℝ)) (S := (Sq : ℝ)) (s := (s : ℝ)) (c := (c0 : ℝ)) (m := (m : ℝ)) (e := (e : ℝ))
    (t := (t : ℝ)) (f := (f : ℝ)) hNR hSq0R hρ hρ2 hsR hcR hmR heR htR hf0R hfR
  -- the product x * f is in the range
  set ρ := rho (1 / 1000000) (x i) with hρdef
  have hxρ : |(x i c).val / ρ| ≤ 64 := by
    refine (abs_div_rho_le_sqrt' heps (x i) c).trans ?_
    calc Real.sqrt (Fintype.card κ) ≤ Real.sqrt (64 ^ 2) := Real.sqrt_le_sqrt (by
          have : (Fintype.card κ : ℝ) ≤ 4096 := by exact_mod_cast hN4096
          norm_num; linarith)
      _ = 64 := Real.sqrt_sq (by norm_num)
  have hxf_eq : (x i c).val * (f : ℝ) = (x i c).val / ρ * ((f : ℝ) * ρ) := by
    have hρ0 : ρ ≠ 0 := hρ.ne'
    calc (x i c).val * (f : ℝ) = (x i c).val * (f : ℝ) * (ρ / ρ) := by rw [div_self hρ0, mul_one]
      _ = (x i c).val / ρ * ((f : ℝ) * ρ) := by ring
  have hfρ_lo : 1 - 131 / 10 ^ 7 ≤ (f : ℝ) * ρ := by linarith [(abs_le.mp hfρ).1]
  have hfρ_hi : (f : ℝ) * ρ ≤ 1 + 131 / 10 ^ 7 := by linarith [(abs_le.mp hfρ).2]
  have hxf_lo : (2:ℝ) ^ (-126:ℤ) ≤ |(x i c).val * (f : ℝ)| := by
    rw [hxf_eq, abs_mul, abs_of_pos (by linarith : (0:ℝ) < (f : ℝ) * ρ)]
    have : (2:ℝ) ^ (-126:ℤ) ≤ (2:ℝ) ^ (-125:ℤ) * (1 - 131 / 10 ^ 7) := by norm_num
    nlinarith
  have hxf_hi : |(x i c).val * (f : ℝ)| ≤ 128 := by
    rw [hxf_eq, abs_mul, abs_of_pos (by linarith : (0:ℝ) < (f : ℝ) * ρ)]
    nlinarith [abs_nonneg ((x i c).val / ρ)]
  have hin1 : InRange (qv (x i c) * f) := by
    right
    constructor
    · have : ((1 / 2 ^ 126 : ℚ) : ℝ) ≤ ((|qv (x i c) * f| : ℚ) : ℝ) := by
        rw [Rat.cast_abs, Rat.cast_mul, qv_val]
        calc ((1 / 2 ^ 126 : ℚ) : ℝ) = (2:ℝ) ^ (-126:ℤ) := by norm_num
          _ ≤ _ := hxf_lo
      exact_mod_cast this
    · have : ((|qv (x i c) * f| : ℚ) : ℝ) ≤ ((2 ^ 127 : ℚ) : ℝ) := by
        rw [Rat.cast_abs, Rat.cast_mul, qv_val]
        calc |(x i c).val * (f : ℝ)| ≤ 128 := hxf_hi
          _ ≤ ((2 ^ 127 : ℚ) : ℝ) := by norm_num
      exact_mod_cast this
  have hsc := hEL.scale.inside hin1
  have hpclose : |(p : ℝ) - (x i c).val * (f : ℝ)| ≤ |(x i c).val * (f : ℝ)| / 2 ^ 24 := by
    have := hsc.close
    have h2 : ((|p - qv (x i c) * f| : ℚ) : ℝ) ≤ ((|qv (x i c) * f| / 2 ^ 24 : ℚ) : ℝ) := by exact_mod_cast this
    push_cast at h2
    rwa [qv_val] at h2
  have hp := scale_step hρ hfρ hpclose
  -- the gain is 1, and the product with it changes nothing
  have hw : w = 1 := by
    have h1 : (1 : ℚ) + 0 = 1 := by norm_num
    have hin : InRange ((1 : ℚ) + 0) := by rw [h1]; right; constructor <;> norm_num
    have := (hEL.gain.inside hin).exact (by rw [h1]; exact ⟨1, 0, by norm_num, by norm_num⟩)
    rw [this, h1]
  rw [hw] at hEL
  have hp16 : |(p : ℝ) - (x i c).val / ρ| ≤ (2:ℝ) ^ (-16:ℤ) * |(x i c).val / ρ| := hp
  have hp_lo : (2:ℝ) ^ (-126:ℤ) ≤ |(p : ℝ)| := by
    have h1 := abs_sub_abs_le_abs_sub ((x i c).val / ρ) (p : ℝ)
    rw [abs_sub_comm] at h1
    have e16 : (2:ℝ) ^ (-16:ℤ) = 1 / 65536 := by norm_num
    have hp16' := hp16
    rw [e16] at hp16'
    have h2 : (2:ℝ) ^ (-126:ℤ) ≤ (2:ℝ) ^ (-125:ℤ) * (1 - 1 / 65536) := by norm_num
    have h3 : (2:ℝ) ^ (-125:ℤ) * (1 - 1 / 65536) ≤ |(x i c).val / ρ| * (1 - 1 / 65536) :=
      mul_le_mul_of_nonneg_right hne (by norm_num)
    have h4 : |(x i c).val / ρ| * (1 - 1 / 65536) ≤ |(p : ℝ)| := by
      have h5 := h1.trans hp16'
      nlinarith [h5]
    exact h2.trans (h3.trans h4)
  have hp_hi : |(p : ℝ)| ≤ 128 := by
    have h1 := abs_sub_abs_le_abs_sub (p : ℝ) ((x i c).val / ρ)
    have : (2:ℝ) ^ (-16:ℤ) ≤ 1 := by norm_num
    nlinarith [abs_nonneg ((x i c).val / ρ)]
  have hinp : InRange p := by
    right
    constructor
    · have : ((1 / 2 ^ 126 : ℚ) : ℝ) ≤ ((|p| : ℚ) : ℝ) := by
        rw [Rat.cast_abs]
        calc ((1 / 2 ^ 126 : ℚ) : ℝ) = (2:ℝ) ^ (-126:ℤ) := by norm_num
          _ ≤ _ := hp_lo
      exact_mod_cast this
    · have : ((|p| : ℚ) : ℝ) ≤ ((2 ^ 127 : ℚ) : ℝ) := by
        rw [Rat.cast_abs]
        calc |(p : ℝ)| ≤ 128 := hp_hi
          _ ≤ ((2 ^ 127 : ℚ) : ℝ) := by norm_num
      exact_mod_cast this
  have hq : q = p := by
    have h := (hEL.prod.inside (by rw [mul_one]; exact hinp)).exact (by rw [mul_one]; exact hsc.bits)
    rwa [mul_one] at h
  rw [hq] at hEL
  have hout := hEL.out.inside hinp
  have hp127 : |p| ≤ 2 ^ 127 := hinp.elim (fun h => by rw [h, abs_zero]; norm_num) (fun h => h.2)
  exact ⟨(p : ℝ), hp16, isRound_of_round8 (K.rms x i c) p hp127 hout⟩

/-- **the norm clause of the kernel rules (contract v3's rms_tight) from the library**, for the norm lengths of the network:
from Lib32 for every norm, the depth condition for the norms of more than 200 entries, and the floor of the range -/
theorem rms_tight_of_lib {K : Kernel} {L : Lib} {Ns : Finset ℕ} (hNs : ∀ n ∈ Ns, n ≤ 4096)
    (hN : NormLib K L Ns) (hD : NormDepth K L 200 Ns) (hF : RmsFloor K Ns) :
    ∀ {I κ : Type} [Fintype κ] (x : I → κ → B16) (i : I), Sz2 Ns (Fintype.card κ) → (∀ c, (x i c).fin) →
    (∀ c, |(x i c).val| ≤ (2:ℝ) ^ (56:ℤ)) → ∀ c, (2:ℝ) ^ (-126:ℤ) ≤ |(x i c).val / rho (1 / 1000000) (x i)| →
      ∃ t, |t - (x i c).val / rho (1 / 1000000) (x i)| ≤ (2:ℝ) ^ (-16:ℤ) * |(x i c).val / rho (1 / 1000000) (x i)| ∧
        IsRound t (K.rms x i c) := by
  intro I κ _ x i hsz hfin hxb c hne
  by_cases h125 : (2:ℝ) ^ (-125:ℤ) ≤ |(x i c).val / rho (1 / 1000000) (x i)|
  · exact rms_of_libD x i (hNs _ hsz.2) hfin hxb (normLibD_all hN hD x i hsz hfin) c h125
  · exact hF x i hsz hfin hxb c hne (not_le.mp h125)

end TM.Lib32
