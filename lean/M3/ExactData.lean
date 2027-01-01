/-
M3.ExactData: whole-number checkers (evaluated by the kernel) for the designed rows of block v2, and the contract lemmas that turn
them into exact values: a matrix entry with a single nonzero product is that product (`lin_one`), a norm entry known to 2^-16 is known
bit for bit (`NetSem2.rms_known`), zero entries stay zero (`rms_zero`).
-/
import NetSem2.Exact3
import NetSem2.Bounds2
import Cert.BlockSpec
import Cert.Sound

open scoped BigOperators
open B16 NetSem

namespace NetSem2.M3

open Cert

variable {K : Kernel} {eps base : ℝ} {m0 Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}

/-! ### whole numbers of bit patterns -/

/-- the whole number of a bit pattern (value = iv * 2^-133) -/
def iv (b : Nat) : Int := (bv b).ival

/-- exponent field of a bit pattern -/
def exB (b : Nat) : Nat := (bv b).ex

/-- smallest gap of a bit pattern -/
def lg (b : Nat) : Int := lgap (bv b)

theorem val_iv (b : Nat) : (bv b).val = (iv b : ℝ) * (2:ℝ) ^ (-133:ℤ) := rfl

theorem ival_eq_of_val_eq {a b : B16} (h : a.val = b.val) : a.ival = b.ival := by
  unfold B16.val at h
  have h2 : (2:ℝ) ^ (-133:ℤ) ≠ 0 := by positivity
  exact_mod_cast mul_right_cancel₀ h2 h

theorem val_eq_zero_of_iv {b : Nat} (h : iv b = 0) : (bv b).val = 0 := by rw [val_iv, h]; simp

theorem iv_of_val_zero {a : B16} (h : a.val = 0) : a.ival = 0 := by
  unfold B16.val at h
  have h2 : (2:ℝ) ^ (-133:ℤ) ≠ 0 := by positivity
  exact_mod_cast (mul_eq_zero.mp h).resolve_right h2

/-- product of two bit patterns against a third -/
theorem val_mul_of_iv {w s r : Nat} (h : iv w * iv s = iv r * 2 ^ 133) : (bv w).val * (bv s).val = (bv r).val := by
  rw [val_iv, val_iv, val_iv]
  have h' : (iv w : ℝ) * (iv s : ℝ) = (iv r : ℝ) * 2 ^ 133 := by exact_mod_cast h
  have e : (2:ℝ) ^ (-133:ℤ) * 2 ^ 133 = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]; norm_num
  calc (iv w : ℝ) * (2:ℝ) ^ (-133:ℤ) * ((iv s : ℝ) * (2:ℝ) ^ (-133:ℤ))
      = ((iv w : ℝ) * (iv s : ℝ)) * ((2:ℝ) ^ (-133:ℤ) * (2:ℝ) ^ (-133:ℤ)) := by ring
    _ = (iv r : ℝ) * ((2:ℝ) ^ (-133:ℤ) * 2 ^ 133) * (2:ℝ) ^ (-133:ℤ) := by rw [h']; ring
    _ = (iv r : ℝ) * (2:ℝ) ^ (-133:ℤ) := by rw [e, mul_one]

theorem abs_val_of_iv {b : Nat} {n : ℕ} (h : |iv b| ≤ 2 ^ n) : |(bv b).val| ≤ (2:ℝ) ^ ((n:ℤ) - 133) := abs_val_le h

/-- a normal bf16 number as a whole multiple of a power of two, with at most 8 bits -/
theorem val_rep (b : B16) (hb : 1 ≤ b.ex) :
    b.val = ((if b.neg then -((128 + b.fr : ℕ) : ℤ) else ((128 + b.fr : ℕ) : ℤ)) : ℝ) * (2:ℝ) ^ ((b.ex : ℤ) - 134) := by
  unfold B16.val B16.ival B16.mag
  rw [if_neg (by omega : b.ex ≠ 0)]
  have e : (2:ℝ) ^ ((b.ex : ℤ) - 134) = (2:ℝ) ^ (b.ex - 1) * (2:ℝ) ^ (-133:ℤ) := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
    congr 1; push_cast [Nat.cast_sub hb]; ring
  rw [e]
  split_ifs <;> push_cast <;> ring

/-! ### checkers -/

/-- the bracket condition of `rho_bounds` for a list of n bit patterns, eps = en / ed -/
def brk (l : List Nat) (n en ed : Nat) (R : Int) : Bool :=
  decide (0 < R) && decide (R ^ 2 * 2 ^ 186 * ((n : ℤ) * ed) ≤ (l.map fun b => iv b ^ 2).sum * ed + (n : ℤ) * en * 2 ^ 266) &&
    decide ((l.map fun b => iv b ^ 2).sum * ed + (n : ℤ) * en * 2 ^ 266 ≤ (R + 1) ^ 2 * 2 ^ 186 * ((n : ℤ) * ed))

/-- x normalised (scale bracket R) is the bit pattern b: the entry condition of `rms_known`, normal range, b finite with ex >= 2 -/
def knw (x b : Nat) (R : Int) : Bool :=
  decide (2 * (65536 * max |iv x * 2 ^ 40 - iv b * R| |iv x * 2 ^ 40 - iv b * (R + 1)| + |iv x| * 2 ^ 40) < lg b * R * 65536) &&
  decide (R + 1 ≤ |iv x| * 2 ^ 33) && finB b && decide (2 ≤ exB b)

/-- x normalised (scale bracket R) rounds to the power of two b, which lies below x in size: the gap above b is twice the gap below
(the case that `knw` treats too strictly) -/
def knw_up (x b : Nat) (R : Int) : Bool :=
  decide ((bv b).fr = 0) && decide ((bv b).neg = (bv x).neg) && decide (iv x ≠ 0) &&
  decide (|iv b| * (R + 1) * 65536 ≤ |iv x| * 2 ^ 40 * 65535) &&
  decide (2 * (|iv x| * 2 ^ 40 * 65537 - |iv b| * R * 65536) < 2 ^ (exB b - 1) * R * 65536) &&
  decide (R + 1 ≤ |iv x| * 2 ^ 33) && finB b && decide (2 ≤ exB b)

/-- one designed row: length, finite entries below 2^20, scale bracket, its primary identity entry normalises to sigb t, the other
primary channels and the veto support hold zeros -/
def chkRow1 (ND : Nat) (prim sigb veto : List Nat) (t : Nat) (row : List Nat) (R : Int) : Bool :=
  decide (row.length = 1024) && row.all (fun b => finB b && decide (|iv b| ≤ 2 ^ 153)) && brk row 1024 1 1000000 R &&
  knw (row.getD (prim.getD t 0) 0) (sigb.getD t 0) R &&
  (List.range ND).all (fun t' => t' == t || iv (row.getD (prim.getD t' 0) 0) == 0) &&
  veto.all (fun c => iv (row.getD c 0) == 0)

def chkRows (ND : Nat) (prim sigb veto : List Nat) (drows : List (List Nat)) (Rrow : List Int) : Bool :=
  decide (prim.length = ND) && prim.all (fun c => decide (c < 1024)) &&
  (List.range ND).all fun t => chkRow1 ND prim sigb veto t (drows.getD t []) (Rrow.getD t 0)

/-- products of the matrix entries at the primary channel of token t with sigb t: the bit pattern sel i fi t, exactly -/
def chkMat (rows : List RowSpec) (vq ND : Nat) (prim sigb : List Nat) (NI : Nat) (sel : Nat → Nat → Nat → Nat) : Bool :=
  (List.range NI).all fun i => (List.range 128).all fun fi => (List.range ND).all fun t =>
    finB (entryBits rows vq (i * 128 + fi) (prim.getD t 0)) &&
    decide (iv (entryBits rows vq (i * 128 + fi) (prim.getD t 0)) * iv (sigb.getD t 0) = iv (sel i fi t) * 2 ^ 133) &&
    finB (sel i fi t) &&
    (decide (iv (sel i fi t) = 0) || (decide (8 ≤ exB (sel i fi t)) && decide (1 ≤ exB (entryBits rows vq (i * 128 + fi) (prim.getD t 0)))))

/-- a raw vector v (128 entries) normalises to hat (scale bracket R) -/
def chkNorm1 (v hat : List Nat) (R : Int) : Bool :=
  v.all (fun b => finB b && decide (|iv b| ≤ 2 ^ 189)) && brk v 128 1 1000000 R && decide (v.length = 128) &&
  (List.range 128).all fun fi => if iv (v.getD fi 0) = 0 then iv (hat.getD fi 0) == 0 && finB (hat.getD fi 0) else
    (knw (v.getD fi 0) (hat.getD fi 0) R || knw_up (v.getD fi 0) (hat.getD fi 0) R)

def chkNorm (vs hats : List (List Nat)) (RR : List Int) : Bool :=
  (List.range vs.length).all fun i => chkNorm1 (vs.getD i []) (hats.getD i []) (RR.getD i 0)

/-- the products with the key-norm weights round to the keys -/
def chkKey1 (kn kh ky : List Nat) : Bool :=
  (List.range 128).all fun fi =>
    finB (kn.getD fi 0) && decide (|iv (kn.getD fi 0)| ≤ 2 ^ 153) && finB (kh.getD fi 0) && finB (ky.getD fi 0) &&
    (if iv (kh.getD fi 0) = 0 then iv (ky.getD fi 0) == 0 else
      decide (2 * |iv (kn.getD fi 0) * iv (kh.getD fi 0) - iv (ky.getD fi 0) * 2 ^ 133| < lg (ky.getD fi 0) * 2 ^ 133) &&
      decide (2 ≤ exB (ky.getD fi 0)))

def chkKey (kn : List Nat) (khs kys : List (List Nat)) : Bool :=
  (List.range khs.length).all fun c => chkKey1 kn (khs.getD c []) (kys.getD c [])

/-- which channels the q, k, v rows read -/
def chkStruct (q k v : List RowSpec) (vq : Nat) (prim vprim veto : List Nat) : Bool :=
  q.all (fun r => r.vexp.isNone && r.rest.all fun e => decide (e.1 ∈ prim)) &&
  k.all (fun r => r.rest.all fun e => decide (e.1 ∈ prim)) &&
  v.all (fun r => r.vexp.isNone && r.rest.all fun e => decide (e.1 ∈ vprim)) &&
  (List.range 1024).all (fun c => fld vq c % 32768 == 0 || decide (c ∈ veto)) &&
  veto.all (fun c => !decide (c ∈ prim))

/-! ### soundness of the checkers -/

theorem all_range {P : ℕ → Bool} {n : ℕ} (h : (List.range n).all P = true) : ∀ i < n, P i = true := by
  intro i hi
  exact List.all_eq_true.mp h i (List.mem_range.mpr hi)

theorem restAt_zero : ∀ (rest : List (Nat × Nat)) (c : Nat), (∀ e ∈ rest, e.1 ≠ c) → restAt rest c = 0
  | [], _, _ => rfl
  | e :: es, c, h => by
    simp only [restAt]
    rw [if_neg (h e (List.mem_cons_self ..))]
    exact restAt_zero es c fun e' he' => h e' (List.mem_cons_of_mem _ he')

/-- entries of q rows outside the primary channels are zero -/
theorem entry_q_zero {q k v : List RowSpec} {vq : Nat} {prim vprim veto : List Nat} (h : chkStruct q k v vq prim vprim veto = true)
    (i c : Nat) (hc : c ∉ prim) : entryBits q vq i c = 0 := by
  simp only [chkStruct, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hq, -⟩, -⟩, -⟩, -⟩ := h
  unfold entryBits
  cases hf : q.find? (fun r => r.i == i) with
  | none => rfl
  | some r =>
    have hr := List.all_eq_true.mp hq r (find_mem hf)
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hr
    simp only [hr.1]
    apply restAt_zero
    intro e he hec
    have := List.all_eq_true.mp hr.2 e he
    rw [hec] at this
    exact hc (of_decide_eq_true this)

/-- entries of k rows outside the primary channels and the veto support are zero -/
theorem entry_k_zero {q k v : List RowSpec} {vq : Nat} {prim vprim veto : List Nat} (h : chkStruct q k v vq prim vprim veto = true)
    (i c : Nat) (hc : c ∉ prim) (hc2 : c ∉ veto) (hc3 : c < 1024) : entryBits k vq i c = 0 := by
  simp only [chkStruct, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨-, hk⟩, -⟩, hv⟩, -⟩ := h
  have hf0 : fld vq c % 32768 = 0 := by
    have := all_range hv c hc3
    simp only [Bool.or_eq_true, beq_iff_eq] at this
    rcases this with h1 | h1
    · exact h1
    · exact absurd (of_decide_eq_true h1) hc2
  unfold entryBits
  cases hf : k.find? (fun r => r.i == i) with
  | none => rfl
  | some r =>
    have hr := List.all_eq_true.mp hk r (find_mem hf)
    have hz : restAt r.rest c = 0 := by
      apply restAt_zero
      intro e he hec
      have := List.all_eq_true.mp hr e he
      rw [hec] at this
      exact hc (of_decide_eq_true this)
    cases hv : r.vexp with
    | none => simp only [hv]; exact hz
    | some kx => simp only [hv, hf0, if_true]; exact hz

/-- entries of v rows outside the value channels are zero -/
theorem entry_v_zero {q k v : List RowSpec} {vq : Nat} {prim vprim veto : List Nat} (h : chkStruct q k v vq prim vprim veto = true)
    (i c : Nat) (hc : c ∉ vprim) : entryBits v vq i c = 0 := by
  simp only [chkStruct, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨-, -⟩, hv⟩, -⟩, -⟩ := h
  unfold entryBits
  cases hf : v.find? (fun r => r.i == i) with
  | none => rfl
  | some r =>
    have hr := List.all_eq_true.mp hv r (find_mem hf)
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hr
    simp only [hr.1]
    apply restAt_zero
    intro e he hec
    have := List.all_eq_true.mp hr.2 e he
    rw [hec] at this
    exact hc (of_decide_eq_true this)

/-- a sum over the indices of a list of length N -/
theorem sum_getD {R : Type} [AddCommMonoid R] (g : Nat → R) :
    ∀ (l : List Nat) (N : ℕ), l.length = N → ∑ i : Fin N, g (l.getD i.val 0) = (l.map g).sum
  | [], N, h => by subst h; simp
  | a :: l, N, h => by
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by simp at h; omega⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ, List.map_cons, List.sum_cons]
    rw [sum_getD g l N' (by simpa using h)]

/-- the scale bracket of a row given by a list -/
theorem brk_rho {n : ℕ} (hn : 0 < n) {κ : Type} [Fintype κ] (x : κ → B16) (hc : Fintype.card κ = n) (l : List Nat) (R : Int)
    (hsum : ∑ c, (x c).ival ^ 2 = (l.map fun b => iv b ^ 2).sum) (h : brk l n 1 1000000 R = true) :
    (R : ℝ) / 2 ^ 40 ≤ rho ((1 : ℕ) / (1000000 : ℕ)) x ∧ rho ((1 : ℕ) / (1000000 : ℕ)) x ≤ (R + 1 : ℝ) / 2 ^ 40 := by
  simp only [brk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  exact rho_bounds x hc hn (by norm_num) R h0.le (by rw [hsum]; exact h1) (by rw [hsum]; exact h2)

/-- a matrix entry with a single nonzero product, a normal bf16 number: the stored result is that number -/
theorem lin_one (hK : K.Ok2 eps m0 Tmax Ws Ns) {T : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] (w : ι → κ → B16) (x : Fin T → κ → B16)
    (p : Fin T) (i : ι) (hs : Sh2 Ws ι κ) (hw : ∀ c, (w i c).fin) (hx : ∀ c, (x p c).fin)
    (hbig : ∑ c, |(w i c).val * (x p c).val| ≤ (2:ℝ) ^ (120:ℤ)) (c0 : κ) (h0 : ∀ c, c ≠ c0 → (w i c).val * (x p c).val = 0)
    (b : B16) (hb : b.fin) (hb8 : 8 ≤ b.ex) (hbv : (w i c0).val * (x p c0).val = b.val) (hN : Nrm (w i c0) ∧ Nrm (x p c0)) :
    (K.lin w x p i).fin ∧ (K.lin w x p i).val = b.val := by
  classical
  obtain ⟨t, ht, hr⟩ := hK.lin_ok w x p i hs hw hx hbig
  have hsum : ∑ c, (w i c).val * (x p c).val = b.val := by
    rw [Finset.sum_eq_single c0 (fun c _ hc => h0 c hc) (by simp)]; exact hbv
  obtain ⟨z, hz8, hrep⟩ : ∃ z : ℤ, |z| ≤ 256 ∧ b.val = (z : ℝ) * (2:ℝ) ^ ((b.ex : ℤ) - 134) := by
    refine ⟨if b.neg then -((128 + b.fr : ℕ) : ℤ) else ((128 + b.fr : ℕ) : ℤ), ?_, ?_⟩
    swap
    · rw [val_rep b (by omega)]; split_ifs <;> push_cast <;> ring
    have hf := b.fr_lt
    split_ifs
    · rw [abs_neg, abs_of_nonneg (by positivity)]; push_cast; omega
    · rw [abs_of_nonneg (by positivity)]; push_cast; omega
  have hte : t = ∑ c, (w i c).val * (x p c).val := by
    apply ht.exact ((b.ex : ℤ) - 134) (by omega)
    · intro c
      by_cases hc : c = c0
      · subst hc; exact Or.inr hN
      · exact Or.inl (h0 c hc)
    · intro c
      by_cases hc : c = c0
      · subst hc; exact ⟨z, by rw [hbv, hrep]⟩
      · exact ⟨0, by rw [h0 c hc]; simp⟩
    · have : ∑ c, |(w i c).val * (x p c).val| = |b.val| := by
        rw [Finset.sum_eq_single c0 (fun c _ hc => by rw [h0 c hc, abs_zero]) (by simp), hbv]
      rw [this, hrep, abs_mul, abs_of_pos (by positivity : (0:ℝ) < (2:ℝ) ^ ((b.ex : ℤ) - 134))]
      have : |(z : ℝ)| ≤ 256 := by exact_mod_cast hz8
      have h256 : (256:ℝ) = (2:ℝ) ^ (8:ℤ) := by norm_num
      rw [h256] at this
      exact mul_le_mul_of_nonneg_right this (by positivity)
  exact ⟨hr.fin, hr.exact hb (by rw [hte, hsum])⟩

/-- the norm of a zero entry is zero (contract v2) -/
theorem rms_zero (hK : K.Ok2 eps m0 Tmax Ws Ns) {I κ : Type} [Fintype κ] (x : I → κ → B16) (i : I) (c : κ)
    (hsz : Sz2 Ns (Fintype.card κ)) (hfin : ∀ c, (x i c).fin) (hbig : ∀ c, |(x i c).val| ≤ (2:ℝ) ^ (56:ℤ)) (h0 : (x i c).val = 0) :
    (K.rms x i c).fin ∧ (K.rms x i c).val = 0 := by
  obtain ⟨t, ht, hr⟩ := hK.rms_ok x i hsz hfin hbig c
  rw [h0, zero_div, abs_zero, mul_zero] at ht
  have : t = 0 := by have := abs_nonneg (t - 0); rw [sub_zero] at ht this; exact abs_eq_zero.mp (le_antisymm ht this)
  rw [this] at hr
  exact ⟨hr.fin, hr.zero⟩

/-- a norm entry whose row is known by its values, checked by `knw` against b -/
theorem rms_knw (hK : K.Ok3 eps base m0 Tmax Pmax Ws Ns) {I κ : Type} [Fintype κ]
    (x : I → κ → B16) (i : I) (c : κ) (hsz : Sz2 Ns (Fintype.card κ)) (hfin : ∀ c, (x i c).fin)
    (hbig : ∀ c, |(x i c).val| ≤ (2:ℝ) ^ (56:ℤ)) {R : ℤ} (h1 : (R:ℝ) / 2 ^ 40 ≤ rho eps (x i)) (h2 : rho eps (x i) ≤ (R + 1 : ℝ) / 2 ^ 40)
    (hR : 0 < R) (xb b : Nat) (hxb : (x i c).val = (bv xb).val) (hk : knw xb b R = true) :
    (K.rms x i c).fin ∧ (K.rms x i c).val = (bv b).val := by
  simp only [knw, Bool.and_eq_true, decide_eq_true_eq] at hk
  obtain ⟨⟨⟨hc, hn⟩, hbf⟩, hex⟩ := hk
  have hiv : (x i c).ival = iv xb := ival_eq_of_val_eq hxb
  have hρ : 0 < rho eps (x i) := lt_of_lt_of_le (by positivity) h1
  have hnormal : (2:ℝ) ^ (-126:ℤ) ≤ |(x i c).val / rho eps (x i)| := by
    rw [abs_div, abs_of_pos hρ, le_div_iff₀ hρ]
    have hn' : ((R + 1 : ℤ) : ℝ) ≤ |(iv xb : ℝ)| * 2 ^ 33 := by exact_mod_cast hn
    rw [hxb, val_iv, abs_mul, abs_of_pos (by positivity : (0:ℝ) < (2:ℝ) ^ (-133:ℤ))]
    calc (2:ℝ) ^ (-126:ℤ) * rho eps (x i) ≤ (2:ℝ) ^ (-126:ℤ) * ((R + 1 : ℝ) / 2 ^ 40) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = ((R + 1 : ℤ) : ℝ) * ((2:ℝ) ^ (-126:ℤ) / 2 ^ 40) := by push_cast; ring
      _ ≤ |(iv xb : ℝ)| * 2 ^ 33 * ((2:ℝ) ^ (-126:ℤ) / 2 ^ 40) := mul_le_mul_of_nonneg_right hn' (by positivity)
      _ = |(iv xb : ℝ)| * (2:ℝ) ^ (-133:ℤ) := by
          have e : (2:ℝ) ^ 33 * ((2:ℝ) ^ (-126:ℤ) / 2 ^ 40) = (2:ℝ) ^ (-133:ℤ) := by norm_num [zpow_neg]
          rw [mul_assoc, e]
  have hc' : 2 * (65536 * max |(x i c).ival * 2 ^ 40 - (bv b).ival * R| |(x i c).ival * 2 ^ 40 - (bv b).ival * (R + 1)| +
      |(x i c).ival| * 2 ^ 40) < lgap (bv b) * R * 65536 := by rw [hiv]; exact hc
  have hr := rms_known hK x i c hsz hfin hbig hR h1 h2 (bv_fin hbf) hex hc' hnormal
  refine ⟨?_, hr⟩
  obtain ⟨t, -, hr2⟩ := hK.rms_tight x i hsz hfin hbig c hnormal
  exact hr2.fin

/-- above a positive power of two the next bf16 number is a full step 2^(ex-1) away -/
theorem gap_up_pos {b r : B16} (hex : 2 ≤ b.ex) (hfr : b.fr = 0) (hpos : b.neg = false) (h : b.ival < r.ival) :
    b.ival + 2 ^ (b.ex - 1) ≤ r.ival := by
  have hbm : (b.mag : ℤ) = 128 * 2 ^ (b.ex - 1) := by
    unfold B16.mag; rw [if_neg (by omega), hfr]; push_cast; ring
  have hbi : b.ival = b.mag := by unfold B16.ival; rw [hpos]; rfl
  have hrpos : r.neg = false := by
    by_contra hn
    have : r.ival = -(r.mag : ℤ) := by unfold B16.ival; simp [Bool.not_eq_false] at hn; rw [hn]; rfl
    have : (0:ℤ) ≤ b.mag := by positivity
    have : (0:ℤ) ≤ r.mag := by positivity
    omega
  have hri : r.ival = r.mag := by unfold B16.ival; rw [hrpos]; rfl
  obtain ⟨m, k, hm, hm255, -⟩ := r.mag_shape
  rw [hbi, hri] at h ⊢
  rw [hbm] at h ⊢
  rw [hm] at h ⊢
  generalize hee : b.ex - 1 = e at h ⊢
  push_cast at h ⊢
  rcases le_or_gt e k with hk | hk
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    have h2 : (2:ℤ) ^ (e + j) = 2 ^ e * 2 ^ j := pow_add 2 e j
    rw [h2] at h ⊢
    have hp : (0:ℤ) < 2 ^ e := by positivity
    have h3 : (128:ℤ) < m * 2 ^ j := by nlinarith
    nlinarith
  · exfalso
    have h4 : (2:ℤ) ^ k ≤ 2 ^ (e - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h5 : (2:ℤ) ^ e = 2 * 2 ^ (e - 1) := by
      rw [← pow_succ']; congr 1; omega
    have hm' : (m:ℤ) ≤ 255 := by exact_mod_cast hm255
    have : (m:ℤ) * 2 ^ k ≤ 255 * 2 ^ (e - 1) := mul_le_mul hm' h4 (by positivity) (by norm_num)
    rw [h5] at h
    have : (0:ℤ) < 2 ^ (e - 1) := by positivity
    linarith

/-- the same below a negative power of two -/
theorem gap_up_neg {b r : B16} (hex : 2 ≤ b.ex) (hfr : b.fr = 0) (hneg : b.neg = true) (h : r.ival < b.ival) :
    r.ival + 2 ^ (b.ex - 1) ≤ b.ival := by
  have hbm : (b.mag : ℤ) = 128 * 2 ^ (b.ex - 1) := by
    unfold B16.mag; rw [if_neg (by omega), hfr]; push_cast; ring
  have hbi : b.ival = -(b.mag : ℤ) := by unfold B16.ival; rw [hneg]; rfl
  have hrneg : r.neg = true := by
    by_contra hn
    have : r.ival = (r.mag : ℤ) := by unfold B16.ival; simp at hn; rw [hn]; rfl
    have : (0:ℤ) ≤ b.mag := by positivity
    have : (0:ℤ) ≤ r.mag := by positivity
    omega
  have hri : r.ival = -(r.mag : ℤ) := by unfold B16.ival; rw [hrneg]; rfl
  obtain ⟨m, k, hm, hm255, -⟩ := r.mag_shape
  rw [hbi, hri] at h ⊢
  rw [hbm] at h ⊢
  rw [hm] at h ⊢
  generalize hee : b.ex - 1 = e at h ⊢
  push_cast at h ⊢
  rcases le_or_gt e k with hk | hk
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    have h2 : (2:ℤ) ^ (e + j) = 2 ^ e * 2 ^ j := pow_add 2 e j
    rw [h2] at h ⊢
    have hp : (0:ℤ) < 2 ^ e := by positivity
    have h3 : (128:ℤ) < m * 2 ^ j := by nlinarith
    nlinarith
  · exfalso
    have he1 : 1 ≤ e := by omega
    have h4 : (2:ℤ) ^ k ≤ 2 ^ (e - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h5 : (2:ℤ) ^ e = 2 * 2 ^ (e - 1) := by
      rw [← pow_succ']; congr 1; omega
    have hm' : (m:ℤ) ≤ 255 := by exact_mod_cast hm255
    have : (m:ℤ) * 2 ^ k ≤ 255 * 2 ^ (e - 1) := mul_le_mul hm' h4 (by positivity) (by norm_num)
    rw [h5] at h
    have : (0:ℤ) < 2 ^ (e - 1) := by positivity
    linarith

/-- rounding to a power of two from the side of the larger gap -/
theorem round_up_known {b r : B16} {s : ℝ} (hex : 2 ≤ b.ex) (hfr : b.fr = 0) (hr : IsRound s r) (hb : b.fin)
    (hside : (b.neg = false ∧ b.val ≤ s) ∨ (b.neg = true ∧ s ≤ b.val))
    (h : 2 * |s - b.val| < (2:ℝ) ^ (b.ex - 1) * (2:ℝ) ^ (-133:ℤ)) : r.val = b.val := by
  by_contra hne
  have hi : r.ival ≠ b.ival := fun hh => hne (by unfold B16.val; rw [hh])
  have hround := hr.2 b hb
  have hu : (0:ℝ) < (2:ℝ) ^ (-133:ℤ) := by positivity
  rcases hside with ⟨hpos, hbs⟩ | ⟨hneg, hbs⟩
  · rcases lt_or_gt_of_ne hi with hlt | hgt
    · -- r below b
      have : r.val < b.val := by
        unfold B16.val; exact mul_lt_mul_of_pos_right (by exact_mod_cast hlt) hu
      rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ s - b.val)] at hround h
      rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ s - r.val)] at hround
      linarith
    · have hg := gap_up_pos hex hfr hpos hgt
      have : b.val + (2:ℝ) ^ (b.ex - 1) * (2:ℝ) ^ (-133:ℤ) ≤ r.val := by
        unfold B16.val
        have : ((b.ival : ℤ) : ℝ) + (2:ℝ) ^ (b.ex - 1) ≤ (r.ival : ℝ) := by exact_mod_cast hg
        nlinarith
      rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ s - b.val)] at hround h
      have : |s - r.val| ≥ r.val - s := by rw [abs_sub_comm]; exact le_abs_self _
      linarith
  · rcases lt_or_gt_of_ne hi with hlt | hgt
    · have hg := gap_up_neg hex hfr hneg hlt
      have : r.val + (2:ℝ) ^ (b.ex - 1) * (2:ℝ) ^ (-133:ℤ) ≤ b.val := by
        unfold B16.val
        have : ((r.ival : ℤ) : ℝ) + (2:ℝ) ^ (b.ex - 1) ≤ (b.ival : ℝ) := by exact_mod_cast hg
        nlinarith
      rw [abs_of_nonpos (by linarith : s - b.val ≤ 0)] at hround h
      have : |s - r.val| ≥ s - r.val := le_abs_self _
      linarith
    · have : b.val < r.val := by
        unfold B16.val; exact mul_lt_mul_of_pos_right (by exact_mod_cast hgt) hu
      rw [abs_of_nonpos (by linarith : s - b.val ≤ 0)] at hround h
      rw [abs_of_nonpos (by linarith : s - r.val ≤ 0)] at hround
      linarith

/-- a norm entry checked by `knw_up` -/
theorem rms_knw_up (hK : K.Ok3 eps base m0 Tmax Pmax Ws Ns) {I κ : Type} [Fintype κ]
    (x : I → κ → B16) (i : I) (c : κ) (hsz : Sz2 Ns (Fintype.card κ)) (hfin : ∀ c, (x i c).fin)
    (hbig : ∀ c, |(x i c).val| ≤ (2:ℝ) ^ (56:ℤ)) {R : ℤ} (h1 : (R:ℝ) / 2 ^ 40 ≤ rho eps (x i)) (h2 : rho eps (x i) ≤ (R + 1 : ℝ) / 2 ^ 40)
    (hR : 0 < R) (xb b : Nat) (hxb : (x i c).val = (bv xb).val) (hk : knw_up xb b R = true) :
    (K.rms x i c).fin ∧ (K.rms x i c).val = (bv b).val := by
  simp only [knw_up, Bool.and_eq_true, decide_eq_true_eq] at hk
  obtain ⟨⟨⟨⟨⟨⟨⟨hfr, hsg⟩, hx0⟩, hlo⟩, hhi⟩, hn⟩, hbf⟩, hex⟩ := hk
  have hρ : 0 < rho eps (x i) := lt_of_lt_of_le (by positivity) h1
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  have hu : (0:ℝ) < (2:ℝ) ^ (-133:ℤ) := by positivity
  have hxv : (x i c).val = (iv xb : ℝ) * (2:ℝ) ^ (-133:ℤ) := by rw [hxb, val_iv]
  have hbv : (bv b).val = (iv b : ℝ) * (2:ℝ) ^ (-133:ℤ) := val_iv b
  have hnormal : (2:ℝ) ^ (-126:ℤ) ≤ |(x i c).val / rho eps (x i)| := by
    rw [abs_div, abs_of_pos hρ, le_div_iff₀ hρ, hxv, abs_mul, abs_of_pos hu]
    have hn' : ((R + 1 : ℤ) : ℝ) ≤ |(iv xb : ℝ)| * 2 ^ 33 := by exact_mod_cast hn
    have e : (2:ℝ) ^ 33 * ((2:ℝ) ^ (-126:ℤ) / 2 ^ 40) = (2:ℝ) ^ (-133:ℤ) := by norm_num [zpow_neg]
    calc (2:ℝ) ^ (-126:ℤ) * rho eps (x i) ≤ (2:ℝ) ^ (-126:ℤ) * ((R + 1 : ℝ) / 2 ^ 40) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = ((R + 1 : ℤ) : ℝ) * ((2:ℝ) ^ (-126:ℤ) / 2 ^ 40) := by push_cast; ring
      _ ≤ |(iv xb : ℝ)| * 2 ^ 33 * ((2:ℝ) ^ (-126:ℤ) / 2 ^ 40) := mul_le_mul_of_nonneg_right hn' (by positivity)
      _ = |(iv xb : ℝ)| * (2:ℝ) ^ (-133:ℤ) := by rw [mul_assoc, e]
  obtain ⟨t, ht, hr⟩ := hK.rms_tight x i hsz hfin hbig c hnormal
  refine ⟨hr.fin, ?_⟩
  have h16 : (2:ℝ) ^ (-16:ℤ) = 1 / 65536 := by norm_num [zpow_neg]
  rw [h16] at ht
  -- name the pieces (no definitions behind the names)
  have hyρ : (x i c).val / rho eps (x i) * rho eps (x i) = (x i c).val := div_mul_cancel₀ _ hρ.ne'
  generalize hy : (x i c).val / rho eps (x i) = y at ht hyρ
  generalize hρg : rho eps (x i) = ρ at h1 h2 hρ hyρ
  rw [hxv] at hyρ
  generalize hu' : (2:ℝ) ^ (-133:ℤ) = u at hu hyρ hbv
  generalize hX : (iv xb : ℝ) = X at hyρ
  generalize hB : (iv b : ℝ) = Bv at hbv
  have hXa : |X| = |(iv xb : ℝ)| := by rw [hX]
  have hBa : |Bv| = |(iv b : ℝ)| := by rw [hB]
  have hlo' : |Bv| * ((R:ℝ) + 1) * 65536 ≤ |X| * 2 ^ 40 * 65535 := by
    rw [hXa, hBa]; exact_mod_cast hlo
  have hhi' : 2 * (|X| * 2 ^ 40 * 65537 - |Bv| * R * 65536) < (2:ℝ) ^ (exB b - 1) * R * 65536 := by
    rw [hXa, hBa]; exact_mod_cast hhi
  have F3a : (R:ℝ) ≤ ρ * 2 ^ 40 := by rwa [div_le_iff₀ (by positivity)] at h1
  have F3b : ρ * 2 ^ 40 ≤ (R:ℝ) + 1 := by rwa [le_div_iff₀ (by positivity)] at h2
  have e1 : |y| * ρ = |X| * u := by
    rw [← abs_of_pos hρ, ← abs_mul, hyρ, abs_mul, abs_of_pos hu]
  have ht1 : |y| * 65535 ≤ |t| * 65536 := by
    have := abs_sub_abs_le_abs_sub y t
    rw [abs_sub_comm] at this
    linarith
  have ht2 : |t| * 65536 ≤ |y| * 65537 := by
    have := abs_sub_abs_le_abs_sub t y
    linarith
  have hy0 := abs_nonneg y
  have hbabs : |(bv b).val| = |Bv| * u := by rw [hbv, abs_mul, abs_of_pos hu]
  -- |b| <= |t|
  have g1a : |Bv| * u * 65536 * ((R:ℝ) + 1) ≤ 65535 * |y| * ((R:ℝ) + 1) := by
    calc |Bv| * u * 65536 * ((R:ℝ) + 1) = u * (|Bv| * ((R:ℝ) + 1) * 65536) := by ring
      _ ≤ u * (|X| * 2 ^ 40 * 65535) := mul_le_mul_of_nonneg_left hlo' hu.le
      _ = 65535 * ((|y| * ρ) * 2 ^ 40) := by rw [e1]; ring
      _ = 65535 * (|y| * (ρ * 2 ^ 40)) := by ring
      _ ≤ 65535 * (|y| * ((R:ℝ) + 1)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num); exact mul_le_mul_of_nonneg_left F3b hy0
      _ = 65535 * |y| * ((R:ℝ) + 1) := by ring
  have g1b : |Bv| * u * 65536 ≤ 65535 * |y| := le_of_mul_le_mul_right g1a (by positivity)
  have hk1 : |(bv b).val| ≤ |t| := by rw [hbabs]; linarith
  -- 2 (|t| - |b|) < upper gap
  have g2a : 2 * (|t| - |Bv| * u) * ((R:ℝ) * 65536) < (2:ℝ) ^ (exB b - 1) * u * ((R:ℝ) * 65536) := by
    have a1 : 2 * (R:ℝ) * (|t| * 65536) ≤ 2 * (R:ℝ) * (|y| * 65537) := mul_le_mul_of_nonneg_left ht2 (by positivity)
    have a2 : |y| * (R:ℝ) ≤ |X| * u * 2 ^ 40 := by
      calc |y| * (R:ℝ) ≤ |y| * (ρ * 2 ^ 40) := mul_le_mul_of_nonneg_left F3a hy0
        _ = (|y| * ρ) * 2 ^ 40 := by ring
        _ = |X| * u * 2 ^ 40 := by rw [e1]
    have a3 : u * (2 * (|X| * 2 ^ 40 * 65537 - |Bv| * R * 65536)) < u * ((2:ℝ) ^ (exB b - 1) * R * 65536) :=
      mul_lt_mul_of_pos_left hhi' hu
    nlinarith [a1, a2, a3]
  have hk2 : 2 * (|t| - |(bv b).val|) < (2:ℝ) ^ (exB b - 1) * u := by
    rw [hbabs]; exact lt_of_mul_lt_mul_right g2a (by positivity)
  have hbex : (bv b).ex = exB b := rfl
  -- signs: y has the sign of x, t the sign of y, b the sign of x
  have hsgn : ∀ a : B16, a.neg = false → 0 ≤ a.ival := by
    intro a ha; unfold B16.ival; rw [ha]; simp
  have hsgn2 : ∀ a : B16, a.neg = true → a.ival ≤ 0 := by
    intro a ha; unfold B16.ival; rw [ha]; simp
  have hX0 : X ≠ 0 := by rw [← hX]; exact_mod_cast hx0
  have hyX : y * ρ = X * u := hyρ
  rw [← hu'] at hk2
  apply round_up_known (hex.trans_eq hbex.symm) hfr hr (bv_fin hbf)
  · rcases Bool.eq_false_or_eq_true (bv b).neg with hbn | hbn
    · have hxn : (bv xb).neg = true := by rw [← hsg]; exact hbn
      have hXn : X < 0 := lt_of_le_of_ne (by rw [← hX]; exact_mod_cast hsgn2 _ hxn) hX0
      have hyn : y < 0 := by
        by_contra hc; push_neg at hc
        have : 0 ≤ y * ρ := mul_nonneg hc hρ.le
        rw [hyX] at this
        have : X * u < 0 := mul_neg_of_neg_of_pos hXn hu
        linarith
      have htn : t < 0 := by
        have := abs_le.mp ht; rw [abs_of_neg hyn] at this; linarith [this.2]
      have hbn' : (bv b).val ≤ 0 := by
        rw [val_iv]; exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hsgn2 _ hbn) (by positivity)
      right
      refine ⟨hbn, ?_⟩
      rw [abs_of_neg htn, abs_of_nonpos hbn'] at hk1
      linarith
    · have hxn : (bv xb).neg = false := by rw [← hsg]; exact hbn
      have hXp : 0 < X := lt_of_le_of_ne (by rw [← hX]; exact_mod_cast hsgn _ hxn) (Ne.symm hX0)
      have hyp : 0 < y := by
        by_contra hc; push_neg at hc
        have : y * ρ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc hρ.le
        rw [hyX] at this
        have : 0 < X * u := mul_pos hXp hu
        linarith
      have htp : 0 < t := by
        have := abs_le.mp ht; rw [abs_of_pos hyp] at this; linarith [this.1]
      have hbp : 0 ≤ (bv b).val := by
        rw [val_iv]; exact mul_nonneg (by exact_mod_cast hsgn _ hbn) (by positivity)
      left
      refine ⟨hbn, ?_⟩
      rw [abs_of_pos htp, abs_of_nonneg hbp] at hk1
      linarith
  · rcases Bool.eq_false_or_eq_true (bv b).neg with hbn | hbn
    · have hxn : (bv xb).neg = true := by rw [← hsg]; exact hbn
      have hXn : X < 0 := lt_of_le_of_ne (by rw [← hX]; exact_mod_cast hsgn2 _ hxn) hX0
      have hyn : y < 0 := by
        by_contra hc; push_neg at hc
        have : 0 ≤ y * ρ := mul_nonneg hc hρ.le
        rw [hyX] at this
        have : X * u < 0 := mul_neg_of_neg_of_pos hXn hu
        linarith
      have htn : t < 0 := by
        have := abs_le.mp ht; rw [abs_of_neg hyn] at this; linarith [this.2]
      have hbn' : (bv b).val ≤ 0 := by
        rw [val_iv]; exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hsgn2 _ hbn) (by positivity)
      rw [abs_of_neg htn, abs_of_nonpos hbn'] at hk1 hk2
      rw [abs_of_nonpos (by linarith : t - (bv b).val ≤ 0), hbex]
      linarith
    · have hxn : (bv xb).neg = false := by rw [← hsg]; exact hbn
      have hXp : 0 < X := lt_of_le_of_ne (by rw [← hX]; exact_mod_cast hsgn _ hxn) (Ne.symm hX0)
      have hyp : 0 < y := by
        by_contra hc; push_neg at hc
        have : y * ρ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc hρ.le
        rw [hyX] at this
        have : 0 < X * u := mul_pos hXp hu
        linarith
      have htp : 0 < t := by
        have := abs_le.mp ht; rw [abs_of_pos hyp] at this; linarith [this.1]
      have hbp : 0 ≤ (bv b).val := by
        rw [val_iv]; exact mul_nonneg (by exact_mod_cast hsgn _ hbn) (by positivity)
      rw [abs_of_pos htp, abs_of_nonneg hbp] at hk1 hk2
      rw [abs_of_nonneg (by linarith : 0 ≤ t - (bv b).val), hbex]
      linarith

end NetSem2.M3
