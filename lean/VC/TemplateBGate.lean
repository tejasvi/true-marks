/-
VC.TemplateBGate: soundness of the class gate check of VC.TemplateBGateChk (the gate part of lemma R1 for the 4B reading).
A class gate k reads 16 source columns c of the copied normalised row with the effective weights Lam_c = j_c 2^(u - ue_c)
(|j_c| <= 255, whole numbers) and anchor parts that make its own token's gate exactly 128.  For every other ordinary row t the gate
is at most -128 when, with N = Σ Lam_c E_t[c] and P = Σ |Lam_c E_t[c]|,
  (N + κ P) / ρ(E_t) <= Bs_k / 2^40,   κ = 385 / 2^15 = 2^-7 + 2^-8 (1 + 2^-7)
(one ulp of the stored normalised entry, the gate row's LinVal8) and Bs_k / 2^40 <= S_k - 256 - Σ |a_i| / 16 - 2^-40.
The check tests this in whole numbers, without a square root: X / ρ <= B as X^2 <= B^2 ρ^2 (`gateChk_sound`), for every eps >= 10^-6
in ρ.  `gateRowChk_sound` states it for one row over Cert.rowE, `gate_rows_ok` for every row of a table stored in chunks.
-/
import VC.TemplateBGateChk
import Cert.Sound
import NetSem2.Contract3
import NetSem.Bridge

open scoped BigOperators
open B16 NetSem NetSem2

namespace VC.TB

/-! ## The squares of a row -/

theorem magR_eq (b : Nat) : magR b = Cert.magOf b := by
  have e1 : magR b = cond (Nat.beq (b / 128 % 256) 0) (b % 128) ((128 + b % 128) * 2 ^ (b / 128 % 256 - 1)) := rfl
  rw [e1]
  unfold Cert.magOf
  by_cases h : b / 128 % 256 = 0
  · have hb : Nat.beq (b / 128 % 256) 0 = true := by rw [Nat.beq_eq]; exact h
    rw [hb, if_pos h]
    rfl
  · have hb : Nat.beq (b / 128 % 256) 0 = false := by
      cases hc : Nat.beq (b / 128 % 256) 0
      · rfl
      · rw [Nat.beq_eq] at hc; exact absurd hc h
    rw [hb, if_neg h]
    rfl

theorem sqGo_eq (k : Nat) : ∀ P, sqGo k P = ∑ c ∈ Finset.range (2 ^ k), Cert.magOf (Cert.fld P c) * Cert.magOf (Cert.fld P c) := by
  induction k with
  | zero =>
    intro P
    have h0 : sqGo 0 P = Cert.magOf (P % 65536) * Cert.magOf (P % 65536) := by
      rw [sqGo]
      show magR (P % 65536) * magR (P % 65536) = _
      rw [magR_eq]
    rw [h0, pow_zero, Finset.sum_range_one]; simp only [Cert.fld, mul_zero, pow_zero, Nat.div_one]
  | succ k ih =>
    intro P
    have hs : sqGo (k + 1) P = sqGo k (P % 2 ^ (16 * 2 ^ k)) + sqGo k (P / 2 ^ (16 * 2 ^ k)) := by
      rw [sqGo]; rfl
    rw [hs, ih, ih, pow_succ, mul_two, Finset.sum_range_add]
    have h1 : ∑ c ∈ Finset.range (2 ^ k), Cert.magOf (Cert.fld (P % 2 ^ (16 * 2 ^ k)) c) * Cert.magOf (Cert.fld (P % 2 ^ (16 * 2 ^ k)) c) =
        ∑ c ∈ Finset.range (2 ^ k), Cert.magOf (Cert.fld P c) * Cert.magOf (Cert.fld P c) :=
      Finset.sum_congr rfl fun c hc => by rw [Finset.mem_range] at hc; rw [Cert.fld_mod hc]
    have h2 : ∑ c ∈ Finset.range (2 ^ k), Cert.magOf (Cert.fld (P / 2 ^ (16 * 2 ^ k)) c) * Cert.magOf (Cert.fld (P / 2 ^ (16 * 2 ^ k)) c) =
        ∑ c ∈ Finset.range (2 ^ k), Cert.magOf (Cert.fld P (2 ^ k + c)) * Cert.magOf (Cert.fld P (2 ^ k + c)) :=
      Finset.sum_congr rfl fun c _ => by rw [Cert.fld_div, add_comm c]
    rw [h1, h2]

theorem sqRow_eq (n : Nat) : ∀ P, sqRow n P = ∑ c ∈ Finset.range (256 * n), Cert.magOf (Cert.fld P c) * Cert.magOf (Cert.fld P c) := by
  induction n with
  | zero => intro P; rw [sqRow, mul_zero, Finset.sum_range_zero]
  | succ n ih =>
    intro P
    have e4096 : (2:ℕ) ^ 4096 = 2 ^ (16 * 256) := rfl
    have hs : sqRow (n + 1) P = sqGo 8 (P % 2 ^ 4096) + sqRow n (P / 2 ^ 4096) := by
      rw [sqRow]; rfl
    rw [hs, sqGo_eq, ih, show 256 * (n + 1) = 256 + 256 * n by ring, Finset.sum_range_add, show (2:ℕ) ^ 8 = 256 from rfl,
      e4096]
    have h1 : ∑ c ∈ Finset.range 256, Cert.magOf (Cert.fld (P % 2 ^ (16 * 256)) c) * Cert.magOf (Cert.fld (P % 2 ^ (16 * 256)) c) =
        ∑ c ∈ Finset.range 256, Cert.magOf (Cert.fld P c) * Cert.magOf (Cert.fld P c) :=
      Finset.sum_congr rfl fun c hc => by rw [Finset.mem_range] at hc; rw [Cert.fld_mod hc]
    have h2 : ∑ c ∈ Finset.range (256 * n), Cert.magOf (Cert.fld (P / 2 ^ (16 * 256)) c) *
          Cert.magOf (Cert.fld (P / 2 ^ (16 * 256)) c) =
        ∑ c ∈ Finset.range (256 * n), Cert.magOf (Cert.fld P (256 + c)) * Cert.magOf (Cert.fld P (256 + c)) :=
      Finset.sum_congr rfl fun c _ => by rw [Cert.fld_div, add_comm c]
    rw [h1, h2]

/-! ## Decoding a row -/

/-- the value of a stored field, in units of 2^-133 -/
def fval (b : Nat) : ℤ := if b / 32768 = 1 then -(Cert.magOf b : ℤ) else (Cert.magOf b : ℤ)

/-- the value of the stored field c of the packed row P -/
noncomputable def colv (P c : Nat) : ℝ := (fval (Cert.fld P c) : ℝ) * (2:ℝ) ^ (-133:ℤ)

theorem val_rowE (P d : Nat) (c : Fin d) : (Cert.rowE P d c).val = colv P c.val := by
  unfold B16.val B16.ival colv fval
  rw [Cert.neg_rowE, Cert.mag_rowE]
  by_cases h : Cert.fld P c.val / 32768 = 1
  · simp [h]
  · simp [h]

theorem rho_sq (P n : Nat) (hn : 256 ∣ n) (eps : ℝ) (he : 0 ≤ eps) :
    rho eps (Cert.rowE P n) ^ 2 = (sqRow (n / 256) P : ℝ) * (2:ℝ) ^ (-266:ℤ) / n + eps := by
  have e2 : ((2:ℝ) ^ (-133:ℤ)) ^ 2 = (2:ℝ) ^ (-266:ℤ) := by
    rw [← zpow_natCast, ← zpow_mul]; norm_num
  have h : ∀ c : Fin n, (Cert.rowE P n c).val ^ 2 =
      ((Cert.magOf (Cert.fld P c) * Cert.magOf (Cert.fld P c) : ℕ) : ℝ) * (2:ℝ) ^ (-266:ℤ) := by
    intro c
    rw [← sq_abs, Cert.abs_val_rowE, mul_pow, e2]
    push_cast
    ring
  have hs : ∑ c : Fin n, (Cert.rowE P n c).val ^ 2 =
      ((∑ c ∈ Finset.range n, Cert.magOf (Cert.fld P c) * Cert.magOf (Cert.fld P c) : ℕ) : ℝ) * (2:ℝ) ^ (-266:ℤ) := by
    rw [Finset.sum_congr rfl (fun c _ => h c), ← Finset.sum_mul]
    congr 1
    rw [Nat.cast_sum]
    exact Fin.sum_univ_eq_sum_range (fun c => ((Cert.magOf (Cert.fld P c) * Cert.magOf (Cert.fld P c) : ℕ) : ℝ)) n
  unfold rho
  rw [Real.sq_sqrt (add_nonneg (div_nonneg (Finset.sum_nonneg fun c _ => sq_nonneg _) (Nat.cast_nonneg _)) he),
    Fintype.card_fin, sqRow_eq, Nat.mul_div_cancel' hn, hs]

theorem fld_packCols (P : Nat) : ∀ (cols : List Nat) (i : Nat), i < cols.length →
    Cert.fld (packCols P cols) i = Cert.fld P (cols.getD i 0)
  | [], i, h => absurd h (by simp)
  | c :: cs, 0, _ => by
    have h0 : ∀ X, Cert.fld X 0 = X % 65536 := fun X => by simp [Cert.fld]
    have hpc : packCols P (c :: cs) = Cert.fld P c + 2 ^ 16 * packCols P cs := by rw [packCols]; rfl
    rw [h0, hpc, List.getD_cons_zero, show (2:ℕ) ^ 16 = 65536 from rfl, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (Cert.fld_lt P c)]
  | c :: cs, i + 1, h => by
    have hlt : i < cs.length := by simp at h; omega
    have hpc : packCols P (c :: cs) = Cert.fld P c + 2 ^ 16 * packCols P cs := by rw [packCols]; rfl
    have e := @Cert.fld_div (packCols P (c :: cs)) i 1
    rw [← e, hpc, List.getD_cons_succ, show 16 * 1 = 16 from rfl,
      Nat.add_mul_div_left _ _ (by norm_num : 0 < 2 ^ 16),
      Nat.div_eq_of_lt (show Cert.fld P c < 2 ^ 16 from Cert.fld_lt P c), Nat.zero_add]
    exact fld_packCols P cs i hlt

/-! ## Soundness of the check of one class gate -/

/-- the effective weight of a term, a whole number -/
def tw (t : GTerm) : ℤ := (if t.jneg then -(t.jabs : ℤ) else (t.jabs : ℤ)) * 2 ^ t.sh

/-- `accTerms` in notation -/
def accTermsS (Pc : Nat) : List GTerm → Nat × Nat
  | [] => (0, 0)
  | t :: ts =>
    let r := accTermsS Pc ts
    let b := Cert.fld Pc t.idx
    let x := t.jabs * Cert.magOf b * 2 ^ t.sh
    if (b / 32768 == 1) != t.jneg then (r.1, r.2 + x) else (r.1 + x, r.2)

theorem accTerms_eq (Pc : Nat) : ∀ ts, accTerms Pc ts = accTermsS Pc ts
  | [] => rfl
  | t :: ts => by
    have ih := accTerms_eq Pc ts
    have hb : Nat.mod (Nat.div Pc (Nat.pow 2 (Nat.mul 16 t.idx))) 65536 = Cert.fld Pc t.idx := rfl
    have hx : Nat.mul (Nat.mul t.jabs (magR (Cert.fld Pc t.idx))) (Nat.pow 2 t.sh) =
        t.jabs * Cert.magOf (Cert.fld Pc t.idx) * 2 ^ t.sh := by
      rw [magR_eq]; rfl
    have hlt := Cert.fld_lt Pc t.idx
    have hc : Nat.beq (Nat.div (Cert.fld Pc t.idx) 32768) (cond t.jneg 0 1) = ((Cert.fld Pc t.idx / 32768 == 1) != t.jneg) := by
      have h2 : Cert.fld Pc t.idx / 32768 = 0 ∨ Cert.fld Pc t.idx / 32768 = 1 := by omega
      show Nat.beq (Cert.fld Pc t.idx / 32768) (cond t.jneg 0 1) = _
      rcases h2 with h2 | h2
      · rw [h2]; cases t.jneg <;> rfl
      · rw [h2]; cases t.jneg <;> rfl
    simp only [accTerms, accTermsS]
    rw [hb, hx, hc, ih]
    cases ((Cert.fld Pc t.idx / 32768 == 1) != t.jneg) <;> rfl

/-- `gateChk` in notation -/
def gateChkS (n Q Pc : Nat) (g : GSpec) : Bool :=
  let a := accTermsS Pc g.terms
  let xp := 33153 * a.1
  let xn := 32383 * a.2
  Nat.ble xp xn || Nat.ble ((xp - xn) * (xp - xn) * 2 ^ 50 * n * 1000000) (g.bs * g.bs * (Q * 1000000 + n * 2 ^ 266))

theorem gateChk_eq (n Q Pc : Nat) (g : GSpec) : gateChk n Q Pc g = gateChkS n Q Pc g := by
  simp only [gateChk, gateChkS, accTerms_eq]
  try rfl

theorem accTerms_spec (Pc : Nat) : ∀ ts : List GTerm,
    ((accTermsS Pc ts).1 : ℤ) - (accTermsS Pc ts).2 = (ts.map fun t => tw t * fval (Cert.fld Pc t.idx)).sum ∧
    ((accTermsS Pc ts).1 : ℤ) + (accTermsS Pc ts).2 = (ts.map fun t => |tw t * fval (Cert.fld Pc t.idx)|).sum
  | [] => by simp [accTermsS]
  | t :: ts => by
    obtain ⟨ih1, ih2⟩ := accTerms_spec Pc ts
    simp only [accTermsS, List.map_cons, List.sum_cons]
    set b := Cert.fld Pc t.idx with hb
    have hx : |tw t * fval b| = ((t.jabs * Cert.magOf b * 2 ^ t.sh : ℕ) : ℤ) := by
      unfold tw fval
      push_cast
      split_ifs <;> simp [abs_mul, abs_neg] <;> ring
    by_cases hs : ((b / 32768 == 1) != t.jneg) = true
    · rw [if_pos hs]
      have hneg : tw t * fval b = -((t.jabs * Cert.magOf b * 2 ^ t.sh : ℕ) : ℤ) := by
        unfold tw fval
        push_cast
        by_cases hb1 : b / 32768 = 1 <;> cases h2 : t.jneg <;> simp_all <;> ring
      constructor
      · push_cast; rw [← ih1, hneg]; push_cast; ring
      · push_cast; rw [← ih2, hx]; push_cast; ring
    · rw [if_neg hs]
      have hpos : tw t * fval b = ((t.jabs * Cert.magOf b * 2 ^ t.sh : ℕ) : ℤ) := by
        unfold tw fval
        push_cast
        by_cases hb1 : b / 32768 = 1 <;> cases h2 : t.jneg <;> simp_all <;> ring
      constructor
      · push_cast; rw [← ih1, hpos]; push_cast; ring
      · push_cast; rw [← ih2, hx]; push_cast; ring

/-- **the check of one class gate, in real numbers**: with the exact sums X0 = Σ tw fval (N, units of 2^-133) and X1 = Σ |tw fval|
(P), (X0 + κ X1) 2^-133 / ρ <= Bs / 2^40 for every ρ > 0 with ρ^2 >= Q 2^-266 / n + 10^-6 -/
theorem gateChk_sound (n Q Pc : Nat) (hn : 0 < n) (g : GSpec) (h : gateChk n Q Pc g = true)
    (ρ : ℝ) (hρ : 0 < ρ) (hρ2 : (Q : ℝ) * (2:ℝ) ^ (-266:ℤ) / n + 1 / 1000000 ≤ ρ ^ 2) :
    ((((g.terms.map fun t => tw t * fval (Cert.fld Pc t.idx)).sum : ℤ) : ℝ) +
        385 / 32768 * (((g.terms.map fun t => |tw t * fval (Cert.fld Pc t.idx)|).sum : ℤ) : ℝ)) * (2:ℝ) ^ (-133:ℤ) / ρ ≤
      (g.bs : ℝ) / 2 ^ 40 := by
  rw [gateChk_eq] at h
  obtain ⟨h1, h2⟩ := accTerms_spec Pc g.terms
  set a := accTermsS Pc g.terms with ha
  -- the left side is (xp - xn) 2^-148 / ρ
  have hL : ((((g.terms.map fun t => tw t * fval (Cert.fld Pc t.idx)).sum : ℤ) : ℝ) +
        385 / 32768 * (((g.terms.map fun t => |tw t * fval (Cert.fld Pc t.idx)|).sum : ℤ) : ℝ)) * (2:ℝ) ^ (-133:ℤ) =
      ((33153 * a.1 : ℕ) - (32383 * a.2 : ℕ) : ℝ) * (2:ℝ) ^ (-148:ℤ) := by
    rw [← h1, ← h2]
    push_cast
    have e1 : (2:ℝ) ^ (-133:ℤ) = 32768 * (2:ℝ) ^ (-148:ℤ) := by
      rw [show (-133:ℤ) = 15 + (-148) by norm_num, zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
      norm_num
    rw [e1]
    ring
  rw [hL]
  have hp148 : (0:ℝ) < (2:ℝ) ^ (-148:ℤ) := by positivity
  have hbs : (0:ℝ) ≤ (g.bs : ℝ) / 2 ^ 40 := by positivity
  unfold gateChkS at h
  simp only [Bool.or_eq_true, Nat.ble_eq] at h
  rw [← ha] at h
  by_cases hle : 33153 * a.1 ≤ 32383 * a.2
  · have hX : ((33153 * a.1 : ℕ) - (32383 * a.2 : ℕ) : ℝ) ≤ 0 := by
      have : ((33153 * a.1 : ℕ) : ℝ) ≤ ((32383 * a.2 : ℕ) : ℝ) := by exact_mod_cast hle
      linarith
    have : ((33153 * a.1 : ℕ) - (32383 * a.2 : ℕ) : ℝ) * (2:ℝ) ^ (-148:ℤ) / ρ ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg _ hρ.le
      exact mul_nonpos_of_nonpos_of_nonneg hX hp148.le
    linarith
  have hsq : (33153 * a.1 - 32383 * a.2) * (33153 * a.1 - 32383 * a.2) * 2 ^ 50 * n * 1000000 ≤
      g.bs * g.bs * (Q * 1000000 + n * 2 ^ 266) := by
    rcases h with h | h
    · exact absurd h hle
    · exact h
  push_neg at hle
  set D : ℕ := 33153 * a.1 - 32383 * a.2 with hD
  have hDr : ((33153 * a.1 : ℕ) - (32383 * a.2 : ℕ) : ℝ) = (D : ℝ) := by
    rw [hD, Nat.cast_sub hle.le]
  rw [hDr]
  have hsqR : ((D : ℝ) * D * 2 ^ 50 * n * 1000000) ≤ (g.bs : ℝ) * g.bs * ((Q : ℝ) * 1000000 + n * 2 ^ 266) := by
    exact_mod_cast hsq
  -- D 2^-148 <= Bs 2^-40 ρ, through the squares
  have hD0 : (0:ℝ) ≤ (D : ℝ) * (2:ℝ) ^ (-148:ℤ) := by positivity
  have hn0 : (0:ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hc : (2:ℝ) ^ (-148:ℤ) = 1 / 2 ^ 148 := by
    rw [show (-148:ℤ) = -((148:ℕ):ℤ) by norm_num, zpow_neg, zpow_natCast, one_div]
  have h266 : (2:ℝ) ^ (-266:ℤ) = 1 / 2 ^ 266 := by
    rw [show (-266:ℤ) = -((266:ℕ):ℤ) by norm_num, zpow_neg, zpow_natCast, one_div]
  have hden : (2:ℝ) ^ 296 * 2 ^ 50 = 2 ^ 80 * 2 ^ 266 := by rw [← pow_add, ← pow_add]
  have hL2 : ((D : ℝ) * (2:ℝ) ^ (-148:ℤ)) ^ 2 =
      ((D : ℝ) * D * 2 ^ 50 * n * 1000000) / ((2:ℝ) ^ 296 * 2 ^ 50 * n * 1000000) := by
    rw [hc]
    first
      | (field_simp; done)
      | (field_simp; ring)
  have hR2 : ((g.bs : ℝ) * g.bs * ((Q : ℝ) * 1000000 + n * 2 ^ 266)) / ((2:ℝ) ^ 80 * 2 ^ 266 * n * 1000000) =
      ((g.bs : ℝ) / 2 ^ 40) ^ 2 * ((Q : ℝ) * (2:ℝ) ^ (-266:ℤ) / n + 1 / 1000000) := by
    rw [h266, div_pow]
    first
      | (field_simp; done)
      | (field_simp; ring)
  have hsq' : ((D : ℝ) * (2:ℝ) ^ (-148:ℤ)) ^ 2 ≤ ((g.bs : ℝ) / 2 ^ 40 * ρ) ^ 2 := by
    calc ((D : ℝ) * (2:ℝ) ^ (-148:ℤ)) ^ 2
        = ((D : ℝ) * D * 2 ^ 50 * n * 1000000) / ((2:ℝ) ^ 80 * 2 ^ 266 * n * 1000000) := by rw [hL2, hden]
      _ ≤ ((g.bs : ℝ) * g.bs * ((Q : ℝ) * 1000000 + n * 2 ^ 266)) / ((2:ℝ) ^ 80 * 2 ^ 266 * n * 1000000) :=
          div_le_div_of_nonneg_right hsqR (by positivity)
      _ = ((g.bs : ℝ) / 2 ^ 40) ^ 2 * ((Q : ℝ) * (2:ℝ) ^ (-266:ℤ) / n + 1 / 1000000) := hR2
      _ ≤ ((g.bs : ℝ) / 2 ^ 40 * ρ) ^ 2 := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hρ2 (by positivity)
  have hgoal : (D : ℝ) * (2:ℝ) ^ (-148:ℤ) ≤ (g.bs : ℝ) / 2 ^ 40 * ρ := by
    have := Real.sqrt_le_sqrt hsq'
    rwa [Real.sqrt_sq hD0, Real.sqrt_sq (by positivity)] at this
  rw [div_le_iff₀ hρ]
  exact hgoal

/-! ## Soundness of the check of a row -/

theorem sum_cast_mul (f : GTerm → ℤ) (c : ℝ) : ∀ L : List GTerm,
    (((L.map f).sum : ℤ) : ℝ) * c = (L.map fun x => (f x : ℝ) * c).sum
  | [] => by simp
  | x :: L => by simp only [List.map_cons, List.sum_cons, Int.cast_add, add_mul, sum_cast_mul f c L]

/-- the gate sum of a class over the column set `cols` of the packed row P: N + κ P -/
noncomputable def gsum (P : Nat) (cols : List Nat) (g : GSpec) : ℝ :=
  (g.terms.map fun x => (tw x : ℝ) * colv P (cols.getD x.idx 0)).sum +
    385 / 32768 * (g.terms.map fun x => |(tw x : ℝ) * colv P (cols.getD x.idx 0)|).sum

/-- **the check of a row is sound**: every gate of every column set whose token is not t meets its bound -/
theorem gateRowChk_sound {n : Nat} {sets : List (List Nat × List GSpec)} {t P : Nat} (hn : 0 < n) (h256 : 256 ∣ n)
    (h : gateRowChk n sets t P = true) {eps : ℝ} (heps : 1 / 1000000 ≤ eps)
    (s : List Nat × List GSpec) (hs : s ∈ sets) (g : GSpec) (hg : g ∈ s.2) (ht : g.tok ≠ t)
    (hidx : ∀ x ∈ g.terms, x.idx < s.1.length) :
    gsum P s.1 g / rho eps (Cert.rowE P n) ≤ (g.bs : ℝ) / 2 ^ 40 := by
  unfold gateRowChk at h
  simp only [List.all_eq_true] at h
  have hg2 := h s hs g hg
  simp only [Bool.or_eq_true, Nat.beq_eq] at hg2
  have hc : gateChk n (sqRow (n / 256) P) (packCols P s.1) g = true := by
    rcases hg2 with h1 | h1
    · exact absurd h1 ht
    · exact h1
  have he0 : 0 ≤ eps := le_trans (by norm_num) heps
  have hρ2 := rho_sq P n h256 eps he0
  have hρ : 0 < rho eps (Cert.rowE P n) := by
    unfold rho
    apply Real.sqrt_pos.mpr
    have : 0 < eps := lt_of_lt_of_le (by norm_num) heps
    have : 0 ≤ (∑ c : Fin n, (Cert.rowE P n c).val ^ 2) / (Fintype.card (Fin n) : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun c _ => sq_nonneg _) (Nat.cast_nonneg _)
    linarith
  have key := gateChk_sound n (sqRow (n / 256) P) (packCols P s.1) hn g hc (rho eps (Cert.rowE P n)) hρ
    (by rw [hρ2]; linarith)
  have e1 : (g.terms.map fun x => (tw x : ℝ) * colv P (s.1.getD x.idx 0)).sum =
      (((g.terms.map fun x => tw x * fval (Cert.fld (packCols P s.1) x.idx)).sum : ℤ) : ℝ) * (2:ℝ) ^ (-133:ℤ) := by
    rw [sum_cast_mul]
    apply congrArg
    apply List.map_congr_left
    intro x hx
    rw [colv, fld_packCols P s.1 x.idx (hidx x hx)]
    push_cast
    ring
  have e2 : (g.terms.map fun x => |(tw x : ℝ) * colv P (s.1.getD x.idx 0)|).sum =
      (((g.terms.map fun x => |tw x * fval (Cert.fld (packCols P s.1) x.idx)|).sum : ℤ) : ℝ) * (2:ℝ) ^ (-133:ℤ) := by
    rw [sum_cast_mul]
    apply congrArg
    apply List.map_congr_left
    intro x hx
    rw [colv, fld_packCols P s.1 x.idx (hidx x hx), ← mul_assoc, abs_mul _ ((2:ℝ) ^ (-133:ℤ)),
      abs_of_pos (by positivity : (0:ℝ) < (2:ℝ) ^ (-133:ℤ))]
    push_cast
    ring
  refine Eq.trans_le ?_ key
  unfold gsum
  rw [e1, e2]
  ring

/-! ## Every row of a table stored in chunks -/

/-- the rows that `gateAllFrom` checked pass `gateRowChk` -/
theorem gateAllFrom_spec {n : Nat} {sets : List (List Nat × List GSpec)} {skip : List Nat} :
    ∀ (L : List Nat) (b : Nat), gateAllFrom n sets skip b L = true →
      ∀ i < L.length, b + i ∉ skip → gateRowChk n sets (b + i) (L.getD i 0) = true
  | [], _, _, i, hi, _ => absurd hi (by simp)
  | P :: Ps, b, h, i, hi, hs => by
    simp only [gateAllFrom, Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    cases i with
    | zero =>
      rcases h1 with h1 | h1
      · exfalso; apply hs; simpa using h1
      · simpa using h1
    | succ i =>
      have hi' : i < Ps.length := by simp at hi; omega
      have hs' : b + 1 + i ∉ skip := by rwa [show b + 1 + i = b + (i + 1) by omega]
      have := gateAllFrom_spec Ps (b + 1) h2 i hi' hs'
      rw [show b + 1 + i = b + (i + 1) by omega] at this
      simpa using this

/-- a property of every chunk, with its number (as Cert.AllIdx) -/
def GAllIdx (P : Nat → List Nat → Prop) : Nat → List (List Nat) → Prop
  | _, [] => True
  | s, L :: Ls => P s L ∧ GAllIdx P (s + 1) Ls

theorem GAllIdx.get {P : Nat → List Nat → Prop} :
    ∀ (Ls : List (List Nat)) (s : Nat), GAllIdx P s Ls → ∀ k < Ls.length, P (s + k) (Ls.getD k [])
  | [], _, _, k, hk => absurd hk (by simp)
  | L :: Ls, s, h, k, hk => by
    obtain ⟨h1, h2⟩ := h
    cases k with
    | zero => simpa using h1
    | succ k =>
      have hk' : k < Ls.length := by simp at hk; omega
      have := GAllIdx.get Ls (s + 1) h2 k hk'
      simpa [show s + 1 + k = s + (k + 1) by omega] using this

/-- the row of number t in a table stored as chunks of R rows (as Cert.tblRow) -/
def gTblRow (chunks : List (List Nat)) (R t : Nat) : Nat := (chunks.getD (t / R) []).getD (t % R) 0

/-- every row of the table that is not skipped passes, if every chunk passed -/
theorem gate_tbl_ok {n R V : Nat} {sets : List (List Nat × List GSpec)} {skip : List Nat} {chunks : List (List Nat)}
    (hR : 0 < R) (hlen : V ≤ R * chunks.length)
    (h : GAllIdx (fun k L => gateAllFrom n sets skip (R * k) L = true ∧ min R (V - R * k) ≤ L.length) 0 chunks)
    (t : Nat) (ht : t < V) (hs : t ∉ skip) : gateRowChk n sets t (gTblRow chunks R t) = true := by
  have hk : t / R < chunks.length := by
    rw [Nat.div_lt_iff_lt_mul hR]; rw [Nat.mul_comm] at hlen; omega
  obtain ⟨h1, h2⟩ := GAllIdx.get chunks 0 h (t / R) hk
  rw [zero_add] at h1 h2
  have hmod : t % R < R := Nat.mod_lt _ hR
  have hdm : R * (t / R) + t % R = t := Nat.div_add_mod t R
  have hi : t % R < (chunks.getD (t / R) []).length := by
    refine lt_of_lt_of_le ?_ h2
    rw [lt_min_iff]; exact ⟨hmod, by omega⟩
  have := gateAllFrom_spec _ _ h1 (t % R) hi (by rw [hdm]; exact hs)
  rw [hdm] at this
  exact this

/-- **every ordinary row of the table meets the bound of every class gate whose token is not its own** -/
theorem gate_rows_ok {n R V : Nat} {sets : List (List Nat × List GSpec)} {skip : List Nat} {chunks : List (List Nat)}
    (hn : 0 < n) (h256 : 256 ∣ n) (hR : 0 < R) (hlen : V ≤ R * chunks.length)
    (h : GAllIdx (fun k L => gateAllFrom n sets skip (R * k) L = true ∧ min R (V - R * k) ≤ L.length) 0 chunks)
    {eps : ℝ} (heps : 1 / 1000000 ≤ eps) (t : Nat) (ht : t < V) (hs : t ∉ skip)
    (s : List Nat × List GSpec) (hss : s ∈ sets) (g : GSpec) (hg : g ∈ s.2) (htok : g.tok ≠ t)
    (hidx : ∀ x ∈ g.terms, x.idx < s.1.length) :
    gsum (gTblRow chunks R t) s.1 g / rho eps (Cert.rowE (gTblRow chunks R t) n) ≤ (g.bs : ℝ) / 2 ^ 40 :=
  gateRowChk_sound hn h256 (gate_tbl_ok hR hlen h t ht hs) heps s hss g hg htok hidx

end VC.TB
