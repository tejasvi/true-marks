/-
TM.Arith.Sem.PChainF2: the other forms of a held line: exact division, the two divisions with remainder, sum and the three
relations (part of lemma G's semantic chain, on TM.Arith.Spec).
-/
import TM.Arith.Sem.PChainF

open TM.System1

namespace TM.Arith.Sem

open TM TM.Arith TM.Arith.Data

section
variable {lk : Fin 14 → Option ℕ} {z : ℕ → ℤ}

theorem verdict_exactDiv {x : Nm} {a b : Operand Nm} {v : ℕ} (hz : IfaceZ (.exactDiv x a b v) lk z)
    (har : ∀ c ∈ Q4.colArith, z c = 0) (hok : lineOk (.exactDiv x a b v) = true)
    (hsm : ∀ s w, lk s = some w → w < 10 ^ 9) :
    verdict1 (some (.exactDiv x a b v)) lk = if condP (z2 z) .exact then Verdict.yes else Verdict.no := by
  have hZ := zHeld_of_ifaceZ hz
  rw [verdict1_exactDiv]
  apply verdict_of_key
  have hA := slotVal_lt hok hsm 1
  have hB := slotVal_lt hok hsm 2
  have hV : v < 10 ^ 9 := lineV1_lt hok
  have hY : ∀ i < 8, balZ (mods.getD i 0) (slotVal (.exactDiv x a b v) lk 2 : ℤ) * z1 z (colXX.getD i 0) +
      z1 z (colXL.getD i 0) ≡ (v : ℤ) * (slotVal (.exactDiv x a b v) lk 2 : ℤ) - (slotVal (.exactDiv x a b v) lk 1 : ℤ)
        [ZMOD (mods.getD i 0 : ℤ)] := by
    intro i hi
    have eX : z1 z (colXX.getD i 0) = balZ (mods.getD i 0) (v : ℤ) := by
      rw [p1_xX hZ har hok hsm hi]; simp [zb, lineForm, lineV1, lineV2]
    have eL : z1 z (colXL.getD i 0) = -balZ (mods.getD i 0) (slotVal (.exactDiv x a b v) lk 1 : ℤ) := by
      rw [p1_xL hZ har hok hsm hi]; simp [zb, lineForm, lineV1, lineV2]
    rw [eX, eL]
    exact balZ_exdiv _ _ _ _
  have ht := exdiv_testsI hA hB hV _ hY
  simp only [condP, Bool.and_eq_true, decide_eq_true_eq]
  rw [fd0_zero hZ, (namesZ_props hZ).2, (tp8 hZ har hok hsm).2, z2_cutE hZ har hok hsm, ite01_zero,
    p2_zB hZ har hok hsm, ite01_zero]
  show _ ∧ _ ∧ _ ∧ ¬ 9 ≤ tl v + tl (slotVal (.exactDiv x a b v) lk 2) ∧ _ ↔ _
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨⟨⟨h1, h2⟩, h5⟩, (ht.mp ⟨h5, by omega, h3⟩).2⟩
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    obtain ⟨_, hc, hd⟩ := ht.mpr ⟨h3, h4⟩
    exact ⟨h1, h2, hd, by omega, h3⟩

theorem verdict_divRem {x : Nm} {a b : Operand Nm} {q r : ℕ} (hz : IfaceZ (.divRem x a b q r) lk z)
    (har : ∀ c ∈ Q4.colArith, z c = 0) (hok : lineOk (.divRem x a b q r) = true)
    (hsm : ∀ s w, lk s = some w → w < 10 ^ 9) :
    verdict1 (some (.divRem x a b q r)) lk = if condP (z2 z) .quot then Verdict.yes else Verdict.no := by
  have hZ := zHeld_of_ifaceZ hz
  rw [verdict1_divRem]
  apply verdict_of_key
  have hA := slotVal_lt hok hsm 1
  have hB := slotVal_lt hok hsm 2
  have hQ : q < 10 ^ 9 := lineV1_lt hok
  have hR : r < 10 ^ 9 := lineV2_lt hok
  have hY : ∀ i < 8, balZ (mods.getD i 0) (slotVal (.divRem x a b q r) lk 2 : ℤ) * z1 z (colXX.getD i 0) +
      z1 z (colXL.getD i 0) ≡ (q : ℤ) * (slotVal (.divRem x a b q r) lk 2 : ℤ) + (r : ℤ) -
        (slotVal (.divRem x a b q r) lk 1 : ℤ) [ZMOD (mods.getD i 0 : ℤ)] := by
    intro i hi
    have eX : z1 z (colXX.getD i 0) = balZ (mods.getD i 0) (q : ℤ) := by
      rw [p1_xX hZ har hok hsm hi]; simp [zb, lineForm, lineV1, lineV2]
    have eL : z1 z (colXL.getD i 0) =
        balZ (mods.getD i 0) (r : ℤ) - balZ (mods.getD i 0) (slotVal (.divRem x a b q r) lk 1 : ℤ) := by
      rw [p1_xL hZ har hok hsm hi]; simp [zb, lineForm, lineV1, lineV2] <;> ring
    rw [eX, eL]
    exact balZ_divrem _ _ _ _ _
  have ht := divrem_testsI hA hB hQ hR _ hY
  simp only [condP, Bool.and_eq_true, decide_eq_true_eq]
  rw [fd0_zero hZ, (namesZ_props hZ).2, (tp8 hZ har hok hsm).2, z2_cutE hZ har hok hsm, ite01_zero,
    z2_LTV2 hZ har hok hsm, ite01_one]
  show _ ∧ _ ∧ _ ∧ ¬ 9 ≤ tl q + tl (slotVal (.divRem x a b q r) lk 2) ∧ r < slotVal (.divRem x a b q r) lk 2 ↔ _
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨⟨⟨h1, h2⟩, h5⟩, (ht.mp ⟨by omega, h5, h3⟩).1⟩
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    obtain ⟨hc, _, hd⟩ := ht.mpr ⟨h4, h3⟩
    exact ⟨h1, h2, hd, by omega, h3⟩

theorem verdict_remDiv {x : Nm} {a b : Operand Nm} {r q : ℕ} (hz : IfaceZ (.remDiv x a b r q) lk z)
    (har : ∀ c ∈ Q4.colArith, z c = 0) (hok : lineOk (.remDiv x a b r q) = true)
    (hsm : ∀ s w, lk s = some w → w < 10 ^ 9) :
    verdict1 (some (.remDiv x a b r q)) lk = if condP (z2 z) .rem then Verdict.yes else Verdict.no := by
  have hZ := zHeld_of_ifaceZ hz
  rw [verdict1_remDiv]
  apply verdict_of_key
  have hA := slotVal_lt hok hsm 1
  have hB := slotVal_lt hok hsm 2
  have hR : r < 10 ^ 9 := lineV1_lt hok
  have hQ : q < 10 ^ 9 := lineV2_lt hok
  have hY : ∀ i < 8, balZ (mods.getD i 0) (slotVal (.remDiv x a b r q) lk 2 : ℤ) * z1 z (colXX.getD i 0) +
      z1 z (colXL.getD i 0) ≡ (q : ℤ) * (slotVal (.remDiv x a b r q) lk 2 : ℤ) + (r : ℤ) -
        (slotVal (.remDiv x a b r q) lk 1 : ℤ) [ZMOD (mods.getD i 0 : ℤ)] := by
    intro i hi
    have eX : z1 z (colXX.getD i 0) = balZ (mods.getD i 0) (q : ℤ) := by
      rw [p1_xX hZ har hok hsm hi]; simp [zb, lineForm, lineV1, lineV2]
    have eL : z1 z (colXL.getD i 0) =
        balZ (mods.getD i 0) (r : ℤ) - balZ (mods.getD i 0) (slotVal (.remDiv x a b r q) lk 1 : ℤ) := by
      rw [p1_xL hZ har hok hsm hi]; simp [zb, lineForm, lineV1, lineV2] <;> ring
    rw [eX, eL]
    exact balZ_divrem _ _ _ _ _
  have ht := divrem_testsI hA hB hQ hR _ hY
  simp only [condP, Bool.and_eq_true, decide_eq_true_eq]
  rw [fd0_zero hZ, (namesZ_props hZ).2, (tp8 hZ har hok hsm).2, z2_cutR hZ har hok hsm, ite01_zero,
    z2_LTV1 hZ har hok hsm, ite01_one]
  show _ ∧ _ ∧ _ ∧ ¬ 9 ≤ tl q + tl (slotVal (.remDiv x a b r q) lk 2) ∧ r < slotVal (.remDiv x a b r q) lk 2 ↔ _
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨⟨⟨h1, h2⟩, h5⟩, (ht.mp ⟨by omega, h5, h3⟩).1⟩
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    obtain ⟨hc, _, hd⟩ := ht.mpr ⟨h4, h3⟩
    exact ⟨h1, h2, hd, by omega, h3⟩

theorem verdict_sum {x : Nm} {p : Operand Nm} {more : List (Sign × Operand Nm)} {v : ℕ}
    (hz : IfaceZ (.sum x p more v) lk z) (har : ∀ c ∈ Q4.colArith, z c = 0) (hok : lineOk (.sum x p more v) = true)
    (hsm : ∀ s w, lk s = some w → w < 10 ^ 9) :
    verdict1 (some (.sum x p more v)) lk = if condP (z2 z) .sum then Verdict.yes else Verdict.no := by
  have hZ := zHeld_of_ifaceZ hz
  rw [verdict1_sum]
  apply verdict_of_key
  have hV : v < 10 ^ 9 := lineV1_lt hok
  have hZb : |sumZL (.sum x p more v) lk - (v : ℤ)| < (bigM : ℤ) := sum_bound (sumZL_boundP hok hsm) hV
  have hY : ∀ i < 8, z1 z (colZS.getD i 0) ≡ sumZL (.sum x p more v) lk - (v : ℤ) [ZMOD (mods.getD i 0 : ℤ)] :=
    fun i hi => zs_modEqP hZ har hok hsm hi
  have ht := sum_testsI hZb _ hY
  simp only [condP, Bool.and_eq_true, decide_eq_true_eq]
  rw [fd0_zero hZ, (namesZ_props hZ).2, (ts8 har).2, ht, sub_eq_zero]
  tauto

theorem verdict_less {x : Nm} {a : Operand Nm} (hz : IfaceZ (.less x a) lk z)
    (har : ∀ c ∈ Q4.colArith, z c = 0) (hok : lineOk (.less x a) = true)
    (hsm : ∀ s w, lk s = some w → w < 10 ^ 9) :
    verdict1 (some (.less x a)) lk = if condP (z2 z) .lt then Verdict.yes else Verdict.no := by
  have hZ := zHeld_of_ifaceZ hz
  rw [verdict1_less]
  apply verdict_of_key
  simp only [condP, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  rw [fd0_one hZ, (namesZ_props hZ).2, z2_LTs0 hZ har hok hsm, ite01_one]
  simp only [fldVal]
  tauto

theorem verdict_greater {x : Nm} {a : Operand Nm} (hz : IfaceZ (.greater x a) lk z)
    (har : ∀ c ∈ Q4.colArith, z c = 0) (hok : lineOk (.greater x a) = true)
    (hsm : ∀ s w, lk s = some w → w < 10 ^ 9) :
    verdict1 (some (.greater x a)) lk = if condP (z2 z) .gt then Verdict.yes else Verdict.no := by
  have hZ := zHeld_of_ifaceZ hz
  rw [verdict1_greater]
  apply verdict_of_key
  simp only [condP, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  rw [fd0_one hZ, (namesZ_props hZ).2, z2_GT hZ har hok hsm, ite01_one]
  simp only [fldVal]
  tauto

theorem verdict_equal {x y : Nm} (hz : IfaceZ (.equal x y) lk z)
    (har : ∀ c ∈ Q4.colArith, z c = 0) (hok : lineOk (.equal x y) = true)
    (hsm : ∀ s w, lk s = some w → w < 10 ^ 9) :
    verdict1 (some (.equal x y)) lk = if condP (z2 z) .eq then Verdict.yes else Verdict.no := by
  have hZ := zHeld_of_ifaceZ hz
  rw [verdict1_equal]
  apply verdict_of_key
  simp only [condP, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  rw [fd0_one hZ, (namesZ_props hZ).2, z2_EQ hZ har hok hsm, ite01_one]
  simp only [fldVal]
  tauto

end

end TM.Arith.Sem
