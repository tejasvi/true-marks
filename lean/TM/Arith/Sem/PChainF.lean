/-
TM.Arith.Sem.PChainF: for each form of a held line, the conditions of its unit in layer 15 (TM.Arith.Spec) are verdict1's
(part of lemma G's semantic chain): `verdict_given` .. `verdict_equal`:
verdict1 (some L) lk = if condP (z2 z) (lineForm L) then (the unit's verdict) else NO.
-/
import TM.Arith.Sem.PChainA

open TM.System1

namespace TM.Arith.Sem

open TM TM.Arith TM.Arith.Data

theorem verdict_of_key {c : Prop} [Decidable c] {b : Bool} (key : c ↔ b = true) (v : Verdict) :
    (if b then v else Verdict.no) = if c then v else Verdict.no := by
  by_cases hc : c
  · rw [ite_eq_left hc, ite_eq_left (key.mp hc)]
  · rw [ite_eq_right hc, ite_eq_right (fun h => hc (key.mpr h))]

/-! ### The signed sum of a sum line -/

/-- the slots 1 to 13 -/
def slotsP1 : Finset (Fin 14) := Finset.univ.filter fun s => 1 ≤ s.val

theorem slotsP1_eq : slotsP1 = insert 1 (Finset.univ.filter fun s : Fin 14 => 2 ≤ s.val) := by decide

theorem one_not_slotsP2 : (1 : Fin 14) ∉ Finset.univ.filter fun s : Fin 14 => 2 ≤ s.val := by decide

theorem slotsP1_card : slotsP1.card = 13 := by decide

theorem foldl_pm' {α : Type*} (P : α → Bool) (f : α → ℤ) : ∀ (l : List α) (a : ℤ),
    l.foldl (fun z s => if P s then z - f s else z + f s) a = a + (l.map fun s => if P s then -f s else f s).sum
  | [], a => by simp
  | s :: l, a => by
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [foldl_pm' P f l]
    split_ifs <;> ring

theorem list_filter_sum' {α : Type*} (q : α → Bool) (g : α → ℤ) : ∀ (l : List α),
    ((l.filter q).map g).sum = (l.map fun a => if q a then g a else 0).sum
  | [] => by simp
  | a :: l => by
    by_cases h : q a = true
    · simp [List.filter_cons, h, list_filter_sum' q g l]
    · simp [List.filter_cons, h, list_filter_sum' q g l]

/-- the signed value of slot s -/
def stermP (L : Line Nm) (lk : Fin 14 → Option ℕ) (s : Fin 14) : ℤ :=
  if lineMinus L s then -(slotVal L lk s : ℤ) else (slotVal L lk s : ℤ)

theorem sumZL_eqP (L : Line Nm) (lk : Fin 14 → Option ℕ) : sumZL L lk = ∑ s ∈ slotsP1, stermP L lk s := by
  have h1 := foldl_pm' (fun s : Fin 14 => lineMinus L s) (fun s => (slotVal L lk s : ℤ))
    ((List.finRange 14).filter fun s => decide (1 ≤ s.val)) 0
  have h2 := list_filter_sum' (fun s : Fin 14 => decide (1 ≤ s.val)) (stermP L lk) (List.finRange 14)
  have h3 : ∑ s ∈ slotsP1, stermP L lk s =
      ((List.finRange 14).map fun s => if decide (1 ≤ s.val) then stermP L lk s else 0).sum := by
    unfold slotsP1
    rw [Finset.sum_filter, Fin.sum_univ_def]
    simp
  unfold sumZL
  rw [h1, zero_add, h3, ← h2]
  rfl

theorem coef_mulP (L : Line Nm) (lk : Fin 14 → Option ℕ) (s : Fin 14) :
    (zb (isName L s) + zb (isNum L s) - 2 * zb (lineMinus L s)) * (slotVal L lk s : ℤ) = stermP L lk s := by
  unfold stermP slotVal isName isNum
  rcases lineSlot L s with _ | ⟨n | k⟩ <;> cases lineMinus L s <;> simp

theorem lineMinus_oneP (L : Line Nm) : lineMinus L 1 = false := by
  unfold lineMinus
  split <;> simp

theorem sum_balZ_modEqP (m : ℕ) (S : Finset (Fin 14)) (c x : Fin 14 → ℤ) :
    ∑ i ∈ S, c i * balZ m (x i) ≡ ∑ i ∈ S, c i * x i [ZMOD (m : ℤ)] := by
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; rfl
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact Int.ModEq.add (Int.ModEq.mul_left _ (balZ_modEq m _)) ih

theorem sumZL_boundP {L : Line Nm} {lk : Fin 14 → Option ℕ} (hok : lineOk L = true)
    (hsm : ∀ s w, lk s = some w → w < 10 ^ 9) : |sumZL L lk| ≤ 13 * (10 ^ 9 - 1) := by
  rw [sumZL_eqP]
  have h1 := Finset.abs_sum_le_sum_abs (stermP L lk) slotsP1
  have h2 : ∀ s ∈ slotsP1, |stermP L lk s| ≤ 10 ^ 9 - 1 := by
    intro s _
    have hv := slotVal_lt hok hsm s
    have hv' : (slotVal L lk s : ℤ) ≤ 10 ^ 9 - 1 := by
      have : (slotVal L lk s : ℤ) < 10 ^ 9 := by exact_mod_cast hv
      omega
    have h0 : (0 : ℤ) ≤ (slotVal L lk s : ℤ) := by positivity
    unfold stermP
    split_ifs
    · rw [abs_neg, abs_of_nonneg h0]; exact hv'
    · rw [abs_of_nonneg h0]; exact hv'
  have h3 := Finset.sum_le_sum h2
  rw [Finset.sum_const, slotsP1_card] at h3
  simp only [nsmul_eq_mul] at h3
  push_cast at h3
  linarith

section
variable {lk : Fin 14 → Option ℕ} {z : ℕ → ℤ}

theorem zs_modEqP {L : Line Nm} (hz : ZHeld L lk z) (har : ∀ c ∈ Q4.colArith, z c = 0) (hok : lineOk L = true)
    (hsm : ∀ s w, lk s = some w → w < 10 ^ 9) {i : ℕ} (hi : i < 8) :
    z1 z (colZS.getD i 0) ≡ sumZL L lk - (lineV1 L : ℤ) [ZMOD (mods.getD i 0 : ℤ)] := by
  rw [p1_zs hz har hok hsm hi, sumZL_eqP]
  have e1 : (zb (isName L 1) + zb (isNum L 1)) * balZ (mods.getD i 0) (slotVal L lk 1 : ℤ) +
      ∑ s ∈ Finset.univ.filter (fun s : Fin 14 => 2 ≤ s.val),
        (zb (isName L s) + zb (isNum L s) - 2 * zb (lineMinus L s)) * balZ (mods.getD i 0) (slotVal L lk s : ℤ) =
      ∑ s ∈ slotsP1, (zb (isName L s) + zb (isNum L s) - 2 * zb (lineMinus L s)) *
        balZ (mods.getD i 0) (slotVal L lk s : ℤ) := by
    rw [slotsP1_eq, Finset.sum_insert one_not_slotsP2, lineMinus_oneP]
    simp
  rw [e1]
  have e2 : ∑ s ∈ slotsP1, stermP L lk s =
      ∑ s ∈ slotsP1, (zb (isName L s) + zb (isNum L s) - 2 * zb (lineMinus L s)) * (slotVal L lk s : ℤ) :=
    Finset.sum_congr rfl (fun s _ => (coef_mulP L lk s).symm)
  rw [e2]
  exact Int.ModEq.sub (sum_balZ_modEqP _ slotsP1 _ _) (balZ_modEq _ _)

/-! ### Form by form -/

theorem verdict_given {x : Nm} {v : ℕ} (hz : IfaceZ (.given x v) lk z) :
    verdict1 (some (.given x v)) lk = if condP (z2 z) .given then Verdict.given else Verdict.no := by
  rw [verdict1_given]
  apply verdict_of_key
  exact fd0_zero (zHeld_of_ifaceZ hz)

theorem verdict_product {x : Nm} {a b : Operand Nm} {v : ℕ} (hz : IfaceZ (.product x a b v) lk z)
    (har : ∀ c ∈ Q4.colArith, z c = 0) (hok : lineOk (.product x a b v) = true)
    (hsm : ∀ s w, lk s = some w → w < 10 ^ 9) :
    verdict1 (some (.product x a b v)) lk = if condP (z2 z) .product then Verdict.yes else Verdict.no := by
  have hZ := zHeld_of_ifaceZ hz
  rw [verdict1_product]
  apply verdict_of_key
  have hA := slotVal_lt hok hsm 1
  have hB := slotVal_lt hok hsm 2
  have hV : v < 10 ^ 9 := lineV1_lt hok
  have hY : ∀ i < 8, balZ (mods.getD i 0) (slotVal (.product x a b v) lk 2 : ℤ) * z1 z (colXX.getD i 0) +
      z1 z (colXL.getD i 0) ≡ (slotVal (.product x a b v) lk 1 : ℤ) * (slotVal (.product x a b v) lk 2 : ℤ) - (v : ℤ)
        [ZMOD (mods.getD i 0 : ℤ)] := by
    intro i hi
    rw [p1_xX hZ har hok hsm hi, p1_xL hZ har hok hsm hi]
    have e : balZ (mods.getD i 0) (slotVal (.product x a b v) lk 2 : ℤ) *
        (zb (decide (lineForm (.product x a b v) = .product)) * balZ (mods.getD i 0) (slotVal (.product x a b v) lk 1 : ℤ) +
        (zb (decide (lineForm (.product x a b v) = .exact)) + zb (decide (lineForm (.product x a b v) = .quot))) *
          balZ (mods.getD i 0) (lineV1 (.product x a b v) : ℤ) +
        zb (decide (lineForm (.product x a b v) = .rem)) * balZ (mods.getD i 0) (lineV2 (.product x a b v) : ℤ)) +
        ((-zb (decide (lineForm (.product x a b v) = .exact)) - zb (decide (lineForm (.product x a b v) = .quot)) -
          zb (decide (lineForm (.product x a b v) = .rem))) * balZ (mods.getD i 0) (slotVal (.product x a b v) lk 1 : ℤ) +
        (zb (decide (lineForm (.product x a b v) = .rem)) - zb (decide (lineForm (.product x a b v) = .product))) *
          balZ (mods.getD i 0) (lineV1 (.product x a b v) : ℤ) +
        zb (decide (lineForm (.product x a b v) = .quot)) * balZ (mods.getD i 0) (lineV2 (.product x a b v) : ℤ)) =
        balZ (mods.getD i 0) (slotVal (.product x a b v) lk 2 : ℤ) *
          balZ (mods.getD i 0) (slotVal (.product x a b v) lk 1 : ℤ) + -balZ (mods.getD i 0) (v : ℤ) := by
      simp [zb, lineForm, lineV1, lineV2]
    rw [e]
    exact balZ_prod _ _ _ _
  have ht := prod_testsI hA hB hV _ hY
  simp only [condP, Bool.and_eq_true, decide_eq_true_eq]
  rw [fd0_zero hZ, (namesZ_props hZ).2, (tp8 hZ har hok hsm).2, z2_cutP hZ har hok hsm, ite01_zero]
  show _ ∧ _ ∧ _ ∧ ¬ 9 ≤ tl (slotVal (.product x a b v) lk 1) + tl (slotVal (.product x a b v) lk 2) ↔ _
  rw [← ht]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨h1, h2⟩, by omega, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨h1, h2, h4, by omega⟩

end

end TM.Arith.Sem
