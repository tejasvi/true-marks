/-
TM.Parse.Slot.SFast: fast forms of the data checks of a slot layer (bit masks in place of list searches, gateRowOKFast and
dnRowF of TM.Parse.IntFast), and their soundness: the fast checks give MlpData, DnData and TblData.
* `sortedI_nodup`: rows with strictly ascending indices have distinct indices;
* `upColRest`, `upHcRest`, `upHcMask`, `upHc_mask`: the units whose up row reads a head column, as one bit mask;
* `mlpData_of`, `dnData_of`, `tblData_of`.
-/
import TM.Parse.Slot.Step
import TM.Parse.IntFast

set_option maxRecDepth 100000

open scoped BigOperators
open B16 NetSem NetSem2

namespace TM.Parse.Slot

open Cert TM TM.Parse

theorem sortedI_nodup : ∀ {l : List RowSpec}, sortedI l = true → (l.map (·.i)).Nodup
  | [], _ => List.nodup_nil
  | [_], _ => List.nodup_singleton _
  | a :: b :: l, h => by
    have hlt := sortedI_lt h
    have ih := sortedI_nodup (sortedI_tail h)
    rw [List.map_cons]
    refine List.nodup_cons.mpr ⟨fun hm => ?_, ih⟩
    obtain ⟨r, hr, hri⟩ := List.mem_map.mp hm
    have := hlt r hr
    rw [hri] at this
    exact lt_irrefl _ this

theorem testBit_maskOf_eq {l : List ℕ} (c : ℕ) : (maskOf l).testBit c = l.contains c := by
  apply Bool.eq_iff_iff.mpr
  rw [testBit_maskOf, List.contains_iff_mem]

/-- the column an up row reads with the entry 2^-11 -/
def upColRest (o : Option (List (Nat × Nat))) : Option Nat :=
  match o with
  | some [(c, 14848)] => some c
  | _ => none

theorem upCol_eq (B : BlockData) (j : Nat) : upCol B j = upColRest (restOf B.u j) := rfl

/-- the up row reads a head column (mask HM of the head columns) -/
def upHcRest (HM : Nat) (o : Option (List (Nat × Nat))) : Bool :=
  match upColRest o with
  | some c0 => HM.testBit c0
  | none => false

theorem upHc_eq {B : BlockData} {HM : Nat} (hHM : HM = maskOf (hcols B)) (j : Nat) :
    upHc B j = upHcRest HM (restOf B.u j) := by
  show (match upColRest (restOf B.u j) with | some c0 => (hcols B).contains c0 | none => false) =
    (match upColRest (restOf B.u j) with | some c0 => HM.testBit c0 | none => false)
  cases upColRest (restOf B.u j) with
  | none => rfl
  | some c0 => show (hcols B).contains c0 = HM.testBit c0; rw [hHM, testBit_maskOf_eq]

/-- the bit mask of the units whose up row reads a head column -/
def upHcMask (HM : Nat) : List RowSpec → Nat
  | [] => 0
  | r :: l => if upHcRest HM (some r.rest) then upHcMask HM l ||| (1 <<< r.i) else upHcMask HM l

theorem testBit_upHcMask (HM : Nat) : ∀ (l : List RowSpec) (j : Nat),
    (upHcMask HM l).testBit j = true ↔ ∃ r ∈ l, r.i = j ∧ upHcRest HM (some r.rest) = true
  | [], j => by simp [upHcMask]
  | r :: l, j => by
    have ih := testBit_upHcMask HM l j
    unfold upHcMask
    by_cases hr : upHcRest HM (some r.rest) = true
    · rw [if_pos hr, Nat.testBit_or, Bool.or_eq_true, ih, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
      constructor
      · rintro (⟨r', hr', h1, h2⟩ | h)
        · exact ⟨r', List.mem_cons_of_mem _ hr', h1, h2⟩
        · exact ⟨r, List.mem_cons_self .., decide_eq_true_iff.mp h, hr⟩
      · rintro ⟨r', hr', h1, h2⟩
        rcases List.mem_cons.mp hr' with h3 | h3
        · subst h3; exact Or.inr (decide_eq_true_iff.mpr h1)
        · exact Or.inl ⟨r', h3, h1, h2⟩
    · rw [if_neg hr, ih]
      constructor
      · rintro ⟨r', hr', h1, h2⟩; exact ⟨r', List.mem_cons_of_mem _ hr', h1, h2⟩
      · rintro ⟨r', hr', h1, h2⟩
        rcases List.mem_cons.mp hr' with h3 | h3
        · subst h3; exact absurd h2 hr
        · exact ⟨r', h3, h1, h2⟩

theorem upHc_mask {B : BlockData} {HM : Nat} (hHM : HM = maskOf (hcols B)) (hs : sortedI B.u = true) (j : Nat) :
    upHc B j = (upHcMask HM B.u).testBit j := by
  rw [upHc_eq hHM]
  cases hf : B.u.find? (fun r => r.i == j) with
  | none =>
    rw [restOf_none hf]
    symm
    show (upHcMask HM B.u).testBit j = false
    rw [Bool.eq_false_iff]
    intro hb
    obtain ⟨r, hr, h1, -⟩ := (testBit_upHcMask HM B.u j).mp hb
    have := List.find?_eq_none.mp hf r hr
    exact this (by simp [h1])
  | some r =>
    rw [restOf_found hf]
    have hr := List.mem_of_find?_eq_some hf
    have hi : r.i = j := by simpa using List.find?_some hf
    apply Bool.eq_iff_iff.mpr
    rw [testBit_upHcMask]
    constructor
    · intro h; exact ⟨r, hr, hi, h⟩
    · rintro ⟨r', hr', h1, h2⟩
      have h3 := find_self hs r' hr'
      rw [h1, hf] at h3
      cases h3
      exact h2

/-- **the fast checks give MlpData** -/
theorem mlpData_of {B : BlockData} {vq HM : Nat} (hHM : HM = maskOf (hcols B))
    (hgok : B.g.all (fun r => r.rest.any (fun e => HM.testBit e.1) || gateRowOKFast vq r.rest) = true)
    (hun : B.u.all noVeto = true) (hup : B.u.all upOK = true)
    (hname : B.g.all (fun r => !(r.rest.any (fun e => HM.testBit e.1)) || restOf B.u r.i == some [(1, 14848)]) = true)
    (herase : B.u.all (fun r => match r.rest with
      | [(c0, _)] => !(HM.testBit c0) || restOf B.g r.i == some [(1, 16640)]
      | _ => true) = true)
    (hsg : sortedI B.g = true) (hcv : (hcols B).all (fun c => fld vq c % 32768 == 0) = true)
    (hca : (hcols B).all (fun c => !(anc.contains c)) = true) :
    MlpData B vq := by
  have hT : ∀ c, HM.testBit c = (hcols B).contains c := fun c => by rw [hHM, testBit_maskOf_eq]
  refine ⟨?_, hun, hup, ?_, ?_, sortedI_nodup hsg, ?_, ?_⟩
  · rw [List.all_eq_true] at hgok ⊢
    intro r hr
    have h := hgok r hr
    simp only [hT, Bool.or_eq_true] at h ⊢
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (gateRowOK_of_fast h)
  · rw [List.all_eq_true] at hname ⊢
    intro r hr
    have h := hname r hr
    simp only [hT] at h
    exact h
  · rw [List.all_eq_true] at herase ⊢
    intro r hr
    have h := herase r hr
    simp only [hT] at h
    exact h
  · intro c hc
    have := List.all_eq_true.mp hcv c hc
    simpa using this
  · intro c hc hca'
    have := List.all_eq_true.mp hca c hc
    have h2 : anc.contains c = true := List.contains_iff_mem.mpr hca'
    rw [h2] at this; exact absurd this (by decide)

/-- one down row: the fast check dnRowF with the mask of the units whose up row reads no anchor gives dnRowOK -/
theorem dnRowOK_of_fast {B : BlockData} {vq : Nat} (hsu : sortedI B.u = true) {r : RowSpec}
    (h : dnRowF vq (nonAncMask B.u) r = true) : dnRowOK B vq r = true := by
  unfold dnRowF at h
  unfold dnRowOK
  simp only [Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩ := h
  refine ⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, ?_⟩, ?_⟩, ?_⟩
  · exact decide_eq_true (sortedE_nodup a5)
  · rw [List.all_eq_true] at a6 ⊢
    intro e he
    rw [dnEntOK_mask hsu]
    exact a6 e he
  · rw [decide_eq_true_eq] at a7 ⊢
    rw [dnSize_mask hsu]
    have h1 : ((dnSizeZ (nonAncMask B.u) r.rest : ℤ) : ℚ) ≤ 2 ^ 148 := by exact_mod_cast a7
    rw [div_le_iff₀ (by positivity)]
    calc ((dnSizeZ (nonAncMask B.u) r.rest : ℤ) : ℚ) ≤ 2 ^ 148 := h1
      _ = 2 ^ 24 * 2 ^ 124 := by norm_num

/-- **the fast checks give DnData** -/
theorem dnData_of {B : BlockData} {vq HM UHM : Nat} (hHM : HM = maskOf (hcols B)) (hUHM : UHM = upHcMask HM B.u)
    (hsu : sortedI B.u = true) (hdnv : B.dn.all noVeto = true)
    (hoff : B.dn.all (fun r => HM.testBit r.i ||
      (dnRowF vq (nonAncMask B.u) r && r.rest.all (fun e => !(UHM.testBit e.1)))) = true)
    (hon : B.dn.all (fun r => !(HM.testBit r.i) ||
      (match r.rest with
       | [(j, 49024)] => decide (j < 9728) && upCol B j == some r.i
       | _ => false)) = true)
    (hall : (hcols B).all (fun c => (B.dn.find? (fun r => r.i == c)).isSome) = true) :
    DnData B vq := by
  have hT : ∀ c, HM.testBit c = (hcols B).contains c := fun c => by rw [hHM, testBit_maskOf_eq]
  have hU : ∀ j, UHM.testBit j = upHc B j := fun j => by rw [hUHM, upHc_mask hHM hsu]
  refine ⟨hdnv, ?_, ?_, hall⟩
  · rw [List.all_eq_true] at hoff ⊢
    intro r hr
    have h := hoff r hr
    simp only [hT, hU, Bool.or_eq_true, Bool.and_eq_true] at h ⊢
    rcases h with h | ⟨h1, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨dnRowOK_of_fast hsu h1, h2⟩
  · rw [List.all_eq_true] at hon ⊢
    intro r hr
    have h := hon r hr
    simp only [hT] at h
    exact h

/-- the first components of a list of triples ascend strictly -/
def sortedU : List (Nat × Nat × Nat) → Bool
  | [] => true
  | [_] => true
  | a :: b :: l => decide (a.1 < b.1) && sortedU (b :: l)

theorem sortedU_lt : ∀ {a : Nat × Nat × Nat} {l : List (Nat × Nat × Nat)}, sortedU (a :: l) = true →
    ∀ y ∈ l.map (·.1), a.1 < y
  | _, [], _, y, hy => by simp at hy
  | a, b :: l, h, y, hy => by
    simp only [sortedU, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hy with h1 | h1
    · rw [h1]; exact h.1
    · exact lt_trans h.1 (sortedU_lt h.2 y h1)

theorem sortedU_nodup : ∀ {l : List (Nat × Nat × Nat)}, sortedU l = true → (l.map (·.1)).Nodup
  | [], _ => List.nodup_nil
  | [_], _ => List.nodup_singleton _
  | a :: b :: l, h => by
    have hlt := sortedU_lt h
    simp only [sortedU, Bool.and_eq_true] at h
    have ih := sortedU_nodup h.2
    rw [List.map_cons]
    exact List.nodup_cons.mpr ⟨fun hm => lt_irrefl _ (hlt a.1 hm), ih⟩

/-- **the fast checks give TblData** -/
theorem tblData_of {B : BlockData} {tbl : List (Nat × Nat × Nat)} {HM TMk : Nat} (hHM : HM = maskOf (hcols B))
    (hTM : TMk = maskOf (tbl.map (·.1))) (hs : sortedU tbl = true) (hmark : tbl.all (fun e => e.2.2 != Q4.markId) = true)
    (hheads : B.g.all (fun r => !(r.rest.any (fun e => HM.testBit e.1)) || TMk.testBit r.i) = true) :
    TblData B tbl := by
  have hT : ∀ c, HM.testBit c = (hcols B).contains c := fun c => by rw [hHM, testBit_maskOf_eq]
  refine ⟨sortedU_nodup hs, hmark, ?_⟩
  rw [List.all_eq_true] at hheads ⊢
  intro r hr
  have h := hheads r hr
  simp only [hT, Bool.or_eq_true] at h ⊢
  rcases h with h | h
  · exact Or.inl h
  · right
    rw [hTM, testBit_maskOf_eq, List.contains_iff_mem, List.mem_map] at h
    obtain ⟨e, he, hei⟩ := h
    exact List.any_eq_true.mpr ⟨e, he, by simp [hei]⟩

end TM.Parse.Slot

#print axioms TM.Parse.Slot.mlpData_of
#print axioms TM.Parse.Slot.dnData_of
#print axioms TM.Parse.Slot.tblData_of
