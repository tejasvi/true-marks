/-
TM.Parse.Slot.MlpS3: **the output of a slot layer's MLP at a MARK** (`mlp_modelT`): at a column off the head columns the integer
model's outI (TM.Parse.MarkOut.mlp_model's argument: 24-bit exact sums of whole multiples of 2^-15; the down rows there use no
feature erasure), and at a head column minus the copy (its down row is the single entry -1 of the column's feature erasure).
-/
import TM.Parse.Slot.MlpS2

set_option maxRecDepth 100000

open scoped BigOperators
open B16 NetSem NetSem2

namespace TM.Parse.Slot

open Cert TM.Parse

variable {K : Kernel} {eps base : ℝ} {m0 Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}

/-- **the data checks of a slot layer's down rows** -/
structure DnData (B : BlockData) (vq : Nat) : Prop where
  dnv : B.dn.all noVeto = true
  off : B.dn.all (fun r => (hcols B).contains r.i || (dnRowOK B vq r && r.rest.all (fun e => !(upHc B e.1)))) = true
  on : B.dn.all (fun r => !((hcols B).contains r.i) ||
    (match r.rest with
     | [(j, 49024)] => decide (j < 9728) && upCol B j == some r.i
     | _ => false)) = true
  all : (hcols B).all (fun c => (B.dn.find? (fun r => r.i == c)).isSome) = true

/-- the model's hidden values: whole numbers at most 256 (up row at an anchor), whole multiples of 2^-14 at most 2^-6 (up row
elsewhere) -/
theorem hidI_formT {B : BlockData} {vq : Nat} (hM : MlpData B vq) {z : Fin 2560 → ℤ} (hsmall : ∀ c, |z c| ≤ 256)
    {fired : ℕ → Bool} {z' : ℕ → ℤ} (hreg : Regime B vq (zN z) fired z') (j : Nat) (hj : j < 9728) :
    (upNonAnc B j = false → ∃ n : ℤ, hidI B (zN z) fired j = n ∧ |n| ≤ 256) ∧
    (upNonAnc B j = true → ∃ w : ℤ, hidI B (zN z) fired j = w / 2 ^ 14 ∧ |w| ≤ 256) := by
  have hzN : ∀ c, |zN z c| ≤ 256 := by
    intro c; unfold zN; split_ifs
    · exact hsmall _
    · norm_num
  by_cases hrh : readsHead B j = true
  · -- a name unit: its up row is 2^-11 at anchor 1, its model value 0 or 1
    obtain ⟨rg, hfg⟩ := restOf_isSome (by
      unfold readsHead at hrh
      cases h : restOf B.g j with
      | none => rw [h] at hrh; simp at hrh
      | some _ => rfl)
    have hnu := List.all_eq_true.mp hM.nameUp rg (find_mem hfg)
    rw [← readsHead_of hfg, find_i hfg, hrh] at hnu
    simp only [Bool.not_true, Bool.false_or, beq_iff_eq] at hnu
    have hna : upNonAnc B j = false := by
      unfold upNonAnc upCol; rw [hnu]; decide
    have hh : hidI B (zN z) fired j = if fired j then 1 else 0 := by
      unfold hidI; rw [hnu]; simp only [hrh, ite_true]
    refine ⟨fun _ => ⟨if fired j then 1 else 0, by rw [hh]; split_ifs <;> simp, by split_ifs <;> norm_num⟩,
      fun h => by rw [hna] at h; exact absurd h (by decide)⟩
  · have hrh' : readsHead B j = false := by simpa using hrh
    unfold hidI upNonAnc upCol
    cases hu : restOf B.u j with
    | none => exact ⟨fun _ => ⟨0, by simp, by norm_num⟩, fun h => by simp at h⟩
    | some rest =>
      have hmem : ∃ ru ∈ B.u, ru.rest = rest := by
        unfold restOf at hu
        cases hf : B.u.find? (fun r => r.i == j) with
        | none => rw [hf] at hu; simp at hu
        | some ru =>
          rw [hf] at hu
          simp only [Option.map_some, Option.some.injEq] at hu
          exact ⟨ru, find_mem hf, hu⟩
      obtain ⟨ru, hru, hre⟩ := hmem
      have hok := List.all_eq_true.mp hM.up ru hru
      unfold upOK at hok
      simp only [Bool.and_eq_true] at hok
      rw [hre] at hok
      match rest, hok with
      | [(c0, bu)], hok =>
        simp only [hrh', Bool.false_eq_true, ite_false]
        by_cases hb : bu = 14848
        · subst hb
          by_cases hch : (hcols B).contains c0 = true
          · simp only [hch, ite_true]
            exact ⟨fun _ => ⟨0, by simp, by norm_num⟩, fun _ => ⟨0, by simp, by norm_num⟩⟩
          · have hch' : (hcols B).contains c0 = false := by simpa using hch
            simp only [hch', Bool.false_eq_true, ite_false, valQ_14848]
            have hgr := hreg.gate j hj hrh'
            refine ⟨fun hna => ?_, fun hna => ?_⟩
            · have hca : c0 ∈ anc := by simpa using hna
              unfold xhatQ
              rw [if_pos hca]
              rcases hgr with h0 | hneg | ⟨n, hn1, hn2, hGn⟩
              · exact ⟨0, by rw [if_neg (by omega)]; simp, by norm_num⟩
              · exact ⟨0, by rw [if_neg (by omega)]; simp, by norm_num⟩
              · refine ⟨n, ?_, by rw [abs_le]; constructor <;> omega⟩
                rw [if_pos (by omega), hGn]; push_cast; ring
            · have hca : c0 ∉ anc := by simpa using hna
              unfold xhatQ
              rw [if_neg hca]
              have hcopy := hreg.copy j hj hrh' (by
                intro c0' hc0'
                unfold upCol at hc0'
                rw [hu] at hc0'
                cases hc0'
                exact hca)
              rcases hcopy with h0 | hneg | h128
              · exact ⟨0, by rw [if_neg (by omega)]; simp, by norm_num⟩
              · exact ⟨0, by rw [if_neg (by omega)]; simp, by norm_num⟩
              · refine ⟨zN z c0, ?_, hzN c0⟩
                rw [if_pos (by omega), h128]; push_cast; ring
        · exfalso
          simp only [Bool.and_eq_true, beq_iff_eq] at hok
          exact hb hok.2.1.1
      | [], hok => simp at hok
      | _ :: _ :: _, hok => simp at hok

/-- the product of a down entry with a hidden value of the model: a whole multiple of 2^-15 within the entry's share -/
theorem prod_dnT {B : BlockData} {vq : Nat} (hM : MlpData B vq) {z : Fin 2560 → ℤ} (hsmall : ∀ c, |z c| ≤ 256)
    {fired : ℕ → Bool} {z' : ℕ → ℤ} (hreg : Regime B vq (zN z) fired z')
    {e : Nat × Nat} (he : dnEntOK B e = true) :
    ∃ q : ℤ, (valQ e.2 * hidI B (zN z) fired e.1 : ℚ) = q / 2 ^ 15 ∧
      (|q| : ℚ) ≤ |valQ e.2| * 2 ^ 15 * (if upNonAnc B e.1 then 1 / 64 else 256) := by
  unfold dnEntOK at he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at he
  obtain ⟨hj, hdiv⟩ := he
  have hf := hidI_formT hM hsmall hreg e.1 hj
  by_cases hna : upNonAnc B e.1 = true
  · rw [if_pos hna] at hdiv
    rw [if_pos hna]
    simp only [beq_iff_eq] at hdiv
    obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hdiv
    obtain ⟨w, hw, hwb⟩ := hf.2 hna
    have hv : valQ e.2 = (q : ℚ) / 2 := by unfold valQ; rw [hq]; push_cast; ring
    refine ⟨q * w, ?_, ?_⟩
    · rw [hw, hv]; push_cast; ring
    · rw [hv]
      have hw' : (|(w : ℚ)|) ≤ 256 := by exact_mod_cast hwb
      push_cast
      rw [abs_mul, abs_div, abs_two]
      have hq0 : (0:ℚ) ≤ |(q : ℚ)| := abs_nonneg _
      nlinarith
  · have hna' : upNonAnc B e.1 = false := by simpa using hna
    rw [if_neg hna] at hdiv
    rw [if_neg hna]
    simp only [beq_iff_eq] at hdiv
    obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hdiv
    obtain ⟨n, hn, hnb⟩ := hf.1 hna'
    have hv : valQ e.2 = (q : ℚ) / 2 ^ 15 := by unfold valQ; rw [hq]; push_cast; ring
    refine ⟨q * n, ?_, ?_⟩
    · rw [hn, hv]; push_cast; ring
    · rw [hv]
      have hn' : (|(n : ℚ)|) ≤ 256 := by exact_mod_cast hnb
      push_cast
      rw [abs_mul, abs_div, abs_of_pos (by positivity : (0:ℚ) < 2 ^ 15)]
      have hq0 : (0:ℚ) ≤ |(q : ℚ)| := abs_nonneg _
      field_simp
      nlinarith


/-- the down row of a head column: the single entry -1 of the column's feature erasure -/
theorem dnOn_shape {B : BlockData} {vq : Nat} (hDn : DnData B vq) {r : RowSpec} (hr : r ∈ B.dn)
    (hc : (hcols B).contains r.i = true) : ∃ jc, r.rest = [(jc, 49024)] ∧ jc < 9728 ∧ upCol B jc = some r.i := by
  have h := List.all_eq_true.mp hDn.on r hr
  rw [hc, Bool.not_true, Bool.false_or] at h
  obtain ⟨i, ve, rest⟩ := r
  simp only at h ⊢
  match rest, h with
  | [], h => simp at h
  | [(jc, bw)], h =>
    by_cases hb : bw = 49024
    · subst hb
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      exact ⟨jc, rfl, h.1, h.2⟩
    · split at h
      · rename_i heq; simp only [List.cons.injEq, Prod.mk.injEq, and_true] at heq; exact absurd heq.2 hb
      · exact absurd h (by decide)
  | _ :: _ :: _, h => simp at h

end TM.Parse.Slot

#print axioms TM.Parse.Slot.hidI_formT
#print axioms TM.Parse.Slot.prod_dnT
