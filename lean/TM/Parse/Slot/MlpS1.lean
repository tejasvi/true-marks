/-
TM.Parse.Slot.MlpS1: the gates and the up values of a layer with heads at a MARK, from the normalised row (TM.Parse.MarkUnit's
gate_int and TM.Parse.MarkStep's up_single, restated for a row that is in integer form except at the head columns hc).
* `NRowS`: the normalised row b at p: finite; off hc 16 at the anchors and z 2^-10 elsewhere; on hc 16 times the copy y1, the copy
  0 or between 2^-100 and 2^-30 in size; z at most 256 and 0 on hc;
* `gate_intT`: a gate row that passes gateRowOK and has no entry on hc gives the rounding of the whole number gateZ;
* `up_singleT`: an up row with the single entry 2^-11 at a column c0 off hc gives 2^-11 times the normalised entry.
-/
import TM.Parse.MarkHid
import TM.Parse.Slot.Keys

set_option maxRecDepth 100000

open scoped BigOperators
open B16 NetSem NetSem2

namespace TM.Parse.Slot

open Cert TM.Parse

variable {K : Kernel} {eps base : ℝ} {m0 Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}

/-- **the normalised row at a MARK after the attention of a layer with heads** (head columns hc, copies y1) -/
structure NRowS {T : ℕ} (hc : List ℕ) (b y1 : Fin T → Fin 2560 → B16) (p : Fin T) (z : Fin 2560 → ℤ) : Prop where
  fin : ∀ c, (b p c).fin
  off : ∀ c : Fin 2560, c.val ∉ hc → (b p c).val = if c.val ∈ anc then 16 else (z c : ℝ) * (2:ℝ) ^ (-10:ℤ)
  on : ∀ c : Fin 2560, c.val ∈ hc → (b p c).val = 16 * (y1 p c).val
  small : ∀ c, |z c| ≤ 256
  zhc : ∀ c : Fin 2560, c.val ∈ hc → z c = 0
  cpy : ∀ c : Fin 2560, c.val ∈ hc → (y1 p c).fin ∧
    ((y1 p c).val = 0 ∨ ((2:ℝ) ^ (-100:ℤ) ≤ |(y1 p c).val| ∧ |(y1 p c).val| ≤ (2:ℝ) ^ (-30:ℤ)))

/-- **the gate of a unit whose gate row avoids the head columns**: the rounding of the whole number gateZ -/
theorem gate_intT (hK : K.Ok3 eps base m0 Tmax Pmax Ws Ns) (hsg : Sh2 Ws (Fin 9728) (Fin 2560)) {B : BlockData} {vq : Nat}
    (hgf : ∀ (j : Fin 9728) (c : Fin 2560), ((layerOf B vq 2560 32 8 64 9728).g j c).fin)
    (hvanc : ∀ a ∈ anc, fld vq a % 32768 = 0) {hc : List ℕ} (hcv : ∀ c ∈ hc, fld vq c % 32768 = 0)
    {T : ℕ} (b y1 : Fin T → Fin 2560 → B16) (p : Fin T) {z : Fin 2560 → ℤ} (hN : NRowS hc b y1 p z)
    (hzv : ∀ c : Fin 2560, fld vq c.val % 32768 ≠ 0 → z c = 0)
    (j : Fin 9728) {r : RowSpec} (hfind : B.g.find? (fun r => r.i == j.val) = some r) (hok : gateRowOK vq r.rest = true)
    (havoid : ∀ e ∈ r.rest, e.1 ∉ hc) :
    IsRound ((gateZ r.rest (zN z) : ℤ) : ℝ) (K.lin (layerOf B vq 2560 32 8 64 9728).g b p j) := by
  set A := layerOf B vq 2560 32 8 64 9728 with hA
  let F : ℕ → ℕ → ℤ := fun c b => coefAt c b * (if c ∈ anc then 1 else zN z c)
  have hF : ∀ c, F c 0 = 0 := fun c => by simp only [F, coefAt_zero, zero_mul]
  set zg : Fin 2560 → ℤ := fun c => F c.val (restAt r.rest c.val) with hzg
  have hr0 : ∀ c : Fin 2560, c.val ∈ hc → restAt r.rest c.val = 0 :=
    fun c hch => restAt_eq_zero (fun e he hec => havoid e he (by rw [hec]; exact hch))
  have hprod : ∀ c, (A.g j c).val * (b p c).val = zg c := by
    intro c
    by_cases hch : c.val ∈ hc
    · have hv := hcv c.val hch
      have he : A.g j c = bv (restAt r.rest c.val) := by
        show bentry B.g vq j.val c.val = _
        unfold bentry
        rw [entry_rest hfind hv]
      rw [he, hr0 c hch, bv_zero, val_zero16, zero_mul]
      simp only [zg, hr0 c hch, hF, Int.cast_zero]
    · rw [hN.off c hch]
      by_cases hv : fld vq c.val % 32768 = 0
      · have he : A.g j c = bv (restAt r.rest c.val) := by
          show bentry B.g vq j.val c.val = _
          unfold bentry
          rw [entry_rest hfind hv]
        rw [he]
        have := prod_coef (coefOK_restAt hok c.val) (z c)
        rw [this]
        simp only [zg, F, zN_fin]
      · have hz0 := hzv c hv
        have hca : c.val ∉ anc := fun h => hv (hvanc c.val h)
        simp only [zg, F, hca, ite_false, zN_fin, hz0, Int.cast_zero, zero_mul, mul_zero]
  have hsum : ∑ c, zg c = gateZ r.rest (zN z) :=
    sum_restAt_gen (d := 2560) F hF r.rest (gateRowOK_nodup hok) (fun e he => (gateRowOK_ent hok he).1)
  have hnrm : ∀ c, zg c = 0 ∨ (Nrm (A.g j c) ∧ Nrm (b p c)) := by
    intro c
    by_cases hzc : zg c = 0
    · exact Or.inl hzc
    · right
      have hch : c.val ∉ hc := by
        intro hch; apply hzc; simp only [zg, hr0 c hch, hF]
      have hv : fld vq c.val % 32768 = 0 := by
        by_contra hv
        apply hzc
        have hz0 := hzv c hv
        have hca : c.val ∉ anc := fun h => hv (hvanc c.val h)
        simp only [zg, F, hca, ite_false, zN_fin, hz0, mul_zero]
      have hco : coefAt c.val (restAt r.rest c.val) ≠ 0 := by
        intro h0; apply hzc; simp only [zg, F, h0, zero_mul]
      refine ⟨?_, ?_⟩
      · have he : A.g j c = bv (restAt r.rest c.val) := by
          show bentry B.g vq j.val c.val = _
          unfold bentry
          rw [entry_rest hfind hv]
        rw [he]
        exact nrm_of_coef (coefOK_restAt hok c.val) hco
      · right
        rw [hN.off c hch]
        by_cases hca : c.val ∈ anc
        · rw [if_pos hca]; norm_num
        · rw [if_neg hca]
          have hz : z c ≠ 0 := by
            intro h0; apply hzc; simp only [zg, F, hca, ite_false, zN_fin, h0, mul_zero]
          have hz1 : (1:ℝ) ≤ |(z c : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hz
          rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < (2:ℝ) ^ (-10:ℤ))]
          calc (2:ℝ) ^ (-126:ℤ) ≤ (2:ℝ) ^ (-10:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
            _ = 1 * (2:ℝ) ^ (-10:ℤ) := (one_mul _).symm
            _ ≤ |(z c : ℝ)| * (2:ℝ) ^ (-10:ℤ) := mul_le_mul_of_nonneg_right hz1 (by positivity)
  have hsz : ∑ c, |zg c| ≤ 2 ^ 24 := by
    let G : ℕ → ℕ → ℤ := fun c b => |F c b|
    have hG : ∀ c, G c 0 = 0 := fun c => by simp only [G, hF, abs_zero]
    have h1 := sum_restAt_gen (d := 2560) G hG r.rest (gateRowOK_nodup hok) (fun e he => (gateRowOK_ent hok he).1)
    have h2 : ∑ c, |zg c| = (r.rest.map fun e => G e.1 e.2).sum := by rw [← h1]
    rw [h2]
    have h3 : (r.rest.map fun e => G e.1 e.2).sum ≤ gateSize r.rest := by
      unfold gateSize
      apply List.sum_le_sum
      intro e he
      simp only [G, F, abs_mul]
      have hlt := (gateRowOK_ent hok he).1
      have hzb : |(if e.1 ∈ anc then (1:ℤ) else zN z e.1)| ≤ 256 := by
        split_ifs
        · norm_num
        · unfold zN; rw [dif_pos hlt]; exact hN.small _
      exact mul_le_mul_of_nonneg_left hzb (abs_nonneg _)
    exact h3.trans (gateRowOK_size hok)
  have := M3.gate_exact hK A.g b p j hsg (hgf j) hN.fin zg hprod hnrm hsz
  rwa [hsum] at this

/-- **the up value of a unit** whose up row is the single entry 2^-11 at a column c0 off the head columns -/
theorem up_singleT (hK : K.Ok3 eps base m0 Tmax Pmax Ws Ns) (hsg : Sh2 Ws (Fin 9728) (Fin 2560)) {B : BlockData} {vq : Nat}
    (hun : B.u.all noVeto = true) {hc : List ℕ} {T : ℕ} (b y1 : Fin T → Fin 2560 → B16) (p : Fin T) (z : Fin 2560 → ℤ)
    (hN : NRowS hc b y1 p z) (j : Fin 9728) {r : RowSpec} (hfind : B.u.find? (fun r => r.i == j.val) = some r)
    (c0 : Fin 2560) (hc0 : c0.val ∉ hc) (hrest : r.rest = [(c0.val, 14848)]) :
    (K.lin (layerOf B vq 2560 32 8 64 9728).u b p j).fin ∧
      (K.lin (layerOf B vq 2560 32 8 64 9728).u b p j).val = (2:ℝ) ^ (-11:ℤ) * (b p c0).val := by
  set A := layerOf B vq 2560 32 8 64 9728 with hA
  have hent : ∀ c : Fin 2560, A.u j c = bv (if c.val = c0.val then 14848 else 0) := by
    intro c
    show bentry B.u vq j.val c.val = _
    rw [bentry_found hun hfind, hrest]
    by_cases hc : c.val = c0.val
    · rw [if_pos hc]; simp [restAt, hc]
    · rw [if_neg hc]; simp [restAt, Ne.symm hc]
  have hfin : ∀ c, (A.u j c).fin := by
    intro c; rw [hent c]; split_ifs
    · decide
    · decide
  have hz : ∀ c, c ≠ c0 → (A.u j c).val * (b p c).val = 0 := by
    intro c hc
    rw [hent c, if_neg (fun h => hc (Fin.ext h)), bv_zero, val_zero16, zero_mul]
  have hprod : (A.u j c0).val * (b p c0).val = (2:ℝ) ^ (-11:ℤ) * (b p c0).val := by
    rw [hent c0, if_pos rfl, val_14848]
  have hnu : Nrm (A.u j c0) := by
    right; rw [hent c0, if_pos rfl, val_14848, abs_of_pos (by positivity)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hb0 := hN.off c0 hc0
  by_cases hca : c0.val ∈ anc
  · have hbc : (b p c0).val = 16 := by rw [hb0, if_pos hca]
    let zu : Fin 2560 → ℤ := fun c => if c = c0 then 1 else 0
    have hzu : ∀ c, (A.u j c).val * (b p c).val = (zu c : ℝ) * (2:ℝ) ^ (-7:ℤ) := by
      intro c
      by_cases hc : c = c0
      · simp only [zu, hc, ite_true, Int.cast_one, one_mul]
        rw [hprod, hbc, show (16:ℝ) = (2:ℝ) ^ (4:ℤ) by norm_num, ← zpow_add₀ two_ne_zero]; norm_num
      · simp only [zu, hc, ite_false, Int.cast_zero, zero_mul]; exact hz c hc
    have hnrm : ∀ c, zu c = 0 ∨ (Nrm (A.u j c) ∧ Nrm (b p c)) := by
      intro c
      by_cases hc : c = c0
      · right; rw [hc]; refine ⟨hnu, ?_⟩
        right; rw [hbc]; norm_num
      · left; simp only [zu, hc, ite_false]
    have hs1 : ∑ c, zu c = 1 := by simp [zu]
    have hs2 : ∑ c, |zu c| ≤ 2 ^ 24 := by
      have : ∑ c, |zu c| = 1 := by simp [zu, apply_ite]
      rw [this]; norm_num
    have h := M3.lin_exact_val hK A.u b p j hsg hfin hN.fin (-7) (by norm_num) (by norm_num) zu hzu hnrm hs2
      (by rw [hs1]; norm_num)
    refine ⟨h.1, ?_⟩
    rw [h.2, hs1, hbc, show (16:ℝ) = (2:ℝ) ^ (4:ℤ) by norm_num, ← zpow_add₀ two_ne_zero]
    norm_num
  · have hbc : (b p c0).val = (z c0 : ℝ) * (2:ℝ) ^ (-10:ℤ) := by rw [hb0, if_neg hca]
    let zu : Fin 2560 → ℤ := fun c => if c = c0 then z c0 else 0
    have hzu : ∀ c, (A.u j c).val * (b p c).val = (zu c : ℝ) * (2:ℝ) ^ (-21:ℤ) := by
      intro c
      by_cases hc : c = c0
      · simp only [zu, hc, ite_true]
        rw [hprod, hbc, mul_comm ((2:ℝ) ^ (-11:ℤ)), mul_assoc, ← zpow_add₀ two_ne_zero]; norm_num
      · simp only [zu, hc, ite_false, Int.cast_zero, zero_mul]; exact hz c hc
    have hnrm : ∀ c, zu c = 0 ∨ (Nrm (A.u j c) ∧ Nrm (b p c)) := by
      intro c
      by_cases hc : c = c0
      · by_cases hz0 : z c0 = 0
        · left; simp only [zu, hc, ite_true, hz0]
        · right; rw [hc]; refine ⟨hnu, ?_⟩
          right; rw [hbc, abs_mul, abs_of_pos (by positivity : (0:ℝ) < (2:ℝ) ^ (-10:ℤ))]
          have hz1 : (1:ℝ) ≤ |(z c0 : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hz0
          calc (2:ℝ) ^ (-126:ℤ) ≤ (2:ℝ) ^ (-10:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
            _ = 1 * (2:ℝ) ^ (-10:ℤ) := (one_mul _).symm
            _ ≤ |(z c0 : ℝ)| * (2:ℝ) ^ (-10:ℤ) := mul_le_mul_of_nonneg_right hz1 (by positivity)
      · left; simp only [zu, hc, ite_false]
    have hs1 : ∑ c, zu c = z c0 := by simp [zu]
    have hs2 : ∑ c, |zu c| ≤ 2 ^ 24 := by
      have : ∑ c, |zu c| = |z c0| := by simp [zu, apply_ite]
      rw [this]; exact (hN.small c0).trans (by norm_num)
    have h := M3.lin_exact_val hK A.u b p j hsg hfin hN.fin (-21) (by norm_num) (by norm_num) zu hzu hnrm hs2
      (by rw [hs1]; exact hN.small c0)
    refine ⟨h.1, ?_⟩
    rw [h.2, hs1, hbc, mul_comm ((2:ℝ) ^ (-11:ℤ)), mul_assoc, ← zpow_add₀ two_ne_zero]
    norm_num

end TM.Parse.Slot

#print axioms TM.Parse.Slot.gate_intT
#print axioms TM.Parse.Slot.up_singleT
