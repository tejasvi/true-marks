/-
TM.Parse.Slot.Copy2: the value rows and the o rows of a slot layer, one product each (TM.Parse.Slot.Copy's checks).
* `vrow_val`: a value row with the one entry 1.0 at s returns the normalised entry at s exactly;
* `orow_val`: the o row of an output column, one entry 2^oe at the head dimension i0, returns 2^oe times the head entry at i0
  exactly; `orow_zero`: a column without an o row gets 0.
-/
import TM.Parse.Slot.Copy

set_option maxRecDepth 100000

open scoped BigOperators
open B16 NetSem

namespace TM.Parse.Slot

open NetSem NetSem2 NetSem2.M3 Cert M6att R1 Models.Qwen3_4B TM.Gen

variable {K : Kernel} {eps base : ℝ} {Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}

theorem restAt_single (s b c : ℕ) : restAt [(s, b)] c = if s = c then b else 0 := by
  simp only [restAt]

theorem iv_10112 : iv 10112 = 2 ^ 85 := by decide
theorem iv_10240 : iv 10240 = 2 ^ 86 := by decide

theorem val_10112 : (bv 10112).val = (2:ℝ) ^ (-48:ℤ) := by
  rw [val_iv, iv_10112]
  have h : ((2 ^ 85 : ℤ) : ℝ) = (2:ℝ) ^ (85:ℤ) := by norm_num
  rw [h, ← zpow_add₀ two_ne_zero]; norm_num

theorem val_10240 : (bv 10240).val = (2:ℝ) ^ (-47:ℤ) := by
  rw [val_iv, iv_10240]
  have h : ((2 ^ 86 : ℤ) : ℝ) = (2:ℝ) ^ (86:ℤ) := by norm_num
  rw [h, ← zpow_add₀ two_ne_zero]; norm_num

/-- flatQ is one to one on the heads' dimensions -/
theorem flatQ_inj {i i' : Fin 32 × HD 64} (h : flatQ i = flatQ i') : i = i' := by
  obtain ⟨h1, f1, f2⟩ := i
  obtain ⟨h1', f1', f2'⟩ := i'
  unfold flatQ at h
  simp only at h
  have := h1.isLt; have := h1'.isLt; have := f1.isLt; have := f1'.isLt; have := f2.isLt; have := f2'.isLt
  have e1 : h1.val = h1'.val := by omega
  have e2 : f1.val = f1'.val := by omega
  have e3 : f2.val = f2'.val := by omega
  rw [Fin.ext e1, Fin.ext e2, Fin.ext e3]

/-- **a value row with the one entry 1.0 at s** returns the normalised entry at s exactly -/
theorem vrow_val (hK : K.Ok3 eps base 64 Tmax Pmax Ws Ns) (hsk : Sh2 Ws (Fin 8 × HD 64) (Fin 2560))
    {B : BlockData} (hC : CopyData B) {T : ℕ} (a : Fin T → Fin 2560 → B16) (j : Fin T) (haf : ∀ c, (a j c).fin)
    (g : Fin 8) (f : HD 64) {r : RowSpec} (hr : B.v.find? (fun r => r.i == flatQ (g, f)) = some r)
    {s : ℕ} (hs : s < 2560) (hrest : r.rest = [(s, 16256)])
    (hval : (a j ⟨s, hs⟩).val = 0 ∨ ((2:ℝ) ^ (-58:ℤ) ≤ |(a j ⟨s, hs⟩).val| ∧ |(a j ⟨s, hs⟩).val| ≤ 2 ^ 20)) :
    (K.lin (AL B).v a j (g, f)).fin ∧ (K.lin (AL B).v a j (g, f)).val = (a j ⟨s, hs⟩).val := by
  have hmem := List.mem_of_find?_eq_some hr
  have hrv := List.all_eq_true.mp hC.vr r hmem
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hrv
  have hv : r.vexp = none := hrv.1.1
  have hent : ∀ c : Fin 2560, (AL B).v (g, f) c = bv (if s = c.val then 16256 else 0) := by
    intro c
    show bv (entryBits B.v vq (flatQ (g, f)) c.val) = _
    unfold entryBits
    rw [hr]
    simp only [hv, hrest, restAt_single]
  have hwf : ∀ c, ((AL B).v (g, f) c).fin := by
    intro c; rw [hent]; split_ifs <;> decide
  have hz : ∀ c : Fin 2560, c ≠ ⟨s, hs⟩ → ((AL B).v (g, f) c).val * (a j c).val = 0 := by
    intro c hc
    rw [hent, if_neg (fun e => hc (Fin.ext e.symm)), bv_zero, NetSem2.val_zero16, zero_mul]
  have h1 : ((AL B).v (g, f) ⟨s, hs⟩).val = 1 := by rw [hent, if_pos rfl]; exact bv_one.2
  rcases hval with h0 | ⟨hlo, hhi⟩
  · have hall : ∀ c, ((AL B).v (g, f) c).val * (a j c).val = 0 := by
      intro c
      by_cases hc : c = ⟨s, hs⟩
      · rw [hc, h0, mul_zero]
      · exact hz c hc
    obtain ⟨r1, r2⟩ := lin_zero2 hK.toOk2 (AL B).v a j (g, f) hsk hwf haf hall
    exact ⟨r1, by rw [r2, h0]⟩
  · have hex : 8 ≤ (a j ⟨s, hs⟩).ex := ex_ge_of (by norm_num) (le_trans (by norm_num [zpow_neg]) hlo)
    have hbig : ∑ c, |((AL B).v (g, f) c).val * (a j c).val| ≤ (2:ℝ) ^ (120:ℤ) := by
      rw [Finset.sum_eq_single ⟨s, hs⟩ (fun c _ hc => by rw [hz c hc, abs_zero])
        (fun h => absurd (Finset.mem_univ _) h), h1, one_mul]
      exact hhi.trans (by norm_num)
    refine lin_one hK.toOk2 (AL B).v a j (g, f) hsk hwf haf hbig ⟨s, hs⟩ hz (a j ⟨s, hs⟩) (haf _) hex
      (by rw [h1, one_mul]) ⟨?_, ?_⟩
    · unfold Nrm; right; rw [h1]; norm_num [zpow_neg]
    · unfold Nrm; right; exact le_trans (by norm_num [zpow_neg]) hlo

/-- **the o row of an output column**: one entry 2^oe at the head dimension i0 gives 2^oe times the head entry, exactly -/
theorem orow_val (hK : K.Ok3 eps base 64 Tmax Pmax Ws Ns) (hso : Sh2 Ws (Fin 2560) (Fin 32 × HD 64))
    {B : BlockData} (hC : CopyData B) {T : ℕ} (H : Fin T → Fin 32 × HD 64 → B16) (p : Fin T)
    (hHf : ∀ i, (H p i).fin) (c : Fin 2560) {r : RowSpec} (hr : B.o.find? (fun r => r.i == c.val) = some r)
    {ii b : ℕ} (hrest : r.rest = [(ii, b)]) (i0 : Fin 32 × HD 64) (hi0 : flatQ i0 = ii)
    (hval : (H p i0).val = 0 ∨ ((2:ℝ) ^ (-58:ℤ) ≤ |(H p i0).val| ∧ |(H p i0).val| ≤ 2 ^ 20)) :
    (K.lin (AL B).o H p c).fin ∧ (K.lin (AL B).o H p c).val = (bv b).val * (H p i0).val := by
  have hmem := List.mem_of_find?_eq_some hr
  have hro := List.all_eq_true.mp hC.orow r hmem
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, hrest, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hro
  obtain ⟨⟨⟨hv, -⟩, -⟩, ⟨⟨-, hb⟩, -⟩⟩ := hro
  have hent : ∀ i : Fin 32 × HD 64, (AL B).o c i = bv (if ii = flatQ i then b else 0) := by
    intro i
    show bv (entryBits B.o vq c.val (flatQ i)) = _
    unfold entryBits
    rw [hr]
    simp only [hv, hrest, restAt_single]
  have hbv : (bv b).val = (2:ℝ) ^ (-48:ℤ) ∨ (bv b).val = (2:ℝ) ^ (-47:ℤ) := by
    rcases hb with hb | hb <;> rw [hb]
    · exact Or.inl val_10112
    · exact Or.inr val_10240
  have hbfin : (bv b).fin := by rcases hb with hb | hb <;> rw [hb] <;> decide
  have hwf : ∀ i, ((AL B).o c i).fin := by
    intro i; rw [hent]; split_ifs
    · exact hbfin
    · decide
  have hz : ∀ i, i ≠ i0 → ((AL B).o c i).val * (H p i).val = 0 := by
    intro i hi
    rw [hent, if_neg (fun e => hi (flatQ_inj (by rw [← e, hi0]))), bv_zero, NetSem2.val_zero16, zero_mul]
  have h1 : ((AL B).o c i0).val = (bv b).val := by rw [hent, if_pos hi0.symm]
  rcases hval with h0 | ⟨hlo, hhi⟩
  · have hall : ∀ i, ((AL B).o c i).val * (H p i).val = 0 := by
      intro i
      by_cases hi : i = i0
      · rw [hi, h0, mul_zero]
      · exact hz i hi
    obtain ⟨r1, r2⟩ := lin_zero2 hK.toOk2 (AL B).o H p c hso hwf hHf hall
    exact ⟨r1, by rw [r2, h0, mul_zero]⟩
  · obtain ⟨e, he, he1, he2⟩ : ∃ e : ℤ, (bv b).val = (2:ℝ) ^ e ∧ -60 ≤ e ∧ e ≤ 0 := by
      rcases hbv with h | h
      · exact ⟨-48, h, by norm_num, by norm_num⟩
      · exact ⟨-47, h, by norm_num, by norm_num⟩
    obtain ⟨w, hwfin, hwv, hwex⟩ := scale_pow2 (H p i0) hlo hhi e he1 he2
    have hbig : ∑ i, |((AL B).o c i).val * (H p i).val| ≤ (2:ℝ) ^ (120:ℤ) := by
      rw [Finset.sum_eq_single i0 (fun i _ hi => by rw [hz i hi, abs_zero]) (fun h => absurd (Finset.mem_univ _) h), h1,
        he, abs_mul, abs_of_pos (by positivity : (0:ℝ) < (2:ℝ) ^ e)]
      have : (2:ℝ) ^ e ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) he2
      calc (2:ℝ) ^ e * |(H p i0).val| ≤ 1 * 2 ^ 20 := mul_le_mul this hhi (abs_nonneg _) (by norm_num)
        _ ≤ (2:ℝ) ^ (120:ℤ) := by norm_num
    refine ⟨(lin_one hK.toOk2 (AL B).o H p c hso hwf hHf hbig i0 hz w hwfin hwex (by rw [h1, he, hwv]) ⟨?_, ?_⟩).1, ?_⟩
    · unfold Nrm; right; rw [h1, he, abs_of_pos (by positivity)]; exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    · unfold Nrm; right; exact le_trans (by norm_num [zpow_neg]) hlo
    · rw [(lin_one hK.toOk2 (AL B).o H p c hso hwf hHf hbig i0 hz w hwfin hwex (by rw [h1, he, hwv]) ⟨?_, ?_⟩).2, hwv, he]
      · unfold Nrm; right; rw [h1, he, abs_of_pos (by positivity)]; exact zpow_le_zpow_right₀ (by norm_num) (by omega)
      · unfold Nrm; right; exact le_trans (by norm_num [zpow_neg]) hlo

/-- **a column without an o row** gets 0 from the attention -/
theorem orow_zero (hK : K.Ok3 eps base 64 Tmax Pmax Ws Ns) (hso : Sh2 Ws (Fin 2560) (Fin 32 × HD 64))
    {B : BlockData} {T : ℕ} (H : Fin T → Fin 32 × HD 64 → B16) (p : Fin T)
    (hHf : ∀ i, (H p i).fin) (c : Fin 2560) (hr : B.o.find? (fun r => r.i == c.val) = none) :
    (K.lin (AL B).o H p c).fin ∧ (K.lin (AL B).o H p c).val = 0 := by
  have hent : ∀ i : Fin 32 × HD 64, (AL B).o c i = bv 0 := by
    intro i
    show bv (entryBits B.o vq c.val (flatQ i)) = _
    unfold entryBits
    rw [hr]
  exact lin_zero2 hK.toOk2 (AL B).o H p c hso (fun i => by rw [hent]; decide) hHf
    (fun i => by rw [hent, bv_zero, NetSem2.val_zero16, zero_mul])

end TM.Parse.Slot

#print axioms TM.Parse.Slot.vrow_val
#print axioms TM.Parse.Slot.orow_val
#print axioms TM.Parse.Slot.orow_zero
