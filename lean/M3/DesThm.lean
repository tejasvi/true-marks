/-
M3.DesThm: at a position holding a designed row, the normalised row, the raw queries/keys/values (single products), the normed
queries and keys after QK-norm are all known bit for bit (value level), from the kernel-checked facts of M3.ExactData's checkers.
Everything is stated for any layer whose q, k, v rows are given by `Cert.entryBits` of row lists (as `Cert.layerOf` builds them).
-/
import M3.ExactData
import NetSem2.Quiet2

open scoped BigOperators
open B16 NetSem

namespace NetSem2.M3

open Cert

variable {K : Kernel} {eps base : ℝ} {Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}

theorem nrm_of_ex {a : B16} (h : 1 ≤ a.ex) : Nrm a := by
  right
  unfold B16.val B16.ival
  have hm : (128 : ℤ) * 2 ^ (a.ex - 1) ≤ a.mag := by
    unfold B16.mag; rw [if_neg (by omega)]; push_cast
    have : (0:ℤ) ≤ a.fr := by positivity
    have : (0:ℤ) ≤ 2 ^ (a.ex - 1) := by positivity
    nlinarith
  have h1 : (1:ℤ) ≤ 2 ^ (a.ex - 1) := one_le_pow₀ (by norm_num)
  have h2 : (128:ℤ) ≤ a.mag := by linarith
  have h3 : (128:ℝ) ≤ |((a.ival : ℤ) : ℝ)| := by
    have : |a.ival| = a.mag := B16.abs_ival a
    rw [show |((a.ival : ℤ) : ℝ)| = ((|a.ival| : ℤ) : ℝ) by push_cast; rfl, this]; exact_mod_cast h2
  rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < (2:ℝ) ^ (-133:ℤ))]
  unfold B16.ival at h3
  calc (2:ℝ) ^ (-126:ℤ) = 128 * (2:ℝ) ^ (-133:ℤ) := by norm_num [zpow_neg]
    _ ≤ _ := mul_le_mul_of_nonneg_right h3 (by positivity)

theorem getD_mem_of_lt {l : List Nat} {i : ℕ} (h : i < l.length) : l.getD i 0 ∈ l := by
  rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h

theorem index_of_mem {l : List Nat} {c : Nat} (h : c ∈ l) : ∃ t < l.length, l.getD t 0 = c := by
  obtain ⟨t, ht, he⟩ := List.mem_iff_getElem.mp h
  exact ⟨t, ht, by rw [List.getD_eq_getElem _ _ ht, he]⟩

/-- sums over a head row in flat order -/
theorem sum_HD64 {R : Type} [AddCommMonoid R] (g : ℕ → R) : ∑ f : HD 64, g (flatF f) = ∑ i : Fin 128, g i.val := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, show (128 : ℕ) = 64 + 64 from rfl, Fin.sum_univ_add]
  simp only [flatF, Fin.val_zero, Fin.val_one, Fin.coe_castAdd, Fin.coe_natAdd, zero_mul, zero_add, one_mul]

/-- **the designed row after the input norm** (weight exactly 1) -/
theorem des_norm (hK : K.Ok3 eps base 64 Tmax Pmax Ws Ns) (heps : eps = ((1:ℕ):ℝ) / ((1000000:ℕ):ℝ)) (hd : Sz2 Ns 1024)
    {ND : Nat} {prim sigb veto : List Nat} {drows : List (List Nat)} {Rrow : List Int} (hc : chkRows ND prim sigb veto drows Rrow = true)
    {T : ℕ} (w : Fin 1024 → B16) (hw : ∀ c, (w c).fin ∧ (w c).val = 1) (x : Fin T → Fin 1024 → B16) (p : Fin T) (t : ℕ)
    (ht : t < ND) (hx : ∀ c : Fin 1024, x p c = bv ((drows.getD t []).getD c.val 0)) :
    (∀ c, (x p c).fin ∧ |(x p c).val| ≤ 2 ^ 20) ∧
    (∀ c, (K.norm w x p c).fin ∧ |(K.norm w x p c).val| ≤ 2 * 1024) ∧
    (∀ c : Fin 1024, c.val = prim.getD t 0 → (K.norm w x p c).val = (bv (sigb.getD t 0)).val) ∧
    (∀ t' < ND, t' ≠ t → ∀ c : Fin 1024, c.val = prim.getD t' 0 → (K.norm w x p c).val = 0) ∧
    (∀ c : Fin 1024, c.val ∈ veto → (K.norm w x p c).val = 0) ∧
    prim.length = ND ∧ (∀ c ∈ prim, c < 1024) := by
  have heps0 : 0 < eps := by rw [heps]; norm_num
  simp only [chkRows, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hlen, hlt⟩, hrows⟩ := hc
  have hr := all_range hrows t ht
  simp only [chkRow1, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hr
  obtain ⟨⟨⟨⟨⟨hl, hall⟩, hbrk⟩, hknw⟩, hoth⟩, hvet⟩ := hr
  set row := drows.getD t [] with hrow
  set R := Rrow.getD t 0 with hR
  have hent : ∀ c : Fin 1024, finB (row.getD c.val 0) = true ∧ |iv (row.getD c.val 0)| ≤ 2 ^ 153 := by
    intro c
    have := List.all_eq_true.mp hall _ (getD_mem_of_lt (by rw [hl]; exact c.isLt))
    simpa [Bool.and_eq_true, decide_eq_true_eq] using this
  have hxf : ∀ c, (x p c).fin ∧ |(x p c).val| ≤ 2 ^ 20 := by
    intro c
    rw [hx c]
    refine ⟨bv_fin (hent c).1, ?_⟩
    have := abs_val_le (a := bv (row.getD c.val 0)) (n := 153) (hent c).2
    have e : (2:ℝ) ^ ((153:ℕ) - 133 : ℤ) = 2 ^ 20 := by norm_num
    rw [e] at this; exact this
  have hxf56 : ∀ c, |(x p c).val| ≤ (2:ℝ) ^ (56:ℤ) := fun c => (hxf c).2.trans (by norm_num)
  have hcard : Sz2 Ns (Fintype.card (Fin 1024)) := by rw [Fintype.card_fin]; exact hd
  have hnorm := fun c => ord_norm2 hK.toOk2 heps0 hw (by norm_num) hd x p hxf c
  have hone := fun c => norm_one2 hK.toOk2 heps0 w x p c (hw c) (fun c => (hxf c).1) hxf56 hcard
  -- the scale bracket
  have hsum : ∑ c, (x p c).ival ^ 2 = (row.map fun b => iv b ^ 2).sum := by
    rw [← sum_getD (fun b => iv b ^ 2) row 1024 hl]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hx c]; rfl
  obtain ⟨hb1, hb2⟩ := brk_rho (by norm_num) (x p) (Fintype.card_fin 1024) row R hsum hbrk
  rw [← heps] at hb1 hb2
  have hR0 : 0 < R := by
    simp only [brk, Bool.and_eq_true, decide_eq_true_eq] at hbrk; exact hbrk.1.1
  have hzero : ∀ c : Fin 1024, iv (row.getD c.val 0) = 0 → (K.norm w x p c).val = 0 := by
    intro c hc0
    rw [(hone c).2.1]
    exact (rms_zero hK.toOk2 x p c hcard (fun c => (hxf c).1) hxf56 (by rw [hx c]; exact val_eq_zero_of_iv hc0)).2
  refine ⟨hxf, fun c => ⟨(hnorm c).1, (hnorm c).2.1⟩, ?_, ?_, ?_, hlen, ?_⟩
  · intro c hc
    rw [(hone c).2.1]
    refine (rms_knw hK x p c hcard (fun c => (hxf c).1) hxf56 hb1 hb2 hR0 (row.getD (prim.getD t 0) 0) (sigb.getD t 0)
      (by rw [hx c, hc]) hknw).2
  · intro t' ht' hne c hc
    apply hzero c
    rw [hc]
    have := all_range hoth t' ht'
    simp only [Bool.or_eq_true, beq_iff_eq] at this
    rcases this with h | h
    · exact absurd h hne
    · exact h
  · intro c hc
    apply hzero c
    have := List.all_eq_true.mp hvet c.val hc
    simpa using this
  · intro c hc
    exact of_decide_eq_true (List.all_eq_true.mp hlt c hc)

/-- **a raw row entry at a designed position**: a single product, exact -/
theorem des_lin (hK : K.Ok3 eps base 64 Tmax Pmax Ws Ns) {T : ℕ} {ι : Type} [Fintype ι] (W : ι → Fin 1024 → B16)
    (a : Fin T → Fin 1024 → B16) (p : Fin T) (i : ι) (hs : Sh2 Ws ι (Fin 1024)) (hW : ∀ c, (W i c).fin)
    (hWb : ∑ c, |(W i c).val| ≤ 2 ^ 14) (ha : ∀ c, (a p c).fin ∧ |(a p c).val| ≤ 2 * 1024) (c0 : Fin 1024)
    (hz : ∀ c, c ≠ c0 → (W i c).val * (a p c).val = 0) (r : Nat) (hr : (W i c0).val * (a p c0).val = (bv r).val) (hrf : finB r = true)
    (hr8 : iv r = 0 ∨ (8 ≤ exB r ∧ Nrm (W i c0) ∧ Nrm (a p c0))) :
    (K.lin W a p i).fin ∧ (K.lin W a p i).val = (bv r).val := by
  have hbig : ∑ c, |(W i c).val * (a p c).val| ≤ (2:ℝ) ^ (120:ℤ) := by
    have h1 : ∑ c, |(W i c).val * (a p c).val| ≤ (∑ c, |(W i c).val|) * (2 * 1024) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun c _ => ?_
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (ha c).2 (abs_nonneg _)
    have h2 : (∑ c, |(W i c).val|) * (2 * 1024) ≤ 2 ^ 14 * (2 * 1024) := mul_le_mul_of_nonneg_right hWb (by norm_num)
    have h3 : (2:ℝ) ^ 14 * (2 * 1024) ≤ (2:ℝ) ^ (120:ℤ) := by norm_num
    linarith
  rcases hr8 with h0 | ⟨h8, hN1, hN2⟩
  · have hv0 : (bv r).val = 0 := val_eq_zero_of_iv h0
    have hall : ∀ c, (W i c).val * (a p c).val = 0 := by
      intro c; by_cases hc : c = c0
      · rw [hc, hr, hv0]
      · exact hz c hc
    obtain ⟨h1, h2⟩ := lin_zero2 hK.toOk2 W a p i hs hW (fun c => (ha c).1) hall
    exact ⟨h1, by rw [h2, hv0]⟩
  · exact lin_one hK.toOk2 W a p i hs hW (fun c => (ha c).1) hbig c0 hz (bv r) (bv_fin hrf) h8 hr ⟨hN1, hN2⟩

/-- **a norm row known by its values** (128 entries in flat order, checked by `chkNorm1`): the norm (without weight) is known -/
theorem des_rms (hK : K.Ok3 eps base 64 Tmax Pmax Ws Ns) (heps : eps = ((1:ℕ):ℝ) / ((1000000:ℕ):ℝ)) (hm : Sz2 Ns 128)
    {I : Type} (Y : I → HD 64 → B16) (i : I) (v hat : List Nat) (R : Int) (hc : chkNorm1 v hat R = true)
    (hY : ∀ f, (Y i f).fin) (hYv : ∀ f, (Y i f).val = (bv (v.getD (flatF f) 0)).val) :
    ∀ f, (K.rms Y i f).fin ∧ (K.rms Y i f).val = (bv (hat.getD (flatF f) 0)).val := by
  simp only [chkNorm1, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hall, hbrk⟩, hl⟩, hent⟩ := hc
  have hcard : Sz2 Ns (Fintype.card (HD 64)) := by
    have : Fintype.card (HD 64) = 128 := by simp [HD]
    rw [this]; exact hm
  have hYb : ∀ f, |(Y i f).val| ≤ (2:ℝ) ^ (56:ℤ) := by
    intro f
    rw [hYv f]
    have hm' : flatF f < v.length := by
      rw [hl]; unfold flatF; have := f.1.isLt; have := f.2.isLt; omega
    have := List.all_eq_true.mp hall _ (getD_mem_of_lt hm')
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    have h2 := abs_val_le (a := bv (v.getD (flatF f) 0)) (n := 189) this.2
    have e : (2:ℝ) ^ ((189:ℕ) - 133 : ℤ) = (2:ℝ) ^ (56:ℤ) := by norm_num
    rw [e] at h2; exact h2
  have hsum : ∑ f, (Y i f).ival ^ 2 = (v.map fun b => iv b ^ 2).sum := by
    rw [← sum_getD (fun b => iv b ^ 2) v 128 hl, ← sum_HD64 (fun j => iv (v.getD j 0) ^ 2)]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [ival_eq_of_val_eq (hYv f)]; rfl
  obtain ⟨hb1, hb2⟩ := brk_rho (by norm_num) (Y i) (by simp [HD]) v R hsum hbrk
  rw [← heps] at hb1 hb2
  have hR0 : 0 < R := by
    simp only [brk, Bool.and_eq_true, decide_eq_true_eq] at hbrk; exact hbrk.1.1
  intro f
  have hfi : flatF f < 128 := by unfold flatF; have := f.1.isLt; have := f.2.isLt; omega
  have he := all_range hent (flatF f) hfi
  split_ifs at he with h0
  · simp only [Bool.and_eq_true, beq_iff_eq] at he
    obtain ⟨hz, hf⟩ := he
    have hY0 : (Y i f).val = 0 := by rw [hYv f]; exact val_eq_zero_of_iv h0
    obtain ⟨h1, h2⟩ := rms_zero hK.toOk2 Y i f hcard hY hYb hY0
    exact ⟨h1, by rw [h2, val_eq_zero_of_iv hz]⟩
  · simp only [Bool.or_eq_true] at he
    rcases he with hk | hk
    · exact rms_knw hK Y i f hcard hY hYb hb1 hb2 hR0 _ _ (hYv f) hk
    · exact rms_knw_up hK Y i f hcard hY hYb hb1 hb2 hR0 _ _ (hYv f) hk

/-- the product with a norm weight, known by `chkKey1` -/
theorem des_wmul (hK : K.Ok3 eps base 64 Tmax Pmax Ws Ns) (heps0 : 0 < eps) (hm : Sz2 Ns 128) {I : Type} (wn : HD 64 → B16)
    (Y : I → HD 64 → B16) (i : I) (hY : ∀ f, (Y i f).fin) (hYb : ∀ f, |(Y i f).val| ≤ (2:ℝ) ^ (56:ℤ))
    (kn kh ky : List Nat) (hc : chkKey1 kn kh ky = true) (hwn : ∀ f, wn f = bv (kn.getD (flatF f) 0))
    (hr : ∀ f, (K.rms Y i f).fin ∧ (K.rms Y i f).val = (bv (kh.getD (flatF f) 0)).val) :
    ∀ f, (K.norm wn Y i f).fin ∧ (K.norm wn Y i f).val = (bv (ky.getD (flatF f) 0)).val := by
  intro f
  have hfi : flatF f < 128 := by unfold flatF; have := f.1.isLt; have := f.2.isLt; omega
  have he := all_range hc (flatF f) hfi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at he
  obtain ⟨⟨⟨⟨hwf, hwb⟩, hkf⟩, hyf⟩, hrest⟩ := he
  have hcard : Sz2 Ns (Fintype.card (HD 64)) := by
    have : Fintype.card (HD 64) = 128 := by simp [HD]
    rw [this]; exact hm
  have hprod : |(wn f).val * (K.rms Y i f).val| ≤ (2:ℝ) ^ (120:ℤ) := by
    obtain ⟨-, hs⟩ := rms_spec2 hK.toOk2 heps0 Y i f hY hYb hcard
    have hX := div_rho_le heps0 (Y i) f
    have hc128 : (Fintype.card (HD 64) : ℝ) = 128 := by norm_num [HD]
    rw [hc128] at hX
    have h134 : (2:ℝ) ^ (-134:ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
    have a2 : |(K.rms Y i f).val| ≤ 2 ^ 60 := by
      have := abs_le_of_close hs
      have := abs_nonneg ((Y i f).val / rho eps (Y i))
      linarith
    rw [hwn f, abs_mul]
    have a1 := abs_val_le (a := bv (kn.getD (flatF f) 0)) (n := 153) hwb
    have e : (2:ℝ) ^ ((153:ℕ) - 133 : ℤ) = 2 ^ 20 := by norm_num
    rw [e] at a1
    calc |(bv (kn.getD (flatF f) 0)).val| * |(K.rms Y i f).val| ≤ 2 ^ 20 * 2 ^ 60 :=
          mul_le_mul a1 a2 (abs_nonneg _) (by positivity)
      _ ≤ (2:ℝ) ^ (120:ℤ) := by norm_num
  have hm := hK.mul_ok (fun ic : I × HD 64 => wn ic.2) (fun ic => K.rms Y ic.1 ic.2) (i, f) (by rw [hwn f]; exact bv_fin hwf)
    (hr f).1 hprod
  have hm' : IsRound ((wn f).val * (K.rms Y i f).val) (K.norm wn Y i f) := hm
  refine ⟨hm'.fin, ?_⟩
  rw [hwn f, (hr f).2] at hm'
  split_ifs at hrest with h0
  · simp only [beq_iff_eq] at hrest
    rw [val_eq_zero_of_iv h0, mul_zero] at hm'
    rw [hm'.zero, val_eq_zero_of_iv hrest]
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hrest
    obtain ⟨hlt, hex⟩ := hrest
    apply round_known (bv_fin hyf) hex hm'
    rw [val_iv, val_iv, val_iv]
    have hu : (0:ℝ) < (2:ℝ) ^ (-133:ℤ) := by positivity
    have e : (iv (kn.getD (flatF f) 0) : ℝ) * (2:ℝ) ^ (-133:ℤ) * ((iv (kh.getD (flatF f) 0) : ℝ) * (2:ℝ) ^ (-133:ℤ)) -
        (iv (ky.getD (flatF f) 0) : ℝ) * (2:ℝ) ^ (-133:ℤ) =
        ((iv (kn.getD (flatF f) 0) : ℝ) * iv (kh.getD (flatF f) 0) - iv (ky.getD (flatF f) 0) * 2 ^ 133) *
          ((2:ℝ) ^ (-133:ℤ) * (2:ℝ) ^ (-133:ℤ)) := by
      have : (2:ℝ) ^ (-133:ℤ) * 2 ^ 133 = 1 := by rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]; norm_num
      linear_combination (iv (ky.getD (flatF f) 0) : ℝ) * (2:ℝ) ^ (-133:ℤ) * this
    rw [e, abs_mul, abs_of_pos (by positivity : (0:ℝ) < (2:ℝ) ^ (-133:ℤ) * (2:ℝ) ^ (-133:ℤ))]
    have hlt' : (2:ℝ) * |(iv (kn.getD (flatF f) 0) : ℝ) * iv (kh.getD (flatF f) 0) - iv (ky.getD (flatF f) 0) * 2 ^ 133| <
        (lg (ky.getD (flatF f) 0) : ℝ) * 2 ^ 133 := by exact_mod_cast hlt
    have hp : (0:ℝ) < (2:ℝ) ^ (-133:ℤ) := hu
    have e2 : (2:ℝ) ^ 133 * ((2:ℝ) ^ (-133:ℤ) * (2:ℝ) ^ (-133:ℤ)) = (2:ℝ) ^ (-133:ℤ) := by
      rw [← mul_assoc, show (2:ℝ) ^ 133 * (2:ℝ) ^ (-133:ℤ) = 1 by
        rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]; norm_num, one_mul]
    calc 2 * (|(iv (kn.getD (flatF f) 0) : ℝ) * iv (kh.getD (flatF f) 0) - iv (ky.getD (flatF f) 0) * 2 ^ 133| *
          ((2:ℝ) ^ (-133:ℤ) * (2:ℝ) ^ (-133:ℤ)))
        = (2 * |(iv (kn.getD (flatF f) 0) : ℝ) * iv (kh.getD (flatF f) 0) - iv (ky.getD (flatF f) 0) * 2 ^ 133|) *
          ((2:ℝ) ^ (-133:ℤ) * (2:ℝ) ^ (-133:ℤ)) := by ring
      _ < ((lg (ky.getD (flatF f) 0) : ℝ) * 2 ^ 133) * ((2:ℝ) ^ (-133:ℤ) * (2:ℝ) ^ (-133:ℤ)) :=
          mul_lt_mul_of_pos_right hlt' (by positivity)
      _ = (lg (ky.getD (flatF f) 0) : ℝ) * (2:ℝ) ^ (-133:ℤ) := by rw [mul_assoc, e2]
      _ = (lgap (bv (ky.getD (flatF f) 0)) : ℝ) * (2:ℝ) ^ (-133:ℤ) := rfl

end NetSem2.M3
