/-
TM.Look.L11Query: the queries of layer 11's look-up heads at a MARK (a/lookup/DESIGN_LOOKUP.md section 5).

At a MARK the normalised row is 16 times the row (`mark10_norm16`): 16 at anchor 1, +-2^-10 at the code columns of a named slot,
0 at those of an empty slot.  Head f's raw query is then exactly +-1 at the 44 content dimensions (2^10 times the code bit's
+-2^-10) and 21/16 at the 10 indicator dimensions (21/256 times 16); every other dimension 0.  Its QK-norm with the gain 256 is
exactly 370 times the signs (content), 486 (indicator) for a named slot, and 0 (content), 916 (indicator) for an empty slot:
the windows of the tight norm clause lie inside half a gap around 185/128, 243/128 and 229/64.
-/
import TM.Look.L11Entry
import TM.Look.QKNorm

set_option maxRecDepth 100000

open scoped BigOperators
open NetSem NetSem2 B16

namespace TM.Look.L11

open Cert TM.Parse

/-- the raw queries of layer 11 on a stream y: (head, position), dimension -/
def rawQ (K : Kernel) {T : ℕ} (y : Fin T → Fin dq → B16) : Fin Hq × Fin T → HD mq → B16 :=
  fun i d => K.lin A11.q (K.norm A11.n1 y) i.2 (i.1, d)

/-- the QK-normed queries of layer 11 (before the rotation) -/
def qryN (K : Kernel) {T : ℕ} (y : Fin T → Fin dq → B16) : Fin Hq × Fin T → HD mq → B16 :=
  K.norm A11.qn (rawQ K y)

/-! ## 1. Bits -/

theorem val_0x4480 : (bv 0x4480).val = 1024 := by
  rw [show (bv 0x4480).val = ((bv 0x4480).ival : ℝ) * (2 : ℝ) ^ (-133 : ℤ) from rfl,
    show (bv 0x4480).ival = 2 ^ 143 by decide]
  rw [show ((2 ^ 143 : ℤ) : ℝ) = (2 : ℝ) ^ (143 : ℤ) by norm_num, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  norm_num

theorem val_0x3da8 : (bv 0x3da8).val = 21 / 256 := by
  rw [show (bv 0x3da8).val = ((bv 0x3da8).ival : ℝ) * (2 : ℝ) ^ (-133 : ℤ) from rfl,
    show (bv 0x3da8).ival = 21 * 2 ^ 125 by decide]
  rw [show ((21 * 2 ^ 125 : ℤ) : ℝ) = 21 * (2 : ℝ) ^ (125 : ℤ) by norm_num, mul_assoc,
    ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  norm_num

theorem val_0x4380 : (bv 0x4380).val = 256 := by
  rw [show (bv 0x4380).val = ((bv 0x4380).ival : ℝ) * (2 : ℝ) ^ (-133 : ℤ) from rfl,
    show (bv 0x4380).ival = 2 ^ 141 by decide]
  rw [show ((2 ^ 141 : ℤ) : ℝ) = (2 : ℝ) ^ (141 : ℤ) by norm_num, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  norm_num

/-! ## 2. The query rows -/

theorem sh_q : Sh2 (shapes Vq dq Hq Gq mq Fq) (Fin Hq × HD mq) (Fin dq) :=
  ⟨by simp [dq], by simp [shapes, Fintype.card_prod, HD, Vq, dq, Hq, Gq, mq, Fq]⟩


theorem qSpec_at (f h i : ℕ) (hf : f < 14) (hh : h < 2) (hi : i < 64) :
    qSpec (f * 128 + h * 64 + i) =
      if 42 ≤ i then [(cCodeN f (i - 42), 0x4480)] else if 37 ≤ i then [(1, 0x3da8)] else [] := by
  unfold qSpec
  rw [show (f * 128 + h * 64 + i) / 128 = f by omega, show (f * 128 + h * 64 + i) % 64 = i by omega, if_pos hf]

theorem q_row (f : Fin 14) (d : HD mq) (c : Fin dq) :
    A11.q (hF f, d) c = bv (restAt (qSpec (f.val * 128 + d.1.val * 64 + d.2.val)) c.val) := by
  show bv (entryBits B.q TM.Look.vq40 (flatQ (hF f, d)) c.val) = _
  rw [q_entry]; rfl

/-- the code columns of the slots: below 2560, and no anchor, copy or payload column -/
theorem code_cols : (List.range 14).all (fun f => (List.range 22).all (fun b =>
    decide (cCodeN f b < 2560) && !(Q4.anchors.contains (cCodeN f b)) && !(Q4.colCopy.contains (cCodeN f b)) &&
    !(payloadCols.contains (cCodeN f b)))) = true := by decide

theorem code_col (f b : ℕ) (hf : f < 14) (hb : b < 22) :
    cCodeN f b < 2560 ∧ cCodeN f b ∉ Q4.anchors ∧ cCodeN f b ∉ Q4.colCopy ∧ cCodeN f b ∉ payloadCols := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp code_cols f (List.mem_range.mpr hf)) b (List.mem_range.mpr hb)
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨h1, fun hm => ?_, fun hm => ?_, fun hm => ?_⟩
  · rw [List.contains_iff_mem.mpr hm] at h2; exact Bool.noConfusion h2
  · rw [List.contains_iff_mem.mpr hm] at h3; exact Bool.noConfusion h3
  · rw [List.contains_iff_mem.mpr hm] at h4; exact Bool.noConfusion h4

/-! ## 3. The raw queries at a MARK -/

/-- the sign of a code bit -/
noncomputable def sgnB (b : Bool) : ℝ := if b then 1 else -1

/-- the raw query of head f at a MARK whose slot f holds the name n (dimension d) -/
noncomputable def rN (n : Nm) (d : HD mq) : ℝ :=
  if 42 ≤ d.2.val then sgnB (codeBitN n (d.2.val - 42)) else if 37 ≤ d.2.val then 21 / 16 else 0

/-- the raw query of head f at a MARK whose slot f is empty -/
noncomputable def rE (d : HD mq) : ℝ := if 42 ≤ d.2.val then 0 else if 37 ≤ d.2.val then 21 / 16 else 0

theorem val_pm10 (b : Bool) : (bv (if b then 0x3A80 else 0xBA80)).val = 16 * sv b ∧
    (bv (if b then 0x3A80 else 0xBA80)).fin ∧ 2 ≤ (bv (if b then 0x3A80 else 0xBA80)).ex := by
  cases b
  · refine ⟨?_, by decide, by decide⟩
    simp only [Bool.false_eq_true, if_false, sv]
    rw [show (bv 0xBA80).val = ((bv 0xBA80).ival : ℝ) * (2 : ℝ) ^ (-133 : ℤ) from rfl,
      show (bv 0xBA80).ival = -(2 ^ 123) by decide]
    rw [show ((-(2 ^ 123) : ℤ) : ℝ) = -(2 : ℝ) ^ (123 : ℤ) by norm_num, neg_mul, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num
  · refine ⟨?_, by decide, by decide⟩
    simp only [if_true, sv]
    rw [show (bv 0x3A80).val = ((bv 0x3A80).ival : ℝ) * (2 : ℝ) ^ (-133 : ℤ) from rfl,
      show (bv 0x3A80).ival = 2 ^ 123 by decide]
    rw [show ((2 ^ 123 : ℤ) : ℝ) = (2 : ℝ) ^ (123 : ℤ) by norm_num, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num

theorem val_16 : (bv 0x4180).val = 16 ∧ (bv 0x4180).fin ∧ 2 ≤ (bv 0x4180).ex := by
  refine ⟨?_, by decide, by decide⟩
  rw [show (bv 0x4180).val = ((bv 0x4180).ival : ℝ) * (2 : ℝ) ^ (-133 : ℤ) from rfl,
    show (bv 0x4180).ival = 2 ^ 137 by decide]
  rw [show ((2 ^ 137 : ℤ) : ℝ) = (2 : ℝ) ^ (137 : ℤ) by norm_num, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  norm_num

/-- a query row as a function of the column: the single entry at c0 -/
theorem q_single (f : Fin 14) (d : HD mq) (c0 : ℕ) (hc0 : c0 < 2560) (wb : ℕ)
    (hs : qSpec (f.val * 128 + d.1.val * 64 + d.2.val) = [(c0, wb)]) (c : Fin dq) :
    A11.q (hF f, d) c = if c = ⟨c0, hc0⟩ then bv wb else 0#16 := by
  rw [q_row, hs, restAt_single]
  by_cases h : c = ⟨c0, hc0⟩
  · rw [if_pos (by rw [h]), if_pos h]
  · rw [if_neg (fun h' => h (Fin.ext h'.symm)), if_neg h]

variable {K : Kernel}

/-- **the raw query of head f at a MARK**: for a slot holding the name n (code words +-2^-14 after the parse) -/
theorem rawQ_named (hK : KR3 K) {T : ℕ} (x y : Fin T → Fin dq → B16) (p : Fin T) {pl : Option (TM.System1.Line Nm)}
    (hP : ParseRow pl (x p)) (hM : Mark10 (x p) (y p)) (f : Fin 14) (n : Nm)
    (hcode : ∀ b : Fin 22, at' (x p) (cCode f b) = sv (codeBit n b)) (d : HD mq) :
    (rawQ K y (hF f, p) d).fin ∧ (rawQ K y (hF f, p) d).val = rN n d := by
  have hw1 : ∀ c, (A11.n1 c).fin ∧ (A11.n1 c).val = 1 := fun c => Cert.bv_one
  have hsz : Sz2 (normLens dq mq) 2560 := ⟨by norm_num, by simp [normLens, dq, mq]⟩
  have hN := mark10_norm16 hK hsz hw1 x y p hP hM
  have hafin : ∀ c, (K.norm A11.n1 y p c).fin := fun c => (hN c).1
  obtain ⟨h, i⟩ := d
  have hi := i.isLt
  have hh := h.isLt
  have hsp := qSpec_at f.val h.val i.val f.isLt hh hi
  by_cases h42 : 42 ≤ i.val
  · -- content: 2^10 times the normalised code entry +-2^-10
    rw [if_pos h42] at hsp
    have hb : i.val - 42 < 22 := by have : i.val < 64 := hi; omega
    obtain ⟨hc1, -, hc3, hc4⟩ := code_col f.val (i.val - 42) f.isLt hb
    set c0 : Fin dq := ⟨cCodeN f.val (i.val - 42), hc1⟩ with hc0
    have hy : (y p c0).val = sv (codeBitN n (i.val - 42)) := by
      rw [hM.keep c0 hc3 hc4, ← L11.at'_fin (x p) c0]
      exact hcode ⟨i.val - 42, hb⟩
    obtain ⟨hbv, hbf, hbe⟩ := val_pm10 (codeBitN n (i.val - 42))
    have ha : (K.norm A11.n1 y p c0).val = 16 * sv (codeBitN n (i.val - 42)) := by
      rw [(hN c0).2.2 _ hbf hbe (by rw [hy, hbv]; ring), hbv]
    have hr := lin_single hK sh_q A11.q (K.norm A11.n1 y) p (hF f, (h, i)) c0
      (q_single f (h, i) _ hc1 0x4480 hsp) (by decide) hafin
      (if codeBitN n (i.val - 42) then 1 else -1) 0 (by split_ifs <;> norm_num) (by norm_num) (by norm_num)
      (by rw [val_0x4480, ha]; unfold sv; split_ifs <;> norm_num)
      (by
        right; refine ⟨Or.inr (by rw [val_0x4480]; norm_num), Or.inr ?_⟩
        rw [ha]; unfold sv; split_ifs <;> norm_num)
    refine ⟨hr.1, ?_⟩
    show (K.lin A11.q (K.norm A11.n1 y) p (hF f, (h, i))).val = _
    rw [hr.2]
    unfold rN sgnB
    rw [if_pos h42]
    split_ifs <;> norm_num
  · by_cases h37 : 37 ≤ i.val
    · -- indicator: 21/256 times 16
      rw [if_neg h42, if_pos h37] at hsp
      set c0 : Fin dq := ⟨1, by decide⟩ with hc0
      have hy : (y p c0).val = 1 := by
        rw [hM.keep c0 (by decide) (by decide)]
        have := hP.anchors 1 (by decide)
        rwa [show (1 : ℕ) = c0.val from rfl, L11.at'_fin] at this
      have ha : (K.norm A11.n1 y p c0).val = 16 := by
        rw [(hN c0).2.2 _ val_16.2.1 val_16.2.2 (by rw [hy, val_16.1]; ring), val_16.1]
      have hr := lin_single hK sh_q A11.q (K.norm A11.n1 y) p (hF f, (h, i)) c0
        (q_single f (h, i) 1 (by decide) 0x3da8 hsp) (by decide) hafin 21 (-4) (by norm_num) (by norm_num) (by norm_num)
        (by rw [val_0x3da8, ha]; norm_num)
        (by right; refine ⟨Or.inr (by rw [val_0x3da8]; norm_num), Or.inr (by rw [ha]; norm_num)⟩)
      refine ⟨hr.1, ?_⟩
      show (K.lin A11.q (K.norm A11.n1 y) p (hF f, (h, i))).val = _
      rw [hr.2]
      unfold rN
      rw [if_neg h42, if_pos h37]
      norm_num
    · -- no entry
      rw [if_neg h42, if_neg h37] at hsp
      have h0 := lin_zero2 hK.toOk2 A11.q (K.norm A11.n1 y) p (hF f, (h, i)) sh_q
        (fun c => by rw [q_row, hsp, restAt_nil]; decide) hafin
        (fun c => by rw [q_row, hsp, restAt_nil, val_zero16, zero_mul])
      refine ⟨h0.1, ?_⟩
      show (K.lin A11.q (K.norm A11.n1 y) p (hF f, (h, i))).val = _
      rw [h0.2]
      unfold rN
      rw [if_neg h42, if_neg h37]

/-- **the raw query of head f at a MARK**: for an empty slot (code words 0 after the parse) -/
theorem rawQ_empty (hK : KR3 K) {T : ℕ} (x y : Fin T → Fin dq → B16) (p : Fin T) {pl : Option (TM.System1.Line Nm)}
    (hP : ParseRow pl (x p)) (hM : Mark10 (x p) (y p)) (f : Fin 14)
    (hcode : ∀ b : Fin 22, at' (x p) (cCode f b) = 0) (d : HD mq) :
    (rawQ K y (hF f, p) d).fin ∧ (rawQ K y (hF f, p) d).val = rE d := by
  have hw1 : ∀ c, (A11.n1 c).fin ∧ (A11.n1 c).val = 1 := fun c => Cert.bv_one
  have hsz : Sz2 (normLens dq mq) 2560 := ⟨by norm_num, by simp [normLens, dq, mq]⟩
  have hN := mark10_norm16 hK hsz hw1 x y p hP hM
  have hafin : ∀ c, (K.norm A11.n1 y p c).fin := fun c => (hN c).1
  obtain ⟨h, i⟩ := d
  have hi := i.isLt
  have hh := h.isLt
  have hsp := qSpec_at f.val h.val i.val f.isLt hh hi
  by_cases h42 : 42 ≤ i.val
  · rw [if_pos h42] at hsp
    have hb : i.val - 42 < 22 := by have : i.val < 64 := hi; omega
    obtain ⟨hc1, -, hc3, hc4⟩ := code_col f.val (i.val - 42) f.isLt hb
    set c0 : Fin dq := ⟨cCodeN f.val (i.val - 42), hc1⟩ with hc0
    have hy : (y p c0).val = 0 := by
      rw [hM.keep c0 hc3 hc4, ← L11.at'_fin (x p) c0]
      exact hcode ⟨i.val - 42, hb⟩
    have ha : (K.norm A11.n1 y p c0).val = 0 := (hN c0).2.1 hy
    have hr := lin_single hK sh_q A11.q (K.norm A11.n1 y) p (hF f, (h, i)) c0
      (q_single f (h, i) _ hc1 0x4480 hsp) (by decide) hafin 0 0 (by norm_num) (by norm_num) (by norm_num)
      (by rw [ha]; norm_num) (Or.inl (by rw [ha, mul_zero]))
    refine ⟨hr.1, ?_⟩
    show (K.lin A11.q (K.norm A11.n1 y) p (hF f, (h, i))).val = _
    rw [hr.2]
    unfold rE
    rw [if_pos h42]
    norm_num
  · by_cases h37 : 37 ≤ i.val
    · rw [if_neg h42, if_pos h37] at hsp
      set c0 : Fin dq := ⟨1, by decide⟩ with hc0
      have hy : (y p c0).val = 1 := by
        rw [hM.keep c0 (by decide) (by decide)]
        have := hP.anchors 1 (by decide)
        rwa [show (1 : ℕ) = c0.val from rfl, L11.at'_fin] at this
      have ha : (K.norm A11.n1 y p c0).val = 16 := by
        rw [(hN c0).2.2 _ val_16.2.1 val_16.2.2 (by rw [hy, val_16.1]; ring), val_16.1]
      have hr := lin_single hK sh_q A11.q (K.norm A11.n1 y) p (hF f, (h, i)) c0
        (q_single f (h, i) 1 (by decide) 0x3da8 hsp) (by decide) hafin 21 (-4) (by norm_num) (by norm_num) (by norm_num)
        (by rw [val_0x3da8, ha]; norm_num)
        (by right; refine ⟨Or.inr (by rw [val_0x3da8]; norm_num), Or.inr (by rw [ha]; norm_num)⟩)
      refine ⟨hr.1, ?_⟩
      show (K.lin A11.q (K.norm A11.n1 y) p (hF f, (h, i))).val = _
      rw [hr.2]
      unfold rE
      rw [if_neg h42, if_pos h37]
      norm_num
    · rw [if_neg h42, if_neg h37] at hsp
      have h0 := lin_zero2 hK.toOk2 A11.q (K.norm A11.n1 y) p (hF f, (h, i)) sh_q
        (fun c => by rw [q_row, hsp, restAt_nil]; decide) hafin
        (fun c => by rw [q_row, hsp, restAt_nil, val_zero16, zero_mul])
      refine ⟨h0.1, ?_⟩
      show (K.lin A11.q (K.norm A11.n1 y) p (hF f, (h, i))).val = _
      rw [h0.2]
      unfold rE
      rw [if_neg h42, if_neg h37]

/-! ## 4. Exact QK-norm entries -/

/-- **an exact QK-normed entry**: the raw entry x ≠ 0 of a row whose scale lies in [L, U]; if the window around x / rho lies
inside half the gap around b, and the gain times b is z 2^e, the normed entry is exactly z 2^e -/
theorem norm_exact (hK : KR3 K) {I : Type} (X : I → HD mq → B16) (i : I) (d : HD mq) (w : HD mq → B16)
    (hX : ∀ d, (X i d).fin) (hXb : ∀ d, |(X i d).val| ≤ (2:ℝ) ^ (56:ℤ)) {L U : ℝ} (hL : 0 < L)
    (hLρ : L ≤ rho (1 / 1000000) (X i)) (hρU : rho (1 / 1000000) (X i) ≤ U)
    {b : B16} (hb : b.fin) (hex : 2 ≤ b.ex)
    (hne : (2:ℝ) ^ (-126:ℤ) ≤ |(X i d).val| / U)
    (hw1 : 2 * (b.val - (min ((X i d).val / U) ((X i d).val / L) - (2:ℝ) ^ (-16:ℤ) * (|(X i d).val| / L))) <
      lgap b * (2:ℝ) ^ (-133:ℤ))
    (hw2 : 2 * ((max ((X i d).val / U) ((X i d).val / L) + (2:ℝ) ^ (-16:ℤ) * (|(X i d).val| / L)) - b.val) <
      lgap b * (2:ℝ) ^ (-133:ℤ))
    {gv : ℝ} (hw : (w d).fin ∧ (w d).val = gv) (z e : ℤ) (hz : |z| ≤ 256) (he : -133 ≤ e) (he' : e ≤ 119)
    (hprod : gv * b.val = z * (2:ℝ) ^ e) (hgb : |gv * b.val| ≤ (2:ℝ) ^ (120:ℤ)) :
    (K.norm w X i d).fin ∧ (K.norm w X i d).val = z * (2:ℝ) ^ e := by
  have hsz : Sz2 (normLens dq mq) (Fintype.card (HD mq)) := ⟨by simp [HD, mq], by simp [normLens, HD, dq, mq]⟩
  set ρ := rho (1 / 1000000) (X i) with hρ
  have hρpos : 0 < ρ := lt_of_lt_of_le hL hLρ
  set v := (X i d).val with hv
  have hU : 0 < U := lt_of_lt_of_le hρpos hρU
  -- v / rho lies between v / U and v / L
  have hAB : min (v / U) (v / L) ≤ v / ρ ∧ v / ρ ≤ max (v / U) (v / L) := by
    rcases le_total 0 v with h0 | h0
    · have h1 : v / U ≤ v / ρ := div_le_div_of_nonneg_left h0 hρpos hρU
      have h2 : v / ρ ≤ v / L := div_le_div_of_nonneg_left h0 hL hLρ
      exact ⟨(min_le_left _ _).trans h1, h2.trans (le_max_right _ _)⟩
    · have h1 : v / L ≤ v / ρ := by
        rw [div_le_div_iff₀ hL hρpos]; nlinarith
      have h2 : v / ρ ≤ v / U := by
        rw [div_le_div_iff₀ hρpos hU]; nlinarith
      exact ⟨(min_le_right _ _).trans h1, h2.trans (le_max_left _ _)⟩
  have hM : |v / ρ| ≤ |v| / L := by
    rw [abs_div, abs_of_pos hρpos]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hL hLρ
  have hne' : (2:ℝ) ^ (-126:ℤ) ≤ |v / ρ| := by
    rw [abs_div, abs_of_pos hρpos]
    exact hne.trans (div_le_div_of_nonneg_left (abs_nonneg _) hρpos hρU)
  have hr : (K.rms X i d).val = b.val :=
    rms_window hK X i d hsz hX hXb hne' hb hex (window_of_interval hAB.1 hAB.2 hM hw1 hw2)
  have hrf : (K.rms X i d).fin := by
    obtain ⟨t, -, ht⟩ := hK.rms_tight X i hsz hX hXb d hne'
    exact ht.fin
  have hm := hK.mul_ok (fun id : I × HD mq => w id.2) (fun id => K.rms X id.1 id.2) (i, d) hw.1 hrf (by
    show |(w d).val * (K.rms X i d).val| ≤ (2:ℝ) ^ (120:ℤ)
    rw [hw.2, hr]; exact hgb)
  have hm' : IsRound ((w d).val * (K.rms X i d).val) (K.norm w X i d) := hm
  rw [hw.2, hr, hprod] at hm'
  exact ⟨hm'.fin, hm'.of_int z e hz he he' rfl⟩

/-- **a zero raw entry stays 0** under the norm with any finite gain -/
theorem norm_zero_entryQ (hK : KR3 K) {I : Type} (X : I → HD mq → B16) (i : I) (d : HD mq) (w : HD mq → B16)
    (hX : ∀ d, (X i d).fin) (hXb : ∀ d, |(X i d).val| ≤ (2:ℝ) ^ (56:ℤ)) (h0 : (X i d).val = 0) (hw : (w d).fin)
    (_hwb : |(w d).val| ≤ 2 ^ 20) :
    (K.norm w X i d).fin ∧ (K.norm w X i d).val = 0 := by
  have hsz : Sz2 (normLens dq mq) (Fintype.card (HD mq)) := ⟨by simp [HD, mq], by simp [normLens, HD, dq, mq]⟩
  obtain ⟨t, ht, hr⟩ := hK.rms_ok X i hsz hX hXb d
  rw [h0, zero_div, abs_zero, mul_zero, sub_zero] at ht
  have ht0 : t = 0 := abs_nonpos_iff.mp ht
  rw [ht0] at hr
  have hr0 := hr.zero
  have hm := hK.mul_ok (fun id : I × HD mq => w id.2) (fun id => K.rms X id.1 id.2) (i, d) hw hr.fin (by
    show |(w d).val * (K.rms X i d).val| ≤ (2:ℝ) ^ (120:ℤ)
    rw [hr0, mul_zero, abs_zero]; positivity)
  have hm' : IsRound ((w d).val * (K.rms X i d).val) (K.norm w X i d) := hm
  rw [hr0, mul_zero] at hm'
  exact ⟨hm'.fin, hm'.zero⟩

/-! ## 5. The QK-normed queries at a MARK -/

theorem sum64 (a b : ℝ) :
    ∑ i : Fin mq, (if 42 ≤ i.val then a else if 37 ≤ i.val then b else 0) = 22 * a + 5 * b := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if 42 ≤ i then a else if 37 ≤ i then b else 0) 64]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
  ring

theorem sumHD (a b : ℝ) :
    ∑ d : HD mq, (if 42 ≤ d.2.val then a else if 37 ≤ d.2.val then b else 0) = 2 * (22 * a + 5 * b) := by
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_congr rfl fun (x : Fin 2) _ => sum64 a b]
  simp
  ring

theorem rN_sq (n : Nm) (d : HD mq) :
    rN n d ^ 2 = if 42 ≤ d.2.val then 1 else if 37 ≤ d.2.val then (21 / 16) ^ 2 else 0 := by
  unfold rN sgnB
  split_ifs <;> norm_num

theorem rE_sq (d : HD mq) : rE d ^ 2 = if 42 ≤ d.2.val then 0 else if 37 ≤ d.2.val then (21 / 16) ^ 2 else 0 := by
  unfold rE
  split_ifs <;> norm_num

theorem card_HD : (Fintype.card (HD mq) : ℝ) = 128 := by simp [HD, mq]

/-- the gain of layer 11's queries: 256 in every dimension -/
theorem qn_val (d : HD mq) : (A11.qn d).fin ∧ (A11.qn d).val = 256 := by
  show (bv (B.qn.getD (flatF d) 0)).fin ∧ (bv (B.qn.getD (flatF d) 0)).val = 256
  have hlt : flatF d < 128 := by
    obtain ⟨h, i⟩ := d; unfold flatF; have := h.isLt; have := i.isLt; simp only [mq] at *; omega
  rw [qn_eq, List.getD_eq_getElem _ _ (by simp; exact hlt), List.getElem_replicate]
  exact ⟨by decide, val_0x4380⟩

theorem lgap_3FB9 : lgap (bv 0x3FB9) = 2 ^ 126 := by decide
theorem lgap_BFB9 : lgap (bv 0xBFB9) = 2 ^ 126 := by decide
theorem lgap_3FF3 : lgap (bv 0x3FF3) = 2 ^ 126 := by decide
theorem lgap_4065 : lgap (bv 0x4065) = 2 ^ 127 := by decide

theorem val_bits (b : ℕ) (z : ℤ) (h : (bv b).ival = z) : (bv b).val = z * (2 : ℝ) ^ (-133 : ℤ) := by
  rw [show (bv b).val = ((bv b).ival : ℝ) * (2 : ℝ) ^ (-133 : ℤ) from rfl, h]

theorem val_3FB9 : (bv 0x3FB9).val = 185 / 128 := by
  rw [val_bits _ (185 * 2 ^ 126) (by decide)]; norm_num
theorem val_BFB9 : (bv 0xBFB9).val = -(185 / 128) := by
  rw [val_bits _ (-(185 * 2 ^ 126)) (by decide)]; norm_num
theorem val_3FF3 : (bv 0x3FF3).val = 243 / 128 := by
  rw [val_bits _ (243 * 2 ^ 126) (by decide)]; norm_num
theorem val_4065 : (bv 0x4065).val = 229 / 64 := by
  rw [val_bits _ (229 * 2 ^ 127) (by decide)]; norm_num
/-- the QK-normed query of head f at a MARK whose slot holds the name n: 370 times the signs of the code bits at the content
dimensions, 486 at the indicator dimensions, 0 elsewhere -/
noncomputable def qN (n : Nm) (d : HD mq) : ℝ :=
  if 42 ≤ d.2.val then 370 * sgnB (codeBitN n (d.2.val - 42)) else if 37 ≤ d.2.val then 486 else 0

/-- the QK-normed query of head f at a MARK whose slot is empty: 916 at the indicator dimensions, 0 elsewhere -/
noncomputable def qE (d : HD mq) : ℝ := if 42 ≤ d.2.val then 0 else if 37 ≤ d.2.val then 916 else 0

/-- **the QK-normed query at a MARK, named slot** -/
theorem qryN_named (hK : KR3 K) {T : ℕ} (x y : Fin T → Fin dq → B16) (p : Fin T) {pl : Option (TM.System1.Line Nm)}
    (hP : ParseRow pl (x p)) (hM : Mark10 (x p) (y p)) (f : Fin 14) (n : Nm)
    (hcode : ∀ b : Fin 22, at' (x p) (cCode f b) = sv (codeBit n b)) (d : HD mq) :
    (qryN K y (hF f, p) d).fin ∧ (qryN K y (hF f, p) d).val = qN n d := by
  have hraw := rawQ_named hK x y p hP hM f n hcode
  set X := rawQ K y with hXdef
  have hX : ∀ d, (X (hF f, p) d).fin := fun d => (hraw d).1
  have hXb : ∀ d, |(X (hF f, p) d).val| ≤ (2:ℝ) ^ (56:ℤ) := fun d => by
    rw [(hraw d).2]; unfold rN sgnB; split_ifs <;> norm_num
  have hsum : ∑ d, (X (hF f, p) d).val ^ 2 = 7837 / 128 := by
    rw [Finset.sum_congr rfl fun d _ => by rw [(hraw d).2, rN_sq], sumHD]; norm_num
  have heps : (0:ℝ) < 1 / 1000000 := by norm_num
  have hρ2 := rho_sq heps (X (hF f, p))
  rw [hsum, card_HD] at hρ2
  have hρpos := rho_pos heps (X (hF f, p))
  set ρ := rho (1 / 1000000) (X (hF f, p)) with hρ
  have hL : (1383233 / 2000000 : ℝ) ≤ ρ := by
    have h : (1383233 / 2000000 : ℝ) ^ 2 ≤ ρ ^ 2 := by rw [hρ2]; norm_num
    exact (pow_le_pow_iff_left₀ (by norm_num) hρpos.le two_ne_zero).1 h
  have hU : ρ ≤ 3458083 / 5000000 := by
    have h : ρ ^ 2 ≤ (3458083 / 5000000 : ℝ) ^ 2 := by rw [hρ2]; norm_num
    exact (pow_le_pow_iff_left₀ hρpos.le (by norm_num) two_ne_zero).1 h
  obtain ⟨h, i⟩ := d
  by_cases h42 : 42 ≤ i.val
  · have hv := (hraw (h, i)).2
    unfold rN at hv
    rw [if_pos h42] at hv
    cases hbit : codeBitN n (i.val - 42)
    · rw [hbit] at hv; unfold sgnB at hv; simp only [Bool.false_eq_true, if_false] at hv
      have r := norm_exact hK X (hF f, p) (h, i) A11.qn hX hXb (by norm_num) hL hU (b := bv 0xBFB9) (by decide) (by decide)
        (by rw [hv]; norm_num) (by rw [hv, val_BFB9, lgap_BFB9]; norm_num [min_def, max_def])
        (by rw [hv, val_BFB9, lgap_BFB9]; norm_num [min_def, max_def]) (qn_val (h, i)) (-185) 1 (by norm_num)
        (by norm_num) (by norm_num) (by rw [val_BFB9]; norm_num) (by rw [val_BFB9]; norm_num)
      refine ⟨r.1, ?_⟩
      show (K.norm A11.qn X (hF f, p) (h, i)).val = _
      rw [r.2]; unfold qN sgnB; rw [if_pos h42, hbit]; norm_num
    · rw [hbit] at hv; unfold sgnB at hv; simp only [if_true] at hv
      have r := norm_exact hK X (hF f, p) (h, i) A11.qn hX hXb (by norm_num) hL hU (b := bv 0x3FB9) (by decide) (by decide)
        (by rw [hv]; norm_num) (by rw [hv, val_3FB9, lgap_3FB9]; norm_num [min_def, max_def])
        (by rw [hv, val_3FB9, lgap_3FB9]; norm_num [min_def, max_def]) (qn_val (h, i)) 185 1 (by norm_num)
        (by norm_num) (by norm_num) (by rw [val_3FB9]; norm_num) (by rw [val_3FB9]; norm_num)
      refine ⟨r.1, ?_⟩
      show (K.norm A11.qn X (hF f, p) (h, i)).val = _
      rw [r.2]; unfold qN sgnB; rw [if_pos h42, hbit]; norm_num
  · by_cases h37 : 37 ≤ i.val
    · have hv := (hraw (h, i)).2
      unfold rN at hv
      rw [if_neg h42, if_pos h37] at hv
      have r := norm_exact hK X (hF f, p) (h, i) A11.qn hX hXb (by norm_num) hL hU (b := bv 0x3FF3) (by decide) (by decide)
        (by rw [hv]; norm_num) (by rw [hv, val_3FF3, lgap_3FF3]; norm_num [min_def, max_def])
        (by rw [hv, val_3FF3, lgap_3FF3]; norm_num [min_def, max_def]) (qn_val (h, i)) 243 1 (by norm_num)
        (by norm_num) (by norm_num) (by rw [val_3FF3]; norm_num) (by rw [val_3FF3]; norm_num)
      refine ⟨r.1, ?_⟩
      show (K.norm A11.qn X (hF f, p) (h, i)).val = _
      rw [r.2]; unfold qN; rw [if_neg h42, if_pos h37]; norm_num
    · have hv := (hraw (h, i)).2
      unfold rN at hv
      rw [if_neg h42, if_neg h37] at hv
      have r := norm_zero_entryQ hK X (hF f, p) (h, i) A11.qn hX hXb hv (qn_val (h, i)).1
        (by rw [(qn_val (h, i)).2]; norm_num)
      refine ⟨r.1, ?_⟩
      show (K.norm A11.qn X (hF f, p) (h, i)).val = _
      rw [r.2]; unfold qN; rw [if_neg h42, if_neg h37]

/-- **the QK-normed query at a MARK, empty slot** -/
theorem qryN_empty (hK : KR3 K) {T : ℕ} (x y : Fin T → Fin dq → B16) (p : Fin T) {pl : Option (TM.System1.Line Nm)}
    (hP : ParseRow pl (x p)) (hM : Mark10 (x p) (y p)) (f : Fin 14)
    (hcode : ∀ b : Fin 22, at' (x p) (cCode f b) = 0) (d : HD mq) :
    (qryN K y (hF f, p) d).fin ∧ (qryN K y (hF f, p) d).val = qE d := by
  have hraw := rawQ_empty hK x y p hP hM f hcode
  set X := rawQ K y with hXdef
  have hX : ∀ d, (X (hF f, p) d).fin := fun d => (hraw d).1
  have hXb : ∀ d, |(X (hF f, p) d).val| ≤ (2:ℝ) ^ (56:ℤ) := fun d => by
    rw [(hraw d).2]; unfold rE; split_ifs <;> norm_num
  have hsum : ∑ d, (X (hF f, p) d).val ^ 2 = 2205 / 128 := by
    rw [Finset.sum_congr rfl fun d _ => by rw [(hraw d).2, rE_sq], sumHD]; norm_num
  have heps : (0:ℝ) < 1 / 1000000 := by norm_num
  have hρ2 := rho_sq heps (X (hF f, p))
  rw [hsum, card_HD] at hρ2
  have hρpos := rho_pos heps (X (hF f, p))
  set ρ := rho (1 / 1000000) (X (hF f, p)) with hρ
  have hL : (1834281 / 5000000 : ℝ) ≤ ρ := by
    have h : (1834281 / 5000000 : ℝ) ^ 2 ≤ ρ ^ 2 := by rw [hρ2]; norm_num
    exact (pow_le_pow_iff_left₀ (by norm_num) hρpos.le two_ne_zero).1 h
  have hU : ρ ≤ 3668563 / 10000000 := by
    have h : ρ ^ 2 ≤ (3668563 / 10000000 : ℝ) ^ 2 := by rw [hρ2]; norm_num
    exact (pow_le_pow_iff_left₀ hρpos.le (by norm_num) two_ne_zero).1 h
  obtain ⟨h, i⟩ := d
  by_cases h37 : 37 ≤ i.val ∧ i.val < 42
  · have hv := (hraw (h, i)).2
    unfold rE at hv
    rw [if_neg (show ¬ 42 ≤ i.val by omega), if_pos h37.1] at hv
    have r := norm_exact hK X (hF f, p) (h, i) A11.qn hX hXb (by norm_num) hL hU (b := bv 0x4065) (by decide) (by decide)
      (by rw [hv]; norm_num) (by rw [hv, val_4065, lgap_4065]; norm_num [min_def, max_def])
      (by rw [hv, val_4065, lgap_4065]; norm_num [min_def, max_def]) (qn_val (h, i)) 229 2 (by norm_num)
      (by norm_num) (by norm_num) (by rw [val_4065]; norm_num) (by rw [val_4065]; norm_num)
    refine ⟨r.1, ?_⟩
    show (K.norm A11.qn X (hF f, p) (h, i)).val = _
    rw [r.2]; unfold qE; rw [if_neg (show ¬ 42 ≤ i.val by omega), if_pos h37.1]; norm_num
  · have hv := (hraw (h, i)).2
    have hz : rE (h, i) = 0 := by
      unfold rE
      by_cases a : 42 ≤ i.val
      · simp [a]
      · have b : ¬ 37 ≤ i.val := fun b => h37 ⟨b, by omega⟩
        simp [a, b]
    rw [hz] at hv
    have r := norm_zero_entryQ hK X (hF f, p) (h, i) A11.qn hX hXb hv (qn_val (h, i)).1
      (by rw [(qn_val (h, i)).2]; norm_num)
    refine ⟨r.1, ?_⟩
    show (K.norm A11.qn X (hF f, p) (h, i)).val = _
    rw [r.2]; unfold qE
    by_cases a : 42 ≤ i.val
    · simp [a]
    · have b : ¬ 37 ≤ i.val := fun b => h37 ⟨b, by omega⟩
      simp [a, b]

end TM.Look.L11
