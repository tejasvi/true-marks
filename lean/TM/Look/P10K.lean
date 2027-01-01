/-
TM.Look.P10K: the keys of layer 10's head group 0 are exactly -1 after QK-norm at every position a head of layer 10 can see:
* the key rows (R1.KeyRows4A with the veto exponent -3 in place of -4): every row of group 0 is 2^-3 v40 + (-1/2 at column 1);
* at an ordinary row (the veto condition of v40 with a margin of at least 228): R1.Keys4A.key_ord4 (`key_ord10`);
* at a row whose normalised entries are x at column 1 and 0 on the support of v40, with x * (-1/2) a bf16 number b <= -1/2
  (a MARK after the parse: 16, b = -8; YES and GIVEN: 9/8, b = -9/16): the raw key is the single product b, and a constant row
  of entries b <= -1/2 normalises to exactly -1 (`rms_constH`, the joint paper's rms_const for b <= -1/2 in place of b <= -1)
  (`key_one10`).
-/
import TM.Look.P10
import R1.Keys4A
import R1.KeyRows4A
import M3.DesThm
import M3.HeadAGen

set_option maxRecDepth 100000

open scoped BigOperators
open B16 NetSem

namespace TM.Look.P10K

open NetSem NetSem2 NetSem2.M3 Cert M6att R1

/-! ## 1. The key rows -/

theorem chk_krows : TM.Look.Data.L10.k.all (fun r => r.vexp == some (-3) && r.rest == [(1, 48896)]) = true := by decide +kernel
theorem chk_kidx : (List.range 128).all (fun i => (TM.Look.Data.L10.k.find? (fun r => r.i == i)).isSome) = true := by decide +kernel
theorem chk_kenc : (List.range 2560).all (fun c => encOk (vInt vq40 c) (-3)) = true := by decide +kernel
theorem chk_v1 : fld vq40 1 % 32768 = 0 := by decide
theorem chk_kn : (List.range 128).all (fun i => TM.Look.Data.L10.kn.getD i 0 == 16256) = true := by decide +kernel
theorem chk_vsum : decide (vSum vq40 12 ≤ 2 ^ 24) = true := by decide +kernel

theorem V0 : ∑ c : Fin 2560, |vecV vq40 2560 c| ≤ 2 ^ 24 := by
  have h := sum_abs_vInt_le vq40 12 2560 (by norm_num)
  have h2 : (vSum vq40 12 : ℝ) ≤ 2 ^ 24 := by exact_mod_cast (of_decide_eq_true chk_vsum)
  have e : ∀ c : Fin 2560, vecV vq40 2560 c = (vInt vq40 c : ℝ) := fun c => by unfold vecV; rw [vdec_eq_vInt]
  simp only [e]; linarith

/-- the entry of a key row of layer 10 -/
theorem key_entry3 {rows : List RowSpec} {vq : Nat}
    (hrow : rows.all (fun r => r.vexp == some (-3) && r.rest == [(1, 48896)]) = true) {n : ℕ}
    (hidx : (List.range n).all (fun i => (rows.find? (fun r => r.i == i)).isSome) = true) (i : ℕ) (hi : i < n) (c : ℕ) :
    bentry rows vq i c = (if fld vq c % 32768 = 0 then bv (if c = 1 then 48896 else 0) else bv (encode (vInt vq c) (-3))) := by
  have hs := all_range hidx i hi
  cases hf : rows.find? (fun r => r.i == i) with
  | none => rw [hf] at hs; exact absurd hs (by decide)
  | some r =>
    have hmem : r ∈ rows := List.mem_of_find?_eq_some hf
    have hr := List.all_eq_true.mp hrow r hmem
    simp only [Bool.and_eq_true, beq_iff_eq] at hr
    obtain ⟨hv, hre⟩ := hr
    have hra : restAt [(1, 48896)] c = if c = 1 then 48896 else 0 := by
      by_cases h : c = 1
      · subst h; rfl
      · rw [if_neg h]; simp only [restAt]; rw [if_neg (fun e => h e.symm)]
    unfold bentry entryBits
    rw [hf]
    simp only [hv, hre]
    rw [hra]
    split_ifs
    all_goals rfl

/-- every entry of a key row of layer 10 is 2^-3 v_c + [c = 1] (-1/2), the same in every listed row -/
theorem key_rows3 {rows : List RowSpec} {vq : Nat}
    (hrow : rows.all (fun r => r.vexp == some (-3) && r.rest == [(1, 48896)]) = true) {n : ℕ}
    (hidx : (List.range n).all (fun i => (rows.find? (fun r => r.i == i)).isSome) = true)
    (henc : (List.range 2560).all (fun c => encOk (vInt vq c) (-3)) = true) (hv1 : fld vq 1 % 32768 = 0)
    (i : ℕ) (hi : i < n) (h0 : 0 < n) (c : Fin 2560) :
    bentry rows vq i c = bentry rows vq 0 c ∧ (bentry rows vq i c).fin ∧
      (bentry rows vq i c).val = (2:ℝ) ^ (-3:ℤ) * vecV vq 2560 c + (if c.val = 1 then -(1 / 2) else 0) := by
  refine ⟨by rw [key_entry3 hrow hidx i hi, key_entry3 hrow hidx 0 h0], ?_⟩
  rw [key_entry3 hrow hidx i hi]
  by_cases h0' : fld vq c.val % 32768 = 0
  · rw [if_pos h0']
    have hvi : vInt vq c.val = 0 := by unfold vInt; rw [h0']; simp
    have hvv : vecV vq 2560 c = 0 := by unfold vecV; rw [vdec_eq_vInt, hvi]; simp
    rw [hvv, mul_zero, zero_add]
    by_cases hc : c.val = 1
    · rw [if_pos hc, if_pos hc]; exact bv_mhalf
    · rw [if_neg hc, if_neg hc, bv_zero]; exact ⟨by decide, NetSem2.val_zero16⟩
  · rw [if_neg h0']
    have hc : c.val ≠ 1 := fun h => h0' (by rw [h]; exact hv1)
    rw [if_neg hc, add_zero]
    have he := all_range henc c.val c.isLt
    obtain ⟨hfin, hval⟩ := encode_val (vInt vq c.val) (-3) he
    rw [encB_eq_bv] at hfin hval
    refine ⟨hfin, ?_⟩
    rw [hval]
    unfold vecV; rw [vdec_eq_vInt]; ring

theorem A_kn (f : HD 64) : TM.Look.A10.kn f = bv 16256 := by
  show bv (TM.Look.Data.L10.kn.getD (flatF f) 0) = bv 16256
  have h := all_range chk_kn (flatF f) (flatF_lt f)
  simp only [beq_iff_eq] at h
  rw [h]

theorem A_n1 (c : Fin 2560) : TM.Look.A10.n1 c = bv 16256 := rfl

theorem flatQ_lt128 (f : HD 64) : flatQ ((0 : Fin 8), f) < 128 := by
  show 0 * (2 * 64) + f.1.val * 64 + f.2.val < 128
  have := f.1.isLt; have := f.2.isLt; omega

/-- the anchor column 1 -/
def ca1 : Fin 2560 := ⟨1, by norm_num⟩

/-- **every key row of group 0 equals the first** -/
theorem A_keq (f : HD 64) (c : Fin 2560) : TM.Look.A10.k ((0 : Fin 8), f) c = TM.Look.A10.k (0, (0, 0)) c := by
  show bentry TM.Look.Data.L10.k vq40 (flatQ ((0 : Fin 8), f)) c =
    bentry TM.Look.Data.L10.k vq40 (flatQ ((0 : Fin 8), ((0 : Fin 2), (0 : Fin 64)))) c
  have h0 : flatQ ((0 : Fin 8), ((0 : Fin 2), (0 : Fin 64))) = 0 := rfl
  rw [h0]
  exact (key_rows3 chk_krows chk_kidx chk_kenc chk_v1 (flatQ ((0 : Fin 8), f)) (flatQ_lt128 f) (by norm_num) c).1

/-- **the key row**: 2^-3 v40_c, and -1/2 at the anchor column 1 -/
theorem A_kv (c : Fin 2560) : (TM.Look.A10.k (0, (0, 0)) c).fin ∧
    (TM.Look.A10.k (0, (0, 0)) c).val = (2:ℝ) ^ (-3:ℤ) * vecV vq40 2560 c + (if c = ca1 then -(1 / 2) else 0) := by
  show (bentry TM.Look.Data.L10.k vq40 (flatQ ((0 : Fin 8), ((0 : Fin 2), (0 : Fin 64)))) c).fin ∧
    (bentry TM.Look.Data.L10.k vq40 (flatQ ((0 : Fin 8), ((0 : Fin 2), (0 : Fin 64)))) c).val = _
  have h0 : flatQ ((0 : Fin 8), ((0 : Fin 2), (0 : Fin 64))) = 0 := rfl
  rw [h0]
  obtain ⟨-, h1, h2⟩ := key_rows3 chk_krows chk_kidx chk_kenc chk_v1 0 (by norm_num) (by norm_num) c
  refine ⟨h1, ?_⟩
  rw [h2]
  have e : (c = ca1) ↔ c.val = 1 := by simp [ca1, Fin.ext_iff]
  by_cases hc : c.val = 1
  · rw [if_pos hc, if_pos (e.mpr hc)]
  · rw [if_neg hc, if_neg (fun h => hc (e.mp h))]

/-! ## 2. Keys -/

variable {K : Kernel} {eps base : ℝ} {Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}

/-- **every key entry of an ordinary row is exactly -1** (layer 10, group 0) -/
theorem key_ord10 (hK : K.Ok3 eps base 64 Tmax Pmax Ws Ns) (heps0 : 0 < eps) (heps1 : eps ≤ 1 / 10 ^ 5)
    (hE : K.EqRowsW Ws Tmax) (hd : Sz2 Ns 2560) (hm : Sz2 Ns 128) (hsk : Sh2 Ws (Fin 8 × HD 64) (Fin 2560))
    {T : ℕ} (hT : T ≤ Tmax) (x : Fin T → Fin 2560 → B16) (j : Fin T)
    (hxf : ∀ c, (x j c).fin ∧ |(x j c).val| ≤ 2 ^ 20) {Kv : ℝ} (hKv : 228 ≤ Kv)
    (hveto : ∑ c, vecV vq40 2560 c * (x j c).val + (∑ c, |vecV vq40 2560 c * (x j c).val|) / 100 ≤ -Kv * rho eps (x j))
    (f : HD 64) :
    (K.norm TM.Look.A10.kn (fun (i : Fin 8 × Fin T) f => K.lin TM.Look.A10.k (K.norm TM.Look.A10.n1 x) i.2 (i.1, f))
      ((0 : Fin 8), j) f).fin ∧
    (K.norm TM.Look.A10.kn (fun (i : Fin 8 × Fin T) f => K.lin TM.Look.A10.k (K.norm TM.Look.A10.n1 x) i.2 (i.1, f))
      ((0 : Fin 8), j) f).val = -1 :=
  key_ord4 hK heps0 heps1 hE hd hm hsk hT TM.Look.A10 A_n1 A_kn 0 A_keq (s := (2:ℝ) ^ (-3:ℤ)) (w := -(1 / 2))
    (by positivity) (by norm_num [zpow_neg]) (by norm_num) ca1 A_kv V0 x j hxf
    (by
      have : (2:ℝ) ^ (-3:ℤ) = 1 / 8 := by norm_num [zpow_neg]
      rw [this]; norm_num; linarith)
    hveto f

/-- a constant row of entries at most -1/2 normalises to exactly -1 (the joint paper's rms_const, for -1/2 in place of -1) -/
theorem rms_constH (hK : K.Ok3 eps base 64 Tmax Pmax Ws Ns) (heps0 : 0 < eps) (heps1 : eps ≤ 1 / 10 ^ 5) {I κ : Type}
    [Fintype κ] (hsz : Sz2 Ns (Fintype.card κ)) (hcard0 : 0 < Fintype.card κ) (Y : I → κ → B16) (i : I) (c0 : κ)
    (hc : ∀ c, Y i c = Y i c0) (hfin : (Y i c0).fin) (hneg : (Y i c0).val ≤ -(1 / 2)) (hbig : |(Y i c0).val| ≤ 2 ^ 56)
    (c : κ) : (K.rms Y i c).fin ∧ (K.rms Y i c).val = -1 := by
  set a := (Y i c0).val with ha
  have hYc : ∀ c, (Y i c).val = a := fun c => by rw [hc c]
  have hfin' : ∀ c, (Y i c).fin := fun c => by rw [hc c]; exact hfin
  have hbig' : ∀ c, |(Y i c).val| ≤ (2:ℝ) ^ (56:ℤ) := fun c => by rw [hYc c]; exact hbig.trans (by norm_num)
  have hc0 : (Fintype.card κ : ℝ) ≠ 0 := by exact_mod_cast hcard0.ne'
  have hsum : (∑ c, (Y i c).val ^ 2) / Fintype.card κ = a ^ 2 := by
    rw [Finset.sum_congr rfl (fun c _ => show (Y i c).val ^ 2 = a ^ 2 by rw [hYc c]), Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_div_cancel_left₀ _ hc0]
  have hrho : rho eps (Y i) = Real.sqrt (a ^ 2 + eps) := by unfold rho; rw [hsum]
  have hpos : 0 < a ^ 2 + eps := by positivity
  have hsq : Real.sqrt (a ^ 2 + eps) ^ 2 = a ^ 2 + eps := Real.sq_sqrt hpos.le
  have hsqpos : 0 < Real.sqrt (a ^ 2 + eps) := Real.sqrt_pos.mpr hpos
  set s0 := a / Real.sqrt (a ^ 2 + eps) with hs0
  have ha1 : 1 / 4 ≤ a ^ 2 := by nlinarith
  have hs0neg : s0 < 0 := div_neg_of_neg_of_pos (by linarith) hsqpos
  have hs0sq : s0 ^ 2 = a ^ 2 / (a ^ 2 + eps) := by rw [hs0, div_pow, hsq]
  have hs0ge : -1 ≤ s0 := by
    have : s0 ^ 2 ≤ 1 := by rw [hs0sq, div_le_one hpos]; linarith
    nlinarith
  have hclose : |s0 + 1| ≤ 4 * eps := by
    have h1 : (1 + s0) * (1 - s0) = eps / (a ^ 2 + eps) := by
      have : (1 + s0) * (1 - s0) = 1 - s0 ^ 2 := by ring
      rw [this, hs0sq]; field_simp; ring
    have h2 : eps / (a ^ 2 + eps) ≤ 4 * eps := by
      rw [div_le_iff₀ hpos]; nlinarith
    have h3 : 0 ≤ 1 + s0 := by linarith
    rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ s0 + 1)]
    nlinarith
  have hnormal : (2:ℝ) ^ (-126:ℤ) ≤ |(Y i c).val / rho eps (Y i)| := by
    rw [hYc c, hrho, ← hs0, abs_of_neg hs0neg]
    have h126 : (2:ℝ) ^ (-126:ℤ) ≤ 1 / 2 := by norm_num [zpow_neg]
    have hc2 : s0 + 1 ≤ 4 * eps := (abs_le.mp hclose).2
    have hs1 : (1:ℝ) / 2 ≤ -s0 := by linarith
    exact h126.trans hs1
  obtain ⟨t, ht, hr⟩ := hK.rms_tight Y i hsz hfin' hbig' c hnormal
  rw [hYc c, hrho, ← hs0] at ht
  have hts : |t - s0| ≤ (2:ℝ) ^ (-16:ℤ) := by
    have : |s0| ≤ 1 := by rw [abs_of_neg hs0neg]; linarith
    have h16 : (0:ℝ) ≤ (2:ℝ) ^ (-16:ℤ) := by positivity
    calc |t - s0| ≤ (2:ℝ) ^ (-16:ℤ) * |s0| := ht
      _ ≤ (2:ℝ) ^ (-16:ℤ) * 1 := mul_le_mul_of_nonneg_left this h16
      _ = (2:ℝ) ^ (-16:ℤ) := mul_one _
  obtain ⟨hbf, hbv, hbex, hbl⟩ := bv_m1
  refine ⟨hr.fin, ?_⟩
  have hk := round_known hbf hbex hr (by
    rw [hbv, hbl]
    have e : |t - -1| ≤ |t - s0| + |s0 + 1| := by
      have : t - -1 = (t - s0) + (s0 + 1) := by ring
      rw [this]; exact abs_add_le _ _
    have h16 : (2:ℝ) ^ (-16:ℤ) = 1 / 65536 := by norm_num [zpow_neg]
    have h133 : ((2 ^ 125 : ℤ) : ℝ) * (2:ℝ) ^ (-133:ℤ) = 1 / 256 := by
      norm_num [zpow_neg]
    rw [h133]
    rw [h16] at hts
    have : eps ≤ 1 / 10 ^ 5 := heps1
    linarith)
  rw [hk, hbv]

/-- every key entry is exactly -1 at a position whose raw keys (all equal, EqRowsW) are finite, at most -1/2 and at most 2^56
(R1.Key4A.key_eq4 with `rms_constH`) -/
theorem key_eqH (hK : K.Ok3 eps base 64 Tmax Pmax Ws Ns) (heps0 : 0 < eps) (heps1 : eps ≤ 1 / 10 ^ 5) (hE : K.EqRowsW Ws Tmax)
    (hm : Sz2 Ns 128) (hsk : Sh2 Ws (Fin 8 × HD 64) (Fin 2560)) {T : ℕ} (hT : T ≤ Tmax)
    (A : Layer 2560 32 8 64 9728) (hkn : ∀ f, A.kn f = bv 16256) (g : Fin 8)
    (hkeq : ∀ f c, A.k (g, f) c = A.k (0, (0, 0)) c) (a : Fin T → Fin 2560 → B16) (j : Fin T)
    (r1 : (K.lin A.k a j (0, (0, 0))).fin) (r2 : (K.lin A.k a j (0, (0, 0))).val ≤ -(1 / 2))
    (r3 : |(K.lin A.k a j (0, (0, 0))).val| ≤ 2 ^ 56) (f : HD 64) :
    (K.norm A.kn (fun (i : Fin 8 × Fin T) f => K.lin A.k a i.2 (i.1, f)) (g, j) f).fin ∧
    (K.norm A.kn (fun (i : Fin 8 × Fin T) f => K.lin A.k a i.2 (i.1, f)) (g, j) f).val = -1 := by
  set Y : Fin 8 × Fin T → HD 64 → B16 := fun (i : Fin 8 × Fin T) f => K.lin A.k a i.2 (i.1, f) with hY
  have heq : ∀ f', Y (g, j) f' = K.lin A.k a j (0, (0, 0)) := by
    intro f'
    exact hE A.k a j (g, f') (0, (0, 0)) hsk hT (funext fun c => hkeq f' c)
  have hcard128 : Sz2 Ns (Fintype.card (HD 64)) := by
    have : Fintype.card (HD 64) = 128 := by simp [HD]
    rw [this]; exact hm
  have hc : ∀ f', Y (g, j) f' = Y (g, j) (0, 0) := fun f' => by rw [heq f', heq (0, 0)]
  have hY0 : Y (g, j) (0, 0) = K.lin A.k a j (0, (0, 0)) := heq (0, 0)
  have hrms := rms_constH hK heps0 heps1 hcard128 (by simp [HD]) Y (g, j) (0, 0) hc (by rw [hY0]; exact r1)
    (by rw [hY0]; exact r2) (by rw [hY0]; exact r3) f
  obtain ⟨hbf, hbv, -, -⟩ := bv_m1
  have hw : (A.kn f).fin ∧ (A.kn f).val = 1 := by rw [hkn]; exact bv_one
  have := norm_one_exact hK A.kn Y (g, j) f hw hbf (by rw [hbv]; exact hrms) (by rw [hbv]; norm_num)
  rw [hbv] at this
  exact this

/-- **every key entry is exactly -1** at a row whose normalised entries are x at column 1 and 0 on the support of v40, with
-x/2 the bf16 number b <= -1/2 (a MARK after the parse: x = 16, b = -8; YES and GIVEN: x = 9/8, b = -9/16) -/
theorem key_one10 (hK : K.Ok3 eps base 64 Tmax Pmax Ws Ns) (heps0 : 0 < eps) (heps1 : eps ≤ 1 / 10 ^ 5)
    (hE : K.EqRowsW Ws Tmax) (hm : Sz2 Ns 128) (hsk : Sh2 Ws (Fin 8 × HD 64) (Fin 2560)) {T : ℕ} (hT : T ≤ Tmax)
    (x : Fin T → Fin 2560 → B16) (j : Fin T) (haf : ∀ c, (K.norm TM.Look.A10.n1 x j c).fin)
    (hav : ∀ c : Fin 2560, fld vq40 c.val % 32768 ≠ 0 → (K.norm TM.Look.A10.n1 x j c).val = 0)
    {b : B16} (hb : b.fin) (hb8 : 8 ≤ b.ex) (hb200 : b.ex ≤ 200)
    (hprod : -(1 / 2) * (K.norm TM.Look.A10.n1 x j ca1).val = b.val) (hbneg : b.val ≤ -(1 / 2)) (hbbig : |b.val| ≤ 2 ^ 56)
    (hn1 : Nrm (K.norm TM.Look.A10.n1 x j ca1)) (f : HD 64) :
    (K.norm TM.Look.A10.kn (fun (i : Fin 8 × Fin T) f => K.lin TM.Look.A10.k (K.norm TM.Look.A10.n1 x) i.2 (i.1, f))
      ((0 : Fin 8), j) f).fin ∧
    (K.norm TM.Look.A10.kn (fun (i : Fin 8 × Fin T) f => K.lin TM.Look.A10.k (K.norm TM.Look.A10.n1 x) i.2 (i.1, f))
      ((0 : Fin 8), j) f).val = -1 := by
  have hkf : ∀ c, (TM.Look.A10.k (0, (0, 0)) c).fin := fun c => (A_kv c).1
  have hv1 : vecV vq40 2560 ca1 = 0 := by
    unfold vecV; rw [vdec_eq_vInt]
    unfold vInt; rw [show (ca1 : Fin 2560).val = 1 from rfl, chk_v1]; simp
  have hk1 : (TM.Look.A10.k (0, (0, 0)) ca1).val = -(1 / 2) := by
    rw [(A_kv ca1).2, if_pos rfl, hv1, mul_zero, zero_add]
  have hz : ∀ c, c ≠ ca1 → (TM.Look.A10.k (0, (0, 0)) c).val * (K.norm TM.Look.A10.n1 x j c).val = 0 := by
    intro c hc
    by_cases h0 : fld vq40 c.val % 32768 = 0
    · have hvc : vecV vq40 2560 c = 0 := by
        unfold vecV; rw [vdec_eq_vInt]; unfold vInt; rw [h0]; simp
      rw [(A_kv c).2, if_neg hc, hvc, mul_zero, add_zero, zero_mul]
    · rw [hav c h0, mul_zero]
  have hprod' : (TM.Look.A10.k (0, (0, 0)) ca1).val * (K.norm TM.Look.A10.n1 x j ca1).val = b.val := by rw [hk1]; exact hprod
  have hnrm : Nrm (TM.Look.A10.k (0, (0, 0)) ca1) ∧ Nrm (K.norm TM.Look.A10.n1 x j ca1) := by
    refine ⟨Or.inr ?_, hn1⟩
    rw [hk1]; norm_num [zpow_neg]
  obtain ⟨r1, r2⟩ := raw_key_one4 hK hsk TM.Look.A10 (K.norm TM.Look.A10.n1 x) j (0, (0, 0)) hkf haf ca1 hz hb hb8 hb200
    hprod' hnrm
  exact key_eqH hK heps0 heps1 hE hm hsk hT TM.Look.A10 A_kn 0 A_keq (K.norm TM.Look.A10.n1 x) j r1 (by rw [r2]; exact hbneg)
    (by rw [r2]; exact hbbig) f

end TM.Look.P10K
