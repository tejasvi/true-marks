/-
TM.Look.P10Q: the query of layer 10's head 0 (the distance-1 copy head) at a MARK and at a YES or GIVEN row.
Layer 10's query rows of head 0 read column 17 with the weights qw of the reading library's head 0 (R1.Q4B, the verified
compiler's 4B read layer) and column 966 with 8 qw.  At a MARK the normalised row holds 16 at column 17 and 0 at column 966 (a
veto column); at YES and GIVEN it holds 0 at column 17 and 2 at column 966 (TM.Look.P10Y).  Either way every raw query is one
product, exactly the library's raw query qraw = 16 qw, and the query after QK-norm (qn = 1024) has the bits R1.H4B.H0.qy, the
query of the distance-1 profile certificate R1.H4B.H0.nums (`query10`).  The data qraw, qhat, Rq and qnL are those of R1.Q4B
for head 0, with their kernel checks repeated here.
-/
import TM.Look.P10
import R1.H4B.H0
import M3.DesThm
import M3.HeadAGen
import NetSem2.Bounds2

set_option maxRecDepth 100000

open scoped BigOperators
open B16 NetSem NetSem2

namespace TM.Look.P10Q

open Cert NetSem2.M3

variable {K : Kernel} {eps base : ℝ} {Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}

/-- the raw queries of head 0 (R1.Q4B.qraw[0]) -/
def qraw0 : List ℕ := [49792, 49353, 49292, 49162, 49211, 49179, 49008, 49052, 48898, 49080, 48710, 49037, 49060, 49074, 49035, 48901, 49044, 49048, 49022, 48950, 48804, 43687, 10804, 32768, 48430, 10937, 32768, 43563, 48892, 10893, 43805, 32768, 49008, 48315, 32768, 32768, 32768, 32768, 32768, 32768, 32768, 32768, 32768, 32768, 32768, 32768, 32768, 32768, 32768, 32768, 32768, 32768, 32768, 32768, 32768, 32768, 32768, 32768, 32768, 32768, 32768, 32768, 32768, 32768, 16740, 16156, 49058, 49032, 48892, 49128, 48735, 48882, 48903, 48943, 48587, 49069, 48953, 49131, 48949, 48952, 49077, 49111, 49037, 49027, 48815, 43683, 10801, 32768, 48513, 10936, 32768, 43562, 49181, 10893, 43804, 32768, 49302, 48618, 32768, 32768, 32768, 32768, 32768, 32768, 32768, 32768, 32768, 32768, 32768, 32768, 32768, 32768, 32768, 32768, 32768, 32768, 32768, 32768, 32768, 32768, 32768, 32768, 32768, 32768, 32768, 32768, 32768, 32768]

/-- the normed queries (R1.Q4B.qhat[0]) -/
def qhat0 : List ℕ := [49454, 49032, 48958, 48827, 48894, 48850, 48675, 48724, 48561, 48762, 48390, 48703, 48735, 48754, 48701, 48565, 48713, 48718, 48684, 48631, 48479, 43363, 10484, 0, 48108, 10619, 0, 43240, 48555, 10559, 43477, 0, 48675, 47998, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16411, 15828, 48732, 48697, 48555, 48798, 48407, 48548, 48567, 48622, 48266, 48747, 48635, 48800, 48630, 48634, 48758, 48786, 48703, 48690, 48494, 43357, 10480, 0, 48175, 10618, 0, 43239, 48853, 10559, 43476, 0, 48972, 48287, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- their scale bracket (R1.Q4B.Rq[0]) -/
def Rq0 : ℤ := 6477687809199

/-- the qn weights (1024) -/
def qnL : List ℕ := [17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536, 17536]

theorem chk_qhat0 : chkNorm1 qraw0 qhat0 Rq0 = true := by decide +kernel

theorem chk_qy0 : chkKey1 qnL qhat0 R1.H4B.H0.qy = true := by decide +kernel

theorem chk_qn : TM.Look.Data.L10.qn = qnL := by decide

/-- layer 10's query rows: no veto part, entries at the columns 17 and 966 only -/
theorem chk_qrows : TM.Look.Data.L10.q.all (fun r => r.vexp.isNone && r.rest.all (fun e => e.1 == 17 || e.1 == 966)) = true := by
  decide +kernel

/-- head 0's raw queries: 16 times the weight at column 17 and 2 times the weight at column 966 are both qraw -/
theorem chk_qraw : (List.range 128).all (fun f =>
    finB (entryBits TM.Look.Data.L10.q vq40 f 17) && finB (entryBits TM.Look.Data.L10.q vq40 f 966) && finB (qraw0.getD f 0) &&
    decide (iv (entryBits TM.Look.Data.L10.q vq40 f 17) * iv 16768 = iv (qraw0.getD f 0) * 2 ^ 133) &&
    decide (iv (entryBits TM.Look.Data.L10.q vq40 f 966) * iv 16384 = iv (qraw0.getD f 0) * 2 ^ 133) &&
    (decide (iv (qraw0.getD f 0) = 0) || (decide (8 ≤ exB (qraw0.getD f 0)) &&
      decide (1 ≤ exB (entryBits TM.Look.Data.L10.q vq40 f 17)) && decide (1 ≤ exB (entryBits TM.Look.Data.L10.q vq40 f 966))))) = true := by
  decide +kernel

theorem v16384 : (bv 16384).val = 2 := by
  rw [val_iv, show iv 16384 = 2 ^ 134 by decide]; norm_num [zpow_neg]

theorem v16768' : (bv 16768).val = 16 := by
  rw [val_iv, show iv 16768 = 2 ^ 137 by decide]; norm_num [zpow_neg]

theorem des_lin4 (hK : K.Ok3 eps base 64 Tmax Pmax Ws Ns) {T : ℕ} {ι : Type} [Fintype ι] (W : ι → Fin 2560 → B16)
    (a : Fin T → Fin 2560 → B16) (p : Fin T) (i : ι) (hs : Sh2 Ws ι (Fin 2560)) (hW : ∀ c, (W i c).fin)
    (hWb : ∑ c, |(W i c).val| ≤ 2 ^ 14) (ha : ∀ c, (a p c).fin ∧ |(a p c).val| ≤ 2 * 2560) (c0 : Fin 2560)
    (hz : ∀ c, c ≠ c0 → (W i c).val * (a p c).val = 0) (r : Nat) (hr : (W i c0).val * (a p c0).val = (bv r).val) (hrf : finB r = true)
    (hr8 : iv r = 0 ∨ (8 ≤ exB r ∧ Nrm (W i c0) ∧ Nrm (a p c0))) :
    (K.lin W a p i).fin ∧ (K.lin W a p i).val = (bv r).val := by
  have hbig : ∑ c, |(W i c).val * (a p c).val| ≤ (2:ℝ) ^ (120:ℤ) := by
    have h1 : ∑ c, |(W i c).val * (a p c).val| ≤ (∑ c, |(W i c).val|) * (2 * 2560) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun c _ => ?_
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (ha c).2 (abs_nonneg _)
    have h2 : (∑ c, |(W i c).val|) * (2 * 2560) ≤ 2 ^ 14 * (2 * 2560) := mul_le_mul_of_nonneg_right hWb (by norm_num)
    have h3 : (2:ℝ) ^ 14 * (2 * 2560) ≤ (2:ℝ) ^ (120:ℤ) := by norm_num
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

theorem q_entry (f : HD 64) (c : Fin 2560) :
    TM.Look.A10.q ((0 : Fin 32), f) c = bv (entryBits TM.Look.Data.L10.q vq40 (flatF f) c.val) := by
  show bv (entryBits TM.Look.Data.L10.q vq40 (flatQ ((0 : Fin 32), f)) c.val) = _
  rw [flatQ_eq']; simp

theorem q_zero (i c : ℕ) (h17 : c ≠ 17) (h966 : c ≠ 966) : entryBits TM.Look.Data.L10.q vq40 i c = 0 := by
  cases hf : TM.Look.Data.L10.q.find? (fun r => r.i == i) with
  | none => simp [entryBits, hf]
  | some r =>
    have hmem := List.mem_of_find?_eq_some hf
    have hr := List.all_eq_true.mp chk_qrows r hmem
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hr
    obtain ⟨hv, hre⟩ := hr
    simp only [entryBits, hf, hv]
    refine restAt_zero r.rest c (fun e he => ?_)
    rcases hre e he with h | h
    · rw [h]; omega
    · rw [h]; omega

set_option maxHeartbeats 4000000 in
/-- **the query of layer 10's head 0** at a row whose normalised entries are 16 at column 17 and 0 at column 966 (a MARK), or 0
and 2 (YES, GIVEN): the bits of the distance-1 certificate's query R1.H4B.H0.qy -/
theorem query10 (hK : K.Ok3 eps 1000000 64 Tmax Pmax Ws Ns) (heps : eps = ((1:ℕ):ℝ) / ((1000000:ℕ):ℝ))
    (hm : Sz2 Ns 128) (hsq : Sh2 Ws (Fin 32 × HD 64) (Fin 2560))
    (hqf : ∀ i c, (TM.Look.A10.q i c).fin) (hqb : ∀ i, ∑ c, |(TM.Look.A10.q i c).val| ≤ 2 ^ 14)
    {T : ℕ} (x : Fin T → Fin 2560 → B16) (p : Fin T)
    (hab : ∀ c, (K.norm TM.Look.A10.n1 x p c).fin ∧ |(K.norm TM.Look.A10.n1 x p c).val| ≤ 2 * 2560)
    (hmode : ((K.norm TM.Look.A10.n1 x p 17).val = 16 ∧ (K.norm TM.Look.A10.n1 x p 966).val = 0) ∨
      ((K.norm TM.Look.A10.n1 x p 17).val = 0 ∧ (K.norm TM.Look.A10.n1 x p 966).val = 2)) (f : HD 64) :
    (K.norm TM.Look.A10.qn (fun (i : Fin 32 × Fin T) f => K.lin TM.Look.A10.q (K.norm TM.Look.A10.n1 x) i.2 (i.1, f))
      ((0 : Fin 32), p) f).fin ∧
    (K.norm TM.Look.A10.qn (fun (i : Fin 32 × Fin T) f => K.lin TM.Look.A10.q (K.norm TM.Look.A10.n1 x) i.2 (i.1, f))
      ((0 : Fin 32), p) f).val = (bv (R1.H4B.H0.qy.getD (flatF f) 0)).val := by
  have heps0 : 0 < eps := by rw [heps]; norm_num
  set a := K.norm TM.Look.A10.n1 x with ha
  have hraw : ∀ f : HD 64, (K.lin TM.Look.A10.q a p ((0 : Fin 32), f)).fin ∧
      (K.lin TM.Look.A10.q a p ((0 : Fin 32), f)).val = (bv (qraw0.getD (flatF f) 0)).val := by
    intro f
    have hc := all_range chk_qraw (flatF f) (flatF_lt f)
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨⟨hf17, hf966⟩, hrf⟩, hp17⟩, hp966⟩, hr8⟩ := hc
    have hoff : ∀ c : Fin 2560, c.val ≠ 17 → c.val ≠ 966 → (TM.Look.A10.q ((0 : Fin 32), f) c).val = 0 := by
      intro c h1 h2
      rw [q_entry, q_zero _ _ h1 h2, bv_zero, NetSem2.val_zero16]
    rcases hmode with ⟨h17, h966⟩ | ⟨h17, h966⟩
    · refine des_lin4 hK TM.Look.A10.q a p ((0 : Fin 32), f) hsq (fun c => hqf _ c) (hqb _) hab 17 ?_ _ ?_ hrf ?_
      · intro c hc
        by_cases h9 : c.val = 966
        · have : c = 966 := Fin.ext h9
          rw [this, h966, mul_zero]
        · rw [hoff c (fun h => hc (Fin.ext h)) h9, zero_mul]
      · rw [q_entry, h17, ← v16768']; exact val_mul_of_iv hp17
      · rcases hr8 with h0 | ⟨⟨h8, h1⟩, _⟩
        · exact Or.inl h0
        · refine Or.inr ⟨h8, by rw [q_entry]; exact nrm_of_ex h1, ?_⟩
          right; rw [h17]; norm_num [zpow_neg]
    · refine des_lin4 hK TM.Look.A10.q a p ((0 : Fin 32), f) hsq (fun c => hqf _ c) (hqb _) hab 966 ?_ _ ?_ hrf ?_
      · intro c hc
        by_cases h1 : c.val = 17
        · have : c = 17 := Fin.ext h1
          rw [this, h17, mul_zero]
        · rw [hoff c h1 (fun h => hc (Fin.ext h)), zero_mul]
      · rw [q_entry, h966, ← v16384]; exact val_mul_of_iv hp966
      · rcases hr8 with h0 | ⟨⟨h8, _⟩, h1⟩
        · exact Or.inl h0
        · refine Or.inr ⟨h8, by rw [q_entry]; exact nrm_of_ex h1, ?_⟩
          right; rw [h966]; norm_num [zpow_neg]
  have hY : ∀ f, ((fun (i : Fin 32 × Fin T) f => K.lin TM.Look.A10.q a i.2 (i.1, f)) ((0 : Fin 32), p) f).fin :=
    fun f => (hraw f).1
  have hYb : ∀ f, |((fun (i : Fin 32 × Fin T) f => K.lin TM.Look.A10.q a i.2 (i.1, f)) ((0 : Fin 32), p) f).val| ≤
      (2:ℝ) ^ (56:ℤ) := by
    intro f
    have := lin_bd2 hK.toOk2 TM.Look.A10.q a p ((0 : Fin 32), f) hsq (fun c => hqf _ c) (fun c => (hab c).1)
      (sum_prod_le _ _ (hqb ((0 : Fin 32), f)) (fun c => (hab c).2) (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
      (s := 24) (by
        rw [Finset.sum_add_distrib]
        have h2 : ∑ c : Fin 2560, |(a p c).val| ≤ ∑ _c : Fin 2560, (2 * 2560 : ℝ) := Finset.sum_le_sum fun c _ => (hab c).2
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
        have h1 := hqb ((0 : Fin 32), f)
        have : (2:ℝ) ^ (24:ℤ) = 16777216 := by norm_num
        push_cast at h2
        linarith)
    refine this.2.trans ?_
    have : (2:ℝ) ^ ((24:ℤ) - 124) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
    have : (2:ℝ) ^ (56:ℤ) = 2 ^ 56 := by norm_num
    linarith
  have hrms := des_rms hK heps hm (fun (i : Fin 32 × Fin T) f => K.lin TM.Look.A10.q a i.2 (i.1, f)) ((0 : Fin 32), p)
    qraw0 qhat0 Rq0 chk_qhat0 hY (fun f => (hraw f).2)
  have hqn : ∀ f, TM.Look.A10.qn f = bv (qnL.getD (flatF f) 0) := by
    intro f; show bv (TM.Look.Data.L10.qn.getD (flatF f) 0) = _; rw [chk_qn]
  exact des_wmul hK heps0 hm TM.Look.A10.qn (fun (i : Fin 32 × Fin T) f => K.lin TM.Look.A10.q a i.2 (i.1, f))
    ((0 : Fin 32), p) hY hYb qnL qhat0 R1.H4B.H0.qy chk_qy0 hqn hrms f

end TM.Look.P10Q
