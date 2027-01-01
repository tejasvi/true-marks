/-
TM.Parse.Query1: the queries of the 32 reading heads of layer 1 at a MARK.  `des_lin4` and `query_gen` are the joint paper's
R1.Query4B.des_lin4 and R1.Query4B.query_gen (for any layer of the 4B shapes whose query rows read only the anchor column 1, from
checked data), with the anchors of TM.Parse.KeyInst1; `query_mk1` is their instance for layer 1 with the data of TM.Parse.Q1: at a
MARK's input row, the query of head h after QK-norm has the bits Q1.qy[h] (the profile certificate's qy of distance h + 1).
-/
import TM.Parse.Q1
import TM.Parse.KeyInst1
import R1.Mark4A
import M3.DesThm
import M3.OrdKey

set_option maxRecDepth 100000

open scoped BigOperators
open B16 NetSem

namespace TM.Parse.Query1

open NetSem NetSem2 NetSem2.M3 Cert M6att R1 TM.Parse.Lay1 Models.Qwen3_4B

variable {K : Kernel} {eps base : ℝ} {Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}

/-- **a raw row entry at a designed position** (width 2560): a single product, exact (M3.des_lin) -/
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

set_option maxHeartbeats 4000000 in
/-- **the query of a designed head at a MARK**, for any layer of the 4B shapes whose query rows read only the anchor column 1,
from checked data (weights qw, raw queries qraw = qw * 16, brackets Rq, normed queries qhat, final queries qy = qnL * qhat) -/
theorem query_gen (hK : K.Ok3 eps 1000000 64 Tmax Pmax Ws Ns) (heps : eps = ((1:ℕ):ℝ) / ((1000000:ℕ):ℝ))
    (hdsz : Sz2 Ns 2560) (hm : Sz2 Ns 128) (hsq : Sh2 Ws (Fin 32 × HD 64) (Fin 2560))
    {A : Layer 2560 32 8 64 9728} {β Kv0 : ℝ} {vq0 : ℕ} {thr : Fin 2560 → B16}
    (hB : BlockOK Ws Ns A β (vecV vq0 2560) Kv0 thr) (hAn1 : ∀ c, A.n1 c = bv 16256)
    (qw : List ℕ) (qraw qhat qy : List (List ℕ)) (Rq : List ℤ) (qnL : List ℕ) (nh : ℕ)
    (hAq1 : ∀ (h : Fin 32) (f : HD 64), h.val < nh → A.q (h, f) ca1 = bv (qw.getD (h.val * 128 + flatF f) 0))
    (hAq0 : ∀ (h : Fin 32) (f : HD 64) (c : Fin 2560), c ≠ ca1 → (A.q (h, f) c).val = 0)
    (hAqn : ∀ f, A.qn f = bv (qnL.getD (flatF f) 0))
    (cqraw : (List.range nh).all (fun j => (List.range 128).all (fun f =>
      finB (qw.getD (j * 128 + f) 0) && finB ((qraw.getD j []).getD f 0) &&
      decide (iv (qw.getD (j * 128 + f) 0) * iv 16768 = iv ((qraw.getD j []).getD f 0) * 2 ^ 133) &&
      (decide (iv ((qraw.getD j []).getD f 0) = 0) || (decide (8 ≤ exB ((qraw.getD j []).getD f 0)) &&
        decide (1 ≤ exB (qw.getD (j * 128 + f) 0)))))) = true)
    (cqhat : (List.range nh).all (fun j => chkNorm1 (qraw.getD j []) (qhat.getD j []) (Rq.getD j 0)) = true)
    (cqy : (List.range nh).all (fun j => chkKey1 qnL (qhat.getD j []) (qy.getD j [])) = true)
    {T : ℕ} (x : Fin T → Fin 2560 → B16) (p : Fin T)
    (hx : ∀ c, x p c = if c ∈ KeyInst1.ancF then bv 16256 else 0#16) (h : Fin 32) (hh : h.val < nh) (f : HD 64) :
    (K.norm A.qn (fun (i : Fin 32 × Fin T) f => K.lin A.q (K.norm A.n1 x) i.2 (i.1, f)) (h, p) f).fin ∧
    (K.norm A.qn (fun (i : Fin 32 × Fin T) f => K.lin A.q (K.norm A.n1 x) i.2 (i.1, f)) (h, p) f).val =
      (bv ((qy.getD h.val []).getD (flatF f) 0)).val := by
  have heps0 : 0 < eps := by rw [heps]; norm_num
  have heps1 : eps ≤ 1 / 10 ^ 5 := by rw [heps]; norm_num
  set a := K.norm A.n1 x with ha
  have hmk : ∀ c, (a p c).fin ∧ (a p c).val = if c ∈ KeyInst1.ancF then 16 else 0 := fun c =>
    mark_norm16 hK heps0 heps1 hdsz A.n1 hAn1 x p KeyInst1.ancF KeyInst1.ancF_card hx c
  have ha1 : (a p ca1).val = (bv 16768).val := by
    rw [(hmk _).2, if_pos KeyInst1.ca1_mem, bv_16.2.1]
  have hNa : Nrm (a p ca1) := by
    have h1 := nrm_of_ex (a := bv 16768) (by decide)
    unfold Nrm at h1 ⊢
    rw [ha1]; exact h1
  have hab : ∀ c, (a p c).fin ∧ |(a p c).val| ≤ 2 * 2560 := by
    intro c
    refine ⟨(hmk c).1, ?_⟩
    rw [(hmk c).2]
    split_ifs <;> norm_num
  have hraw : ∀ f : HD 64, (K.lin A.q a p (h, f)).fin ∧
      (K.lin A.q a p (h, f)).val = (bv ((qraw.getD h.val []).getD (flatF f) 0)).val := by
    intro f
    have hc := all_range (all_range cqraw h.val hh) (flatF f) (flatF_lt f)
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨-, hrf⟩, hprod⟩, hr8⟩ := hc
    have hq1 := hAq1 h f hh
    refine des_lin4 hK A.q a p (h, f) hsq (fun c => hB.q _ c) (hB.qb _) hab ca1 ?_ _ ?_ hrf ?_
    · intro c hc
      rw [hAq0 h f c hc, zero_mul]
    · rw [hq1, ha1]; exact val_mul_of_iv hprod
    · rcases hr8 with h0 | ⟨h8, h1⟩
      · exact Or.inl h0
      · exact Or.inr ⟨h8, by rw [hq1]; exact nrm_of_ex h1, hNa⟩
  have hY : ∀ f, ((fun (i : Fin 32 × Fin T) f => K.lin A.q a i.2 (i.1, f)) (h, p) f).fin := fun f => (hraw f).1
  have hYb : ∀ f, |((fun (i : Fin 32 × Fin T) f => K.lin A.q a i.2 (i.1, f)) (h, p) f).val| ≤ (2:ℝ) ^ (56:ℤ) := by
    intro f
    have := lin_bd2 hK.toOk2 A.q a p (h, f) hsq (fun c => hB.q _ c) (fun c => (hab c).1)
      (sum_prod_le _ _ (hB.qb (h, f)) (fun c => (hab c).2) (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
      (s := 24) (by
        rw [Finset.sum_add_distrib]
        have h2 : ∑ c : Fin 2560, |(a p c).val| ≤ ∑ _c : Fin 2560, (2 * 2560 : ℝ) := Finset.sum_le_sum fun c _ => (hab c).2
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
        have h1 := hB.qb (h, f)
        have : (2:ℝ) ^ (24:ℤ) = 16777216 := by norm_num
        push_cast at h2
        linarith)
    refine this.2.trans ?_
    have : (2:ℝ) ^ ((24:ℤ) - 124) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
    have : (2:ℝ) ^ (56:ℤ) = 2 ^ 56 := by norm_num
    linarith
  have hrms := des_rms hK heps hm (fun (i : Fin 32 × Fin T) f => K.lin A.q a i.2 (i.1, f)) (h, p) (qraw.getD h.val [])
    (qhat.getD h.val []) (Rq.getD h.val 0) (all_range cqhat h.val hh) hY (fun f => (hraw f).2)
  exact des_wmul hK heps0 hm A.qn (fun (i : Fin 32 × Fin T) f => K.lin A.q a i.2 (i.1, f)) (h, p) hY hYb qnL
    (qhat.getD h.val []) (qy.getD h.val []) (all_range cqy h.val hh) hAqn hrms f

/-! ### layer 1 -/

theorem q_entry (h : Fin 32) (f : HD 64) (c : Fin 2560) :
    A.q (h, f) c = bv (entryBits Data.L01.B.q vq (h.val * 128 + flatF f) c.val) := by
  show bv (entryBits Data.L01.B.q vq (flatQ (h, f)) c.val) = _
  rw [flatQ_eq']

theorem q_col1 (i c : ℕ) (hc : c ≠ 1) : entryBits Data.L01.B.q vq i c = 0 := by
  cases hf : Data.L01.B.q.find? (fun r => r.i == i) with
  | none => simp [entryBits, hf]
  | some r =>
    have hmem := List.mem_of_find?_eq_some hf
    have hr := List.all_eq_true.mp Q1.chk_qrows r hmem
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, List.all_eq_true, beq_iff_eq] at hr
    obtain ⟨hv, hre⟩ := hr
    simp only [entryBits, hf, hv]
    exact restAt_zero r.rest c (fun e he => by rw [hre e he]; exact fun h => hc h.symm)

theorem q_one (h : Fin 32) (f : HD 64) (hh : h.val < 32) :
    A.q (h, f) ca1 = bv (Q1.qw.getD (h.val * 128 + flatF f) 0) := by
  rw [q_entry]
  have h1 := all_range Q1.chk_qw h.val hh
  unfold Q1.PW at h1
  have h2 := all_range h1 (flatF f) (flatF_lt f)
  simp only [beq_iff_eq] at h2
  show bv (entryBits Data.L01.B.q vq (h.val * 128 + flatF f) 1) = _
  rw [h2]

theorem q_off (h : Fin 32) (f : HD 64) (c : Fin 2560) (hc : c ≠ ca1) : (A.q (h, f) c).val = 0 := by
  have hc' : c.val ≠ 1 := fun h1 => hc (Fin.ext h1)
  rw [q_entry, q_col1 _ _ hc', bv_zero, NetSem2.val_zero16]

theorem A_qn (f : HD 64) : A.qn f = bv (Q1.qnL.getD (flatF f) 0) := by
  show bv (Data.L01.B.qn.getD (flatF f) 0) = _
  rw [Q1.chk_qn]

set_option maxHeartbeats 4000000 in
/-- **the query of a reading head of layer 1 at a MARK** has the bits Q1.qy[h] -/
theorem query_mk1 (hK : K.Ok3 eps 1000000 64 Tmax Pmax Ws Ns) (heps : eps = ((1:ℕ):ℝ) / ((1000000:ℕ):ℝ))
    (hdsz : Sz2 Ns 2560) (hm : Sz2 Ns 128) (hsq : Sh2 Ws (Fin 32 × HD 64) (Fin 2560))
    {β Kv0 : ℝ} {thr : Fin 2560 → B16} (hB : BlockOK Ws Ns A β (vecV vq 2560) Kv0 thr)
    {T : ℕ} (x : Fin T → Fin 2560 → B16) (p : Fin T)
    (hx : ∀ c, x p c = if c ∈ KeyInst1.ancF then bv 16256 else 0#16) (h : Fin 32) (f : HD 64) :
    (K.norm A.qn (fun (i : Fin 32 × Fin T) f => K.lin A.q (K.norm A.n1 x) i.2 (i.1, f)) (h, p) f).fin ∧
    (K.norm A.qn (fun (i : Fin 32 × Fin T) f => K.lin A.q (K.norm A.n1 x) i.2 (i.1, f)) (h, p) f).val =
      (bv ((Q1.qy.getD h.val []).getD (flatF f) 0)).val :=
  query_gen hK heps hdsz hm hsq (A := A) hB A_n1 Q1.qw Q1.qraw Q1.qhat Q1.qy Q1.Rq Q1.qnL 32
    q_one q_off A_qn Q1.chk_qraw Q1.chk_qhat Q1.chk_qy x p hx h h.isLt f

end TM.Parse.Query1
