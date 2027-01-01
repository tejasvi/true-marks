/-
TM.Parse.Slot.Query: the query of a slot head at a MARK (lemma S, the query half).  The query rows of head h of a slot layer (base
b0) read the 32 selection columns of slot s = h + b0 with the weights q_d 2^10 (q_d: the reading library's raw query of
distance d, TM.Parse.Q1.qraw).  At a MARK row in integer form whose selection codes of slot s are one-hot (SelOK), the code 1
stands at the column of distance d = selPlace z s, the normalised row is 2^-10 there and 0 at the other selection columns, so
each raw query entry is one product, q_d exactly (`des_linS`).  QK-norm with qn = 1024 then gives the library's normalised query
of distance d, the bits Q1.qy[d - 1] (M3.des_rms, des_wmul with the library's checks, as TM.Parse.Query1 for layer 1).
* `QueryData B b0`: the kernel checks of the query rows (`queryData8`, `queryData9` in TM.Parse.Slot.QData);
* `onehot_idx`: a one-hot list of codes has exactly one index with code 1, the first one;
* `query_slot`: the query of head h < 7 at the MARK.
-/
import TM.Parse.Q1D
import TM.Parse.IntChain
import TM.Parse.Slot.Keys
import TM.Gen.BlockX

set_option maxRecDepth 100000

open scoped BigOperators
open B16 NetSem

namespace TM.Parse.Slot

open NetSem NetSem2 NetSem2.M3 Cert M6att R1 Models.Qwen3_4B TM.Gen

variable {K : Kernel} {eps base : ℝ} {Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}

/-! ## The checks of the query rows -/

/-- head h: at the d-th selection column of slot h + b0 the query weight of dimension f is the library's raw query of distance
d + 1 times 2^10 -/
def QH (B : BlockData) (b0 h : Nat) : Bool :=
  (List.range 128).all fun f => (List.range 32).all fun d =>
    finB (entryBits B.q vq (h * 128 + f) ((selCols.getD (h + b0) []).getD d 0)) &&
    finB ((Q1.qraw.getD d []).getD f 0) &&
    decide (iv (entryBits B.q vq (h * 128 + f) ((selCols.getD (h + b0) []).getD d 0)) =
      iv ((Q1.qraw.getD d []).getD f 0) * 2 ^ 10) &&
    decide (|iv ((Q1.qraw.getD d []).getD f 0)| ≤ 2 ^ 180) &&
    (decide (iv ((Q1.qraw.getD d []).getD f 0) = 0) ||
      (decide (8 ≤ exB ((Q1.qraw.getD d []).getD f 0)) &&
        decide (1 ≤ exB (entryBits B.q vq (h * 128 + f) ((selCols.getD (h + b0) []).getD d 0)))))

/-- every query row has no veto part, belongs to one of the heads 0..6, and reads only the selection columns of its slot -/
def QR (B : BlockData) (b0 : Nat) : Bool :=
  B.q.all fun r => r.vexp.isNone && decide (r.i / 128 < 7) &&
    r.rest.all fun e => (selCols.getD (r.i / 128 + b0) []).contains e.1

/-- the selection columns of the seven slots: 32 columns below 2560, no anchor among them -/
def QS (b0 : Nat) : Bool :=
  (List.range 7).all fun h => ((selCols.getD (h + b0) []).length == 32) &&
    (selCols.getD (h + b0) []).all fun c => decide (c < 2560) && !(anc.contains c)

/-- **the checks of a slot layer's query rows** -/
structure QueryData (B : BlockData) (b0 : Nat) : Prop where
  qh : ∀ h < 7, QH B b0 h = true
  qr : QR B b0 = true
  qs : QS b0 = true
  qn : ∀ f < 128, B.qn.getD f 0 = Q1.qnL.getD f 0

/-! ## One-hot codes -/

theorem getD_mem' {L : List ℕ} {k : ℕ} (hk : k < L.length) : L.getD k 0 ∈ L := by
  rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk

theorem mem_getD {L : List ℕ} {c : ℕ} (h : c ∈ L) : ∃ k < L.length, L.getD k 0 = c := by
  obtain ⟨k, hk, e⟩ := List.mem_iff_getElem.mp h
  exact ⟨k, hk, by rw [List.getD_eq_getElem _ _ hk, e]⟩

/-- **a one-hot list of codes**: exactly one index carries the code 1, and it is the first index with code 1 -/
theorem onehot_idx (z : ℕ → ℤ) : ∀ (L : List ℕ), (∀ c ∈ L, z c = 0 ∨ z c = 1) → (L.map z).sum = 1 →
    ∃ k < L.length, z (L.getD k 0) = 1 ∧ (∀ k' < L.length, k' ≠ k → z (L.getD k' 0) = 0) ∧
      L.findIdx? (fun c => z c == 1) = some k
  | [], _, hs => by simp at hs
  | c :: L, h01, hs => by
    simp only [List.map_cons, List.sum_cons] at hs
    have hc := h01 c List.mem_cons_self
    have hL : ∀ d ∈ L, z d = 0 ∨ z d = 1 := fun d hd => h01 d (List.mem_cons_of_mem _ hd)
    have hnn : ∀ M : List ℕ, (∀ d ∈ M, z d = 0 ∨ z d = 1) → 0 ≤ (M.map z).sum := by
      intro M hM
      induction M with
      | nil => simp
      | cons e M ih =>
        simp only [List.map_cons, List.sum_cons]
        have h1 := hM e List.mem_cons_self
        have h2 := ih (fun d hd => hM d (List.mem_cons_of_mem _ hd))
        rcases h1 with h1 | h1 <;> omega
    have hz0 : ∀ M : List ℕ, (∀ d ∈ M, z d = 0 ∨ z d = 1) → (M.map z).sum = 0 → ∀ d ∈ M, z d = 0 := by
      intro M hM hs0
      induction M with
      | nil => simp
      | cons e M ih =>
        simp only [List.map_cons, List.sum_cons] at hs0
        have h1 := hM e List.mem_cons_self
        have h2 := hnn M (fun d hd => hM d (List.mem_cons_of_mem _ hd))
        intro d hd
        rcases List.mem_cons.mp hd with hd | hd
        · subst hd; rcases h1 with h1 | h1 <;> omega
        · exact ih (fun d hd => hM d (List.mem_cons_of_mem _ hd)) (by rcases h1 with h1 | h1 <;> omega) d hd
    rcases hc with hc | hc
    · -- the head is 0: the one is in the tail
      obtain ⟨k, hk, hk1, hk0, hkf⟩ := onehot_idx z L hL (by rw [hc] at hs; omega)
      refine ⟨k + 1, by simp; omega, by simpa using hk1, ?_, ?_⟩
      · intro k' hk' hne
        cases k' with
        | zero => simpa using hc
        | succ k' =>
          simp only [List.getD_cons_succ]
          exact hk0 k' (by simp at hk'; omega) (by omega)
      · rw [List.findIdx?_cons]
        simp [hc, hkf]
    · -- the head is 1: the tail is 0
      have hs0 : (L.map z).sum = 0 := by rw [hc] at hs; omega
      have hzL := hz0 L hL hs0
      refine ⟨0, by simp, by simpa using hc, ?_, ?_⟩
      · intro k' hk' hne
        cases k' with
        | zero => exact absurd rfl hne
        | succ k' =>
          simp only [List.getD_cons_succ]
          simp at hk'
          exact hzL _ (getD_mem' hk')
      · rw [List.findIdx?_cons]
        simp [hc]

/-! ## The raw query entry -/

/-- **a raw row entry with one nonzero product** (width 2560) is that product, exactly -/
theorem des_linS (hK : K.Ok3 eps base 64 Tmax Pmax Ws Ns) {T : ℕ} {ι : Type} [Fintype ι] (W : ι → Fin 2560 → B16)
    (a : Fin T → Fin 2560 → B16) (p : Fin T) (i : ι) (hs : Sh2 Ws ι (Fin 2560)) (hW : ∀ c, (W i c).fin)
    (haf : ∀ c, (a p c).fin) (c0 : Fin 2560)
    (hz : ∀ c, c ≠ c0 → (W i c).val * (a p c).val = 0) (r : Nat) (hr : (W i c0).val * (a p c0).val = (bv r).val)
    (hrf : finB r = true) (hrb : |(bv r).val| ≤ (2:ℝ) ^ (120:ℤ))
    (hr8 : iv r = 0 ∨ (8 ≤ exB r ∧ Nrm (W i c0) ∧ Nrm (a p c0))) :
    (K.lin W a p i).fin ∧ (K.lin W a p i).val = (bv r).val := by
  have hbig : ∑ c, |(W i c).val * (a p c).val| ≤ (2:ℝ) ^ (120:ℤ) := by
    rw [Finset.sum_eq_single c0 (fun c _ hc => by rw [hz c hc, abs_zero]) (fun h => absurd (Finset.mem_univ c0) h), hr]
    exact hrb
  rcases hr8 with h0 | ⟨h8, hN1, hN2⟩
  · have hv0 : (bv r).val = 0 := val_eq_zero_of_iv h0
    have hall : ∀ c, (W i c).val * (a p c).val = 0 := by
      intro c; by_cases hc : c = c0
      · rw [hc, hr, hv0]
      · exact hz c hc
    obtain ⟨h1, h2⟩ := lin_zero2 hK.toOk2 W a p i hs hW haf hall
    exact ⟨h1, by rw [h2, hv0]⟩
  · exact lin_one hK.toOk2 W a p i hs hW haf hbig c0 hz (bv r) (bv_fin hrf) h8 hr ⟨hN1, hN2⟩

theorem iv_14976 : iv 14976 = 2 ^ 123 := by decide

theorem val_14976 : (bv 14976).val = (2:ℝ) ^ (-10:ℤ) := by
  rw [val_iv, iv_14976]
  have h : ((2 ^ 123 : ℤ) : ℝ) = (2:ℝ) ^ (123:ℤ) := by norm_num
  rw [h, ← zpow_add₀ two_ne_zero]
  norm_num


/-! ## The query at a MARK -/

theorem all_chk {P : ℕ → Bool} {n i : ℕ} (h : (List.range n).all P = true) (hi : i < n) : P i = true :=
  List.all_eq_true.mp h i (List.mem_range.mpr hi)

/-- the selected place of a one-hot slot: the index (from 1) of its code 1 -/
theorem selPlace_eq {z : ℕ → ℤ} {s k : ℕ}
    (hkf : (selCols.getD s []).findIdx? (fun c => z c == 1) = some k) : selPlace z s = k + 1 := by
  unfold selPlace; rw [hkf]; rfl

set_option maxHeartbeats 4000000 in
/-- **the query of a slot head at a MARK**: head h < 7 of a slot layer, at a MARK row in integer form whose selection codes of
slot h + b0 are one-hot, has after QK-norm the bits of the library's normalised query of the selected distance -/
theorem query_slot (hK : K.Ok3 eps 1000000 64 Tmax Pmax Ws Ns) (heps : eps = ((1:ℕ):ℝ) / ((1000000:ℕ):ℝ))
    (hdsz : Sz2 Ns 2560) (hm : Sz2 Ns 128) (hsq : Sh2 Ws (Fin 32 × HD 64) (Fin 2560))
    {B : BlockData} {b0 : Nat} (hQ : QueryData B b0)
    (cqhat : (List.range 32).all (fun j => chkNorm1 (Q1.qraw.getD j []) (Q1.qhat.getD j []) (Q1.Rq.getD j 0)) = true)
    (cqy : (List.range 32).all (fun j => chkKey1 Q1.qnL (Q1.qhat.getD j []) (Q1.qy.getD j [])) = true)
    {T : ℕ} (x : Fin T → Fin 2560 → B16) (p : Fin T) {z : Fin 2560 → ℤ} (hx : IntRow (x p) z)
    (h : Fin 32) (hh : h.val < 7) (hsel : SelOK (zN z) (h.val + b0)) (f : HD 64) :
    (K.norm (AL B).qn (fun (i : Fin 32 × Fin T) f => K.lin (AL B).q (K.norm (AL B).n1 x) i.2 (i.1, f)) (h, p) f).fin ∧
    (K.norm (AL B).qn (fun (i : Fin 32 × Fin T) f => K.lin (AL B).q (K.norm (AL B).n1 x) i.2 (i.1, f)) (h, p) f).val =
      (bv ((Q1.qy.getD (selPlace (zN z) (h.val + b0) - 1) []).getD (flatF f) 0)).val := by
  have heps0 : 0 < eps := by rw [heps]; norm_num
  have heps2 : eps = 1 / 1000000 := by rw [heps]; norm_num
  have hw : ∀ c, ((AL B).n1 c).fin ∧ ((AL B).n1 c).val = 1 := fun _ => bv_one
  set a := K.norm (AL B).n1 x with ha
  have hnorm := fun c => norm_int hK heps2 hdsz hw x p hx c
  set L := selCols.getD (h.val + b0) [] with hL
  -- the selection columns of the slot
  have hqs := all_chk hQ.qs hh
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    List.contains_eq_any_beq] at hqs
  obtain ⟨hlen, hcols⟩ := hqs
  have hlt : ∀ c ∈ L, c < 2560 := fun c hc => (hcols c hc).1
  have hna : ∀ c ∈ L, c ∉ anc := by
    intro c hc hca
    have h2 := (hcols c hc).2
    simp only [List.any_eq_false, beq_iff_eq] at h2
    exact h2 c hca rfl
  -- the code 1
  obtain ⟨k, hk, hk1, hk0, hkf⟩ := onehot_idx (zN z) L hsel.1 hsel.2
  have hk32 : k < 32 := by rw [← hlen]; exact hk
  have hsp : selPlace (zN z) (h.val + b0) = k + 1 := selPlace_eq hkf
  rw [hsp, show k + 1 - 1 = k by omega]
  set c0 : Fin 2560 := ⟨L.getD k 0, hlt _ (getD_mem' hk)⟩ with hc0
  have hzN : ∀ c : Fin 2560, zN z c.val = z c := fun c => by unfold zN; rw [dif_pos c.isLt]
  have ha0 : (a p c0).val = (bv 14976).val := by
    rw [(hnorm c0).2, if_neg (hna _ (getD_mem' hk)), val_14976]
    have : z c0 = 1 := by rw [← hzN c0]; exact hk1
    rw [this]; norm_num
  have haz : ∀ c : Fin 2560, c.val ∈ L → c ≠ c0 → (a p c).val = 0 := by
    intro c hcL hne
    obtain ⟨k', hk', e⟩ := mem_getD hcL
    have hkk : k' ≠ k := by
      intro hkk; apply hne; apply Fin.ext; rw [hc0]; simp only; rw [← e, hkk]
    have hz0 := hk0 k' hk' hkk
    rw [e, hzN c] at hz0
    rw [(hnorm c).2, if_neg (hna _ hcL), hz0]; simp
  -- the query weights
  have hWe : ∀ (f' : HD 64) (c : Fin 2560), (AL B).q (h, f') c = bv (entryBits B.q vq (h.val * 128 + flatF f') c.val) := by
    intro f' c
    show bv (entryBits B.q vq (flatQ (h, f')) c.val) = _
    rw [flatQ_eq']
  have hoff : ∀ (f' : HD 64) (c : Fin 2560), c.val ∉ L → entryBits B.q vq (h.val * 128 + flatF f') c.val = 0 := by
    intro f' c hc
    unfold entryBits
    cases hf : B.q.find? (fun r => r.i == h.val * 128 + flatF f') with
    | none => rfl
    | some r =>
      have hmem := List.mem_of_find?_eq_some hf
      have hri : r.i = h.val * 128 + flatF f' := by
        have := List.find?_some hf; simpa using this
      have hr := List.all_eq_true.mp hQ.qr r hmem
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, List.all_eq_true, decide_eq_true_eq] at hr
      obtain ⟨⟨hv, -⟩, hre⟩ := hr
      have hdiv : r.i / 128 = h.val := by rw [hri]; have := flatF_lt f'; omega
      simp only [hv]
      refine restAt_zero r.rest c.val (fun e he hce => hc ?_)
      have h2 := hre e he
      rw [hdiv] at h2
      rw [← hce]
      exact List.contains_iff_mem.mp h2
  -- every query weight of head h is finite
  have hWf : ∀ (f' : HD 64) (c : Fin 2560), ((AL B).q (h, f') c).fin := by
    intro f' c
    rw [hWe]
    by_cases hcL : c.val ∈ L
    · obtain ⟨d, hd, e⟩ := mem_getD hcL
      have hd32 : d < 32 := by rw [← hlen]; exact hd
      have hc' := all_chk (all_chk (hQ.qh h.val hh) (flatF_lt f')) hd32
      simp only [Bool.and_eq_true] at hc'
      rw [← e]; exact bv_fin hc'.1.1.1.1
    · rw [hoff f' c hcL]; decide
  -- every raw query entry of head h
  have hraw : ∀ f' : HD 64, (K.lin (AL B).q a p (h, f')).fin ∧
      (K.lin (AL B).q a p (h, f')).val = (bv ((Q1.qraw.getD k []).getD (flatF f') 0)).val := by
    intro f'
    have hc := all_chk (all_chk (hQ.qh h.val hh) (flatF_lt f')) hk32
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨hwf, hrf⟩, hprod⟩, hrb⟩, hr8⟩ := hc
    have e0 : c0.val = (selCols.getD (h.val + b0) []).getD k 0 := rfl
    refine des_linS hK (AL B).q a p (h, f') hsq (hWf f') (fun c => (hnorm c).1) c0 ?_ _ ?_ hrf ?_ ?_
    · intro c hc
      by_cases hcL : c.val ∈ L
      · rw [haz c hcL hc, mul_zero]
      · rw [hWe, hoff f' c hcL, bv_zero, NetSem2.val_zero16, zero_mul]
    · rw [hWe, ha0, e0]
      exact val_mul_of_iv (by rw [hprod, iv_14976]; ring)
    · have := abs_val_of_iv hrb
      refine this.trans ?_
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    · rcases hr8 with h0 | ⟨h8, h1⟩
      · exact Or.inl h0
      · refine Or.inr ⟨h8, ?_, ?_⟩
        · rw [hWe, e0]; exact nrm_of_ex h1
        · unfold Nrm; right; rw [ha0, val_14976]; norm_num [zpow_neg]
  -- QK-norm
  have hY : ∀ f', ((fun (i : Fin 32 × Fin T) f => K.lin (AL B).q a i.2 (i.1, f)) (h, p) f').fin := fun f' => (hraw f').1
  have hYb : ∀ f', |((fun (i : Fin 32 × Fin T) f => K.lin (AL B).q a i.2 (i.1, f)) (h, p) f').val| ≤ (2:ℝ) ^ (56:ℤ) := by
    intro f'
    show |(K.lin (AL B).q a p (h, f')).val| ≤ _
    rw [(hraw f').2]
    have hc := all_chk (all_chk (hQ.qh h.val hh) (flatF_lt f')) hk32
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
    have := abs_val_of_iv hc.1.2
    refine this.trans ?_
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hrms := des_rms hK heps hm (fun (i : Fin 32 × Fin T) f => K.lin (AL B).q a i.2 (i.1, f)) (h, p) (Q1.qraw.getD k [])
    (Q1.qhat.getD k []) (Q1.Rq.getD k 0) (all_chk cqhat hk32) hY (fun f' => (hraw f').2)
  have hqn : ∀ f', (AL B).qn f' = bv (Q1.qnL.getD (flatF f') 0) := by
    intro f'
    show bv (B.qn.getD (flatF f') 0) = _
    rw [hQ.qn (flatF f') (flatF_lt f')]
  exact des_wmul hK heps0 hm (AL B).qn (fun (i : Fin 32 × Fin T) f => K.lin (AL B).q a i.2 (i.1, f)) (h, p) hY hYb Q1.qnL
    (Q1.qhat.getD k []) (Q1.qy.getD k []) (all_chk cqy hk32) hqn hrms f

end TM.Parse.Slot

#print axioms TM.Parse.Slot.query_slot
