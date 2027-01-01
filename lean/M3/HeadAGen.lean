/-
M3.HeadAGen: one head of an added layer whose designed rows, queries, keys and values pass the checks of M3.ExactData, at a
designed query position p (layer A form: the input rows are the designed rows themselves at designed positions, and the values are
the single products of the value rows).  Key classes: cP (peak) and cF (fallback, values exactly 0).  The score profiles, the
rotation slacks, the sizes and the margins enter as real inequalities about the known query and key vectors (proven per head from
M3.ProfBound by `norm_num`).
Result: exact copy of the value of the peak-class token at distance delta; exact 0 if there is none and some fallback token is visible
(clause attn_zero of contract v3); finite and bounded always.
-/
import M3.HeadGen
import M3.DesThm
import M3.OrdKey
import NetSem2.Compose

open scoped BigOperators
open B16 NetSem

namespace NetSem2.M3

open Cert

variable {K : Kernel} {eps : ℝ} {Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}

/-- further whole-number facts on the data of a layer -/
def chkExtra (ND : Nat) (prim vprim : List Nat) (Rq Rk khat Rv : List (List Nat)) (cls : List Nat) (NH cP cF : Nat) : Bool :=
  decide (Rq.length = NH) && decide (Rk.length = 2) && decide (khat.length = 2) && vprim.all (fun c => decide (c ∈ prim)) &&
  (List.range ND).all (fun t => cls.getD t 0 == cP || cls.getD t 0 == cF) && decide (cP < 2) && decide (cF < 2) &&
  decide (cP ≠ cF) &&
  (List.range ND).all (fun t => (List.range 128).all fun fi =>
    iv ((Rv.getD t []).getD fi 0) == 0 || decide (1 ≤ exB ((Rv.getD t []).getD fi 0))) &&
  (List.range ND).all (fun t => cls.getD t 0 != cF || (List.range 128).all fun fi => iv ((Rv.getD t []).getD fi 0) == 0)

/-- the data checks of one added layer -/
structure LayerData (Qr Kr Vr : List RowSpec) (vq : Nat) (qn kn : List Nat) (prim sigb veto vprim : List Nat)
    (drows : List (List Nat)) (Rrow : List Int) (Rq qhat : List (List Nat)) (RqR : List Int) (Rk khat : List (List Nat))
    (RkR : List Int) (key Rv : List (List Nat)) (cls : List Nat) (NH cP cF ND : Nat) : Prop where
  crows : chkRows ND prim sigb veto drows Rrow = true
  cstruct : chkStruct Qr Kr Vr vq prim vprim veto = true
  cq : chkMat Qr vq ND prim sigb NH (fun h fi _ => (Rq.getD h []).getD fi 0) = true
  ck : chkMat Kr vq ND prim sigb 8 (fun _ fi t => (Rk.getD (cls.getD t 0) []).getD fi 0) = true
  cv : chkMat Vr vq ND prim sigb 8 (fun _ fi t => (Rv.getD t []).getD fi 0) = true
  cqhat : chkNorm Rq qhat RqR = true
  ckhat : chkNorm Rk khat RkR = true
  ckey : chkKey kn khat key = true
  cqn : (List.range 128).all (fun f => qn.getD f 0 == 16256) = true
  cordk : chkOrdK Kr vq kn = true
  cextra : chkExtra ND prim vprim Rq Rk khat Rv cls NH cP cF = true

theorem flatF_lt (f : HD 64) : flatF f < 128 := by unfold flatF; have := f.1.isLt; have := f.2.isLt; omega

theorem flatQ_eq (h : ℕ) {n : ℕ} (hh : h < n) (f : HD 64) : flatQ ((⟨h, hh⟩ : Fin n), f) = h * 128 + flatF f := by
  simp [flatQ, flatF]; ring

theorem flatQ_eq' {n : ℕ} (h : Fin n) (f : HD 64) : flatQ (h, f) = h.val * 128 + flatF f := by
  simp [flatQ, flatF]; ring

theorem sig_ex {ND : Nat} {prim sigb veto : List Nat} {drows : List (List Nat)} {Rrow : List Int}
    (hc : chkRows ND prim sigb veto drows Rrow = true) (t : ℕ) (ht : t < ND) : finB (sigb.getD t 0) = true ∧ 2 ≤ exB (sigb.getD t 0) := by
  simp only [chkRows, Bool.and_eq_true, decide_eq_true_eq] at hc
  have hr := all_range hc.2 t ht
  simp only [chkRow1, knw, Bool.and_eq_true, decide_eq_true_eq] at hr
  exact ⟨hr.1.1.2.1.2, hr.1.1.2.2⟩

set_option maxHeartbeats 4000000 in
/-- the raw and normed query, key and value rows at a designed position -/
theorem des_rows (hK : K.Ok3 eps 1000000 64 Tmax Pmax Ws Ns) (heps : eps = ((1:ℕ):ℝ) / ((1000000:ℕ):ℝ))
    (hd : Sz2 Ns 1024) (hm : Sz2 Ns 128) (hsq : Sh2 Ws (Fin 16 × HD 64) (Fin 1024)) (hsk : Sh2 Ws (Fin 8 × HD 64) (Fin 1024))
    {Qr Kr Vr : List RowSpec} {vq : Nat} {qn kn prim sigb veto vprim : List Nat} {drows : List (List Nat)} {Rrow : List Int}
    {Rq qhat : List (List Nat)} {RqR : List Int} {Rk khat : List (List Nat)} {RkR : List Int} {key Rv : List (List Nat)}
    {cls : List Nat} {NH cP cF ND : Nat}
    (D : LayerData Qr Kr Vr vq qn kn prim sigb veto vprim drows Rrow Rq qhat RqR Rk khat RkR key Rv cls NH cP cF ND)
    (A : Layer 1024 16 8 64 3072) (hAn1 : ∀ c, A.n1 c = bv 16256) (hAq : ∀ i c, A.q i c = bentry Qr vq (flatQ i) c)
    (hAk : ∀ i c, A.k i c = bentry Kr vq (flatQ i) c) (hAv : ∀ i c, A.v i c = bentry Vr vq (flatQ i) c)
    (hAqn : ∀ f, A.qn f = bv (qn.getD (flatF f) 0)) (hAkn : ∀ f, A.kn f = bv (kn.getD (flatF f) 0))
    (hqf : ∀ i c, (A.q i c).fin) (hkf : ∀ i c, (A.k i c).fin) (hvf : ∀ i c, (A.v i c).fin)
    (hqb : ∀ i, ∑ c, |(A.q i c).val| ≤ 2 ^ 14) (hkb : ∀ i, ∑ c, |(A.k i c).val| ≤ 2 ^ 14)
    (hvb : ∀ i, ∑ c, |(A.v i c).val| ≤ 2 ^ 14)
    {T : ℕ} (x : Fin T → Fin 1024 → B16) (j : Fin T) (t : ℕ) (ht : t < ND)
    (hx : ∀ c : Fin 1024, x j c = bv ((drows.getD t []).getD c.val 0)) :
    (∀ h : Fin 16, h.val < NH → ∀ f, (K.norm A.qn (fun (i : Fin 16 × Fin T) f => K.lin A.q (K.norm A.n1 x) i.2 (i.1, f)) (h, j) f).fin ∧
      (K.norm A.qn (fun (i : Fin 16 × Fin T) f => K.lin A.q (K.norm A.n1 x) i.2 (i.1, f)) (h, j) f).val =
        (bv ((qhat.getD h.val []).getD (flatF f) 0)).val ∧
      |(K.norm A.qn (fun (i : Fin 16 × Fin T) f => K.lin A.q (K.norm A.n1 x) i.2 (i.1, f)) (h, j) f).val| ≤ (2:ℝ) ^ (40:ℤ)) ∧
    (∀ g : Fin 8, ∀ f, (K.norm A.kn (fun (i : Fin 8 × Fin T) f => K.lin A.k (K.norm A.n1 x) i.2 (i.1, f)) (g, j) f).fin ∧
      (K.norm A.kn (fun (i : Fin 8 × Fin T) f => K.lin A.k (K.norm A.n1 x) i.2 (i.1, f)) (g, j) f).val =
        (bv ((key.getD (cls.getD t 0) []).getD (flatF f) 0)).val ∧
      |(K.norm A.kn (fun (i : Fin 8 × Fin T) f => K.lin A.k (K.norm A.n1 x) i.2 (i.1, f)) (g, j) f).val| ≤ (2:ℝ) ^ (40:ℤ)) ∧
    (∀ g : Fin 8, ∀ f, (K.lin A.v (K.norm A.n1 x) j (g, f)).fin ∧
      (K.lin A.v (K.norm A.n1 x) j (g, f)).val = (bv ((Rv.getD t []).getD (flatF f) 0)).val) := by
  have heps0 : 0 < eps := by rw [heps]; norm_num
  have hw1 : ∀ c, (A.n1 c).fin ∧ (A.n1 c).val = 1 := fun c => by rw [hAn1]; exact bv_one
  obtain ⟨hxf, hnb, hprim, hoth, hvet, hplen, hplt⟩ := des_norm hK heps hd D.crows A.n1 hw1 x j t ht hx
  set a := K.norm A.n1 x with ha
  have hab : ∀ c, (a j c).fin ∧ |(a j c).val| ≤ 2 * 1024 := hnb
  have hext := D.cextra
  simp only [chkExtra, Bool.and_eq_true, decide_eq_true_eq] at hext
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hlq, hlk⟩, hlkh⟩, hvp⟩, hcl⟩, hcP⟩, hcF⟩, hPF⟩, hRvN⟩, hRvF⟩ := hext
  have ht' : t < prim.length := by rw [hplen]; exact ht
  set c0 : Fin 1024 := ⟨prim.getD t 0, hplt _ (getD_mem_of_lt ht')⟩ with hc0
  obtain ⟨hsf, hsx⟩ := sig_ex D.crows t ht
  have hNa : Nrm (a j c0) := by
    have h1 := nrm_of_ex (a := bv (sigb.getD t 0)) (by unfold exB at hsx; omega)
    unfold Nrm at h1 ⊢
    rw [hprim c0 rfl]; exact h1
  -- the other primary channels and the veto support hold zeros after the norm
  have hzero_prim : ∀ c : Fin 1024, c ≠ c0 → c.val ∈ prim → (a j c).val = 0 := by
    intro c hc hcp
    obtain ⟨t', ht'l, ht'e⟩ := index_of_mem hcp
    rw [hplen] at ht'l
    have hne : t' ≠ t := by
      intro h; apply hc; apply Fin.ext; rw [hc0]; simp only; rw [← ht'e, h]
    exact hoth t' ht'l hne c ht'e.symm
  have hstr := D.cstruct
  refine ⟨?_, ?_, ?_⟩
  · -- queries
    intro h hh f
    have hqm := all_range (all_range (all_range D.cq h.val hh) (flatF f) (flatF_lt f)) t ht
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hqm
    obtain ⟨⟨⟨hwf, hprod⟩, hrf⟩, hr8⟩ := hqm
    have hraw : ∀ f : HD 64, (K.lin A.q a j (h, f)).fin ∧ (K.lin A.q a j (h, f)).val = (bv ((Rq.getD h.val []).getD (flatF f) 0)).val := by
      intro f
      have hqm := all_range (all_range (all_range D.cq h.val hh) (flatF f) (flatF_lt f)) t ht
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hqm
      obtain ⟨⟨⟨hwf, hprod⟩, hrf⟩, hr8⟩ := hqm
      have hqe : ∀ c, A.q (h, f) c = bv (entryBits Qr vq (h.val * 128 + flatF f) c.val) := by
        intro c; rw [hAq, flatQ_eq']; rfl
      refine des_lin hK A.q a j (h, f) hsq (fun c => hqf _ c) (hqb _) hab c0 ?_ _ ?_ hrf ?_
      · intro c hc
        by_cases hcp : c.val ∈ prim
        · rw [hzero_prim c hc hcp, mul_zero]
        · rw [hqe c, entry_q_zero hstr _ _ hcp, bv_zero, NetSem2.val_zero16, zero_mul]
      · rw [hqe c0, hprim c0 rfl]; exact val_mul_of_iv hprod
      · rcases hr8 with h0 | ⟨h8, h1⟩
        · exact Or.inl h0
        · exact Or.inr ⟨h8, by rw [hqe c0]; exact nrm_of_ex h1, hNa⟩
    have hqn1 : ∀ f, (A.qn f).fin ∧ (A.qn f).val = 1 := by
      intro f; rw [hAqn]
      have := all_range D.cqn (flatF f) (flatF_lt f)
      simp only [beq_iff_eq] at this
      rw [this]; exact bv_one
    have hcard : Sz2 Ns (Fintype.card (HD 64)) := by
      have : Fintype.card (HD 64) = 128 := by simp [HD]
      rw [this]; exact hm
    have hY : ∀ f, ((fun (i : Fin 16 × Fin T) f => K.lin A.q a i.2 (i.1, f)) (h, j) f).fin := fun f => (hraw f).1
    have hYb : ∀ f, |((fun (i : Fin 16 × Fin T) f => K.lin A.q a i.2 (i.1, f)) (h, j) f).val| ≤ (2:ℝ) ^ (56:ℤ) := by
      intro f
      have := lin_bd2 hK.toOk2 A.q a j (h, f) hsq (fun c => hqf _ c) (fun c => (hab c).1)
        (sum_prod_le _ _ (hqb (h, f)) (fun c => (hab c).2) (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
        (s := 24) (by
          rw [Finset.sum_add_distrib]
          have h2 : ∑ c : Fin 1024, |(a j c).val| ≤ ∑ _c : Fin 1024, (2 * 1024 : ℝ) := Finset.sum_le_sum fun c _ => (hab c).2
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
          have h1 := hqb (h, f)
          have : (2:ℝ) ^ (24:ℤ) = 16777216 := by norm_num
          push_cast at h2
          linarith)
      refine this.2.trans ?_
      have : (2:ℝ) ^ ((24:ℤ) - 124) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
      have : (2:ℝ) ^ (56:ℤ) = 2 ^ 56 := by norm_num
      linarith
    have hrms := des_rms hK heps hm (fun (i : Fin 16 × Fin T) f => K.lin A.q a i.2 (i.1, f)) (h, j) (Rq.getD h.val [])
      (qhat.getD h.val []) (RqR.getD h.val 0) (all_range D.cqhat h.val (by rw [hlq]; exact hh)) hY (fun f => (hraw f).2) f
    obtain ⟨h1, h2, -⟩ := norm_one2 hK.toOk2 heps0 A.qn (fun (i : Fin 16 × Fin T) f => K.lin A.q a i.2 (i.1, f)) (h, j) f
      (hqn1 f) hY hYb hcard
    have hb := norm_bd2 hK.toOk2 heps0 A.qn (fun (i : Fin 16 × Fin T) f => K.lin A.q a i.2 (i.1, f)) (h, j) f (W := 1) le_rfl
      (by norm_num) (hqn1 f).1 (by rw [(hqn1 f).2]; norm_num) hY hYb hcard
    have hc128 : (Fintype.card (HD 64) : ℝ) = 128 := by norm_num [HD]
    rw [hc128] at hb
    refine ⟨h1, by rw [h2]; exact hrms.2, hb.2.trans (by norm_num)⟩
  · -- keys
    intro g f
    have hcls : cls.getD t 0 < 2 := by
      have := all_range hcl t ht
      simp only [Bool.or_eq_true, beq_iff_eq] at this
      rcases this with h | h <;> rw [h] <;> assumption
    have hraw : ∀ f : HD 64, (K.lin A.k a j (g, f)).fin ∧
        (K.lin A.k a j (g, f)).val = (bv ((Rk.getD (cls.getD t 0) []).getD (flatF f) 0)).val := by
      intro f
      have hkm := all_range (all_range (all_range D.ck g.val g.isLt) (flatF f) (flatF_lt f)) t ht
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hkm
      obtain ⟨⟨⟨hwf, hprod⟩, hrf⟩, hr8⟩ := hkm
      have hke : ∀ c, A.k (g, f) c = bv (entryBits Kr vq (g.val * 128 + flatF f) c.val) := by
        intro c; rw [hAk, flatQ_eq']; rfl
      refine des_lin hK A.k a j (g, f) hsk (fun c => hkf _ c) (hkb _) hab c0 ?_ _ ?_ hrf ?_
      · intro c hc
        by_cases hcp : c.val ∈ prim
        · rw [hzero_prim c hc hcp, mul_zero]
        · by_cases hcv : c.val ∈ veto
          · rw [hvet c hcv, mul_zero]
          · rw [hke c, entry_k_zero hstr _ _ hcp hcv c.isLt, bv_zero, NetSem2.val_zero16, zero_mul]
      · rw [hke c0, hprim c0 rfl]; exact val_mul_of_iv hprod
      · rcases hr8 with h0 | ⟨h8, h1⟩
        · exact Or.inl h0
        · exact Or.inr ⟨h8, by rw [hke c0]; exact nrm_of_ex h1, hNa⟩
    have hcard : Sz2 Ns (Fintype.card (HD 64)) := by
      have : Fintype.card (HD 64) = 128 := by simp [HD]
      rw [this]; exact hm
    have hY : ∀ f, ((fun (i : Fin 8 × Fin T) f => K.lin A.k a i.2 (i.1, f)) (g, j) f).fin := fun f => (hraw f).1
    have hYb : ∀ f, |((fun (i : Fin 8 × Fin T) f => K.lin A.k a i.2 (i.1, f)) (g, j) f).val| ≤ (2:ℝ) ^ (56:ℤ) := by
      intro f
      have := lin_bd2 hK.toOk2 A.k a j (g, f) hsk (fun c => hkf _ c) (fun c => (hab c).1)
        (sum_prod_le _ _ (hkb (g, f)) (fun c => (hab c).2) (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
        (s := 24) (by
          rw [Finset.sum_add_distrib]
          have h2 : ∑ c : Fin 1024, |(a j c).val| ≤ ∑ _c : Fin 1024, (2 * 1024 : ℝ) := Finset.sum_le_sum fun c _ => (hab c).2
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
          have h1 := hkb (g, f)
          have : (2:ℝ) ^ (24:ℤ) = 16777216 := by norm_num
          push_cast at h2
          linarith)
      refine this.2.trans ?_
      have : (2:ℝ) ^ ((24:ℤ) - 124) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
      have : (2:ℝ) ^ (56:ℤ) = 2 ^ 56 := by norm_num
      linarith
    have hrms := des_rms hK heps hm (fun (i : Fin 8 × Fin T) f => K.lin A.k a i.2 (i.1, f)) (g, j) (Rk.getD (cls.getD t 0) [])
      (khat.getD (cls.getD t 0) []) (RkR.getD (cls.getD t 0) 0) (all_range D.ckhat _ (by rw [hlk]; exact hcls)) hY
      (fun f => (hraw f).2)
    have hw := des_wmul hK heps0 hm A.kn (fun (i : Fin 8 × Fin T) f => K.lin A.k a i.2 (i.1, f)) (g, j) hY hYb kn
      (khat.getD (cls.getD t 0) []) (key.getD (cls.getD t 0) []) (all_range D.ckey _ (by rw [hlkh]; exact hcls)) hAkn hrms f
    obtain ⟨-, -, -, hkn17, -⟩ := ordk_facts D.cordk
    have hkn1 : (A.kn f).fin ∧ (A.kn f).val = 1576 := by rw [hAkn, hkn17 _ (flatF_lt f)]; exact bv_17605
    have hb := norm_bd2 hK.toOk2 heps0 A.kn (fun (i : Fin 8 × Fin T) f => K.lin A.k a i.2 (i.1, f)) (g, j) f (W := 1576)
      (by norm_num) (by norm_num) hkn1.1 (by rw [hkn1.2]; norm_num) hY hYb hcard
    have hc128 : (Fintype.card (HD 64) : ℝ) = 128 := by norm_num [HD]
    rw [hc128] at hb
    exact ⟨hw.1, hw.2, hb.2.trans (by norm_num)⟩
  · -- values
    intro g f
    have hvm := all_range (all_range (all_range D.cv g.val g.isLt) (flatF f) (flatF_lt f)) t ht
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hvm
    obtain ⟨⟨⟨hwf, hprod⟩, hrf⟩, hr8⟩ := hvm
    have hve : ∀ c, A.v (g, f) c = bv (entryBits Vr vq (g.val * 128 + flatF f) c.val) := by
      intro c; rw [hAv, flatQ_eq']; rfl
    refine des_lin hK A.v a j (g, f) hsk (fun c => hvf _ c) (hvb _) hab c0 ?_ _ ?_ hrf ?_
    · intro c hc
      by_cases hcp : c.val ∈ vprim
      · have := List.all_eq_true.mp hvp c.val hcp
        rw [hzero_prim c hc (of_decide_eq_true this), mul_zero]
      · rw [hve c, entry_v_zero hstr _ _ hcp, bv_zero, NetSem2.val_zero16, zero_mul]
    · rw [hve c0, hprim c0 rfl]; exact val_mul_of_iv hprod
    · rcases hr8 with h0 | ⟨h8, h1⟩
      · exact Or.inl h0
      · exact Or.inr ⟨h8, by rw [hve c0]; exact nrm_of_ex h1, hNa⟩

end NetSem2.M3
