/-
TM.Arith.MarkStep: one arithmetic layer at a MARK row (DESIGN_ARITH.md section 7).
* `attn_zero`: a layer whose output projection is zero adds exactly 0 in its attention part, at every row (the joint paper's
  `NetSem2.attn_quiet2`, first case, without the ordinary-row hypothesis);
* `res_attn`: after the attention residual every entry keeps its value;
* `normRow_mark`: at a MARK row (anchors 1, veto columns 0, read columns z 2^-14, squares at most 10 + 363/10000) the
  normalised row is what the units see (`NormRow`);
* `mark_mlp`: the MLP part at a MARK row is exactly outN 2^eo in every column.
-/
import TM.Arith.Role13
import TM.Arith.QChk

set_option maxRecDepth 100000

open scoped BigOperators
open B16 NetSem NetSem2

namespace TM.Arith

open TM TM.Arith.Data

section attn

variable {K : Kernel} {eps : ℝ} {Tmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ} {V d H G m F T : ℕ}

/-- **the attention part of a layer with a zero output projection is exactly 0** (and finite), at every row of a stream of
moderate rows -/
theorem attn_zero (hK : K.Ok2 eps m Tmax Ws Ns) (heps : 0 < eps) {qk : Bool} {grp : Fin H → Fin G} {A : Layer d H G m F}
    {E : Fin V → Fin d → B16} {ord : Fin V → Prop} {β : ℝ} (hQ : Quiet2 Ws Ns A E ord eps β) (x : Fin T → Fin d → B16)
    (p : Fin T) (hT : T ≤ Tmax) (hall : ∀ j c, (x j c).fin ∧ |(x j c).val| ≤ 2 ^ 20) (c : Fin d)
    (h0 : ∀ i, (A.o c i).val = 0) :
    (K.attnPartG qk grp A x p c).fin ∧ (K.attnPartG qk grp A x p c).val = 0 := by
  have dR : (d : ℝ) ≤ 2 ^ 16 := hQ.dsz.real
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hQ.dpos
  have ha : ∀ j c, (K.norm A.n1 x j c).fin ∧ |(K.norm A.n1 x j c).val| ≤ 2 * d := fun j c =>
    let h := ord_norm2 hK heps hQ.n1 hQ.dpos hQ.dsz x j (hall j) c
    ⟨h.1, h.2.1⟩
  have hin := fun j => inner_bd2 hK heps qk A hQ.dpos hQ.dsz hQ.msz hQ.hsz hQ.sq hQ.sk hQ.q hQ.qb hQ.k hQ.kb hQ.qn hQ.kn
    (K.norm A.n1 x) j (ha j)
  have hs90 : (2:ℝ) ^ ((34:ℤ) - 124) ≤ 1 / 2 := two_zpow_small (by norm_num)
  have hv : ∀ h j f, (K.vRows grp A (K.norm A.n1 x) h j f).fin ∧
      |(K.vRows grp A (K.norm A.n1 x) h j f).val| ≤ 2 * β + (2:ℝ) ^ ((34:ℤ) - 124) := by
    intro h j f
    have h1 : ∑ c, |(A.v (grp h, f) c).val * (K.norm A.n1 x j c).val| ≤ β :=
      (sum_abs_mul_le (fun c => (A.v (grp h, f) c).val) (fun c => (K.norm A.n1 x j c).val) (fun c => (ha j c).2)).trans
        (hQ.vb _)
    have hvs : ∑ c, |(A.v (grp h, f) c).val| ≤ 2 ^ 29 := by
      have h2 := hQ.vb (grp h, f); have h3 := hQ.βhi
      have h4 : 0 ≤ ∑ c, |(A.v (grp h, f) c).val| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      have h5 := mul_le_mul_of_nonneg_left (show (2:ℝ) ≤ 2 * d by linarith) h4
      linarith
    have h2 : ∑ c, (|(A.v (grp h, f) c).val| + |(K.norm A.n1 x j c).val|) ≤ (2:ℝ) ^ (34:ℤ) := by
      have h3 := size_le2 (A.v (grp h, f)) (K.norm A.n1 x j) hvs (fun c => (ha j c).2)
      rw [Fintype.card_fin] at h3
      have h34 : (2:ℝ) ^ (34:ℤ) = 2 ^ 34 := by norm_num
      have h5 : (d:ℝ) * (2 * d) ≤ 2 ^ 16 * (2 * 2 ^ 16) := mul_le_mul dR (by linarith) (by positivity) (by positivity)
      rw [h34]; linarith
    exact lin_bd2 hK A.v (K.norm A.n1 x) j (grp h, f) hQ.sk (fun c => hQ.v _ c) (fun c => (ha j c).1) h1
      (by have := hQ.βhi; linarith) (by norm_num) (by norm_num) h2
  have ho : ∀ (i : Fin H × HD m), (K.headsG qk grp A (K.norm A.n1 x) i.1 p i.2).fin := by
    intro i
    refine (hK.attn_bd _ _ _ (cardHD m) (by rw [cardHD]; exact hQ.hsz) hT ?_ ?_ ?_ i.1 p i.2
      (2 * β + (2:ℝ) ^ ((34:ℤ) - 124)) ?_).1
    · exact fun a j f => ⟨((hin j).1 a f).1, ((hin j).1 a f).2.trans (by norm_num)⟩
    · exact fun a j f => ⟨((hin j).2 (grp a) f).1, ((hin j).2 (grp a) f).2.trans (by norm_num)⟩
    · intro a j f
      refine ⟨(hv a j f).1, (hv a j f).2.trans ?_⟩
      calc 2 * β + (2:ℝ) ^ ((34:ℤ) - 124) ≤ 2 * 2 ^ 30 + 1 / 2 :=
            add_le_add (mul_le_mul_of_nonneg_left hQ.βhi (by norm_num)) hs90
        _ ≤ (2:ℝ) ^ (100:ℤ) := by norm_num
    · exact fun j _ => (hv i.1 j i.2).2
  obtain ⟨h1, h2⟩ := lin_zero2 hK A.o (fun p (i : Fin H × HD m) => K.headsG qk grp A (K.norm A.n1 x) i.1 p i.2) p c hQ.so
    (fun i => hQ.o c i) (fun i => ho i) (fun i => by rw [h0 i, zero_mul])
  exact ⟨h1, h2⟩

end attn

/-! ### One arithmetic layer -/

variable {host : Net Vq dq Hq Gq mq Fq} {K : Kernel} {base : ℝ}

/-- the Quiet2 block conditions of a checked arithmetic layer (only its layer fields are used here) -/
def QOK (us : List UnitP) : Prop := qAll ksA Models.Qwen3_4B.Kn L1A us = true

theorem quiet2_us {us : List UnitP} (h : QOK us) {T : ℕ} (x : Fin T → Fin dq → B16) :
    Quiet2 (shapes Vq dq Hq Gq mq Fq) (normLens dq mq) (layerOf vetoT us) x (fun t => PlainRow (x t)) (1 / 1000000) 1 :=
  quiet2_of_chk vetoEnc_A vL1_A h x

/-- after the attention residual of an arithmetic layer every entry keeps its value -/
theorem res_attn (hK : KernelRules K base host) {us : List UnitP} (hq : QOK us) {T : ℕ} (hT : T ≤ 4096)
    (y : Fin T → Fin dq → B16) (hall : ∀ i c, (y i c).fin ∧ |(y i c).val| ≤ 2 ^ 20) (i : Fin T) (c : Fin dq) :
    (K.res y (K.attnPart host.grp (layerOf vetoT us) y) i c).fin ∧
      (K.res y (K.attnPart host.grp (layerOf vetoT us) y) i c).val = (y i c).val := by
  have hOk2 : K.Ok2 (1 / 1000000) mq 4096 (shapes Vq dq Hq Gq mq Fq) (normLens dq mq) := hK.1.toOk2
  have ha := attn_zero hOk2 (by norm_num) (qk := true) (grp := host.grp) (quiet2_us hq y) y i hT hall c
    (fun i => by rw [layerOf_o]; exact val_zero16)
  have ha' : (K.attnPart host.grp (layerOf vetoT us) y i c).fin ∧ (K.attnPart host.grp (layerOf vetoT us) y i c).val = 0 :=
    ha
  refine res_exact hOk2 y (K.attnPart host.grp (layerOf vetoT us) y) i c (hall i c).1 ha'.1 (hall i c).1
    (by rw [ha'.2, add_zero]) ?_
  exact (hall i c).2.trans (by norm_num)

/-- the squares of a row with 1.0 at the ten anchors add up to at least 10 -/
theorem ten_le_sq (r : Fin dq → B16) (hanc : ∀ c : Fin dq, anc c.val = true → (r c).val = 1) :
    10 ≤ ∑ c, (r c).val ^ 2 := by
  have hS : (Finset.univ.filter fun c : Fin dq => anc c.val = true).card = 10 := by decide
  calc (10 : ℝ) = ∑ c ∈ Finset.univ.filter (fun c : Fin dq => anc c.val = true), (r c).val ^ 2 := by
        rw [Finset.sum_congr rfl (fun c hc => by rw [hanc c (Finset.mem_filter.mp hc).2]; norm_num : ∀ c ∈ _, (r c).val ^ 2 = 1)]
        rw [Finset.sum_const, hS]; norm_num
    _ ≤ ∑ c, (r c).val ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun c _ _ => sq_nonneg _)

theorem nrm_code {b : B16} {z : ℤ} (hb : b.val = (z : ℝ) * (2:ℝ) ^ (-14:ℤ)) : Nrm b := by
  by_cases hz : z = 0
  · left; rw [hb, hz]; simp
  · exact nrm_of_int hz (by norm_num) hb

/-- **the normalised MARK row** is what the units of the layer see -/
theorem normRow_mark (hK : KernelRules K base host) {us : List UnitP} {z : ℕ → ℤ} {T : ℕ} (y : Fin T → Fin dq → B16)
    (j : Fin T) (hfin : ∀ c, (y j c).fin ∧ |(y j c).val| ≤ 2 ^ 20)
    (hanc : ∀ c : Fin dq, anc c.val = true → (y j c).val = 1)
    (hveto : ∀ c : Fin dq, vetoAt vetoT c.val ≠ none → (y j c).val = 0)
    (hread : ∀ c : Fin dq, anc c.val = false → vetoAt vetoT c.val = none →
      (∃ u ∈ us, bitsAt u.gl c.val ≠ 0 ∨ bitsAt u.ul c.val ≠ 0) → (y j c).val = (z c.val : ℝ) * (2:ℝ) ^ (-14:ℤ))
    (hsq : ∑ c, (y j c).val ^ 2 ≤ 10 + 363 / 10000) :
    NormRow vetoT us z (K.norm (layerOf vetoT us).n2 y j) := by
  have hOk2 : K.Ok2 (1 / 1000000) mq 4096 (shapes Vq dq Hq Gq mq Fq) (normLens dq mq) := hK.1.toOk2
  have hw : ∀ c, ((layerOf vetoT us).n2 c).fin ∧ ((layerOf vetoT us).n2 c).val = 1 := fun c => by
    rw [layerOf_n2]; exact one16_spec
  have hNs : Sz2 (normLens dq mq) 2560 := by unfold Sz2 normLens; decide
  have hlo := ten_le_sq (y j) hanc
  have h16 : ∀ c, Nrm (y j c) → (K.norm (layerOf vetoT us).n2 y j c).val = 16 * (y j c).val := fun c hn =>
    (norm16 hK.1 (layerOf vetoT us).n2 y j c (hw c) hNs (fun c => (hfin c).1) hn hlo hsq).2
  refine ⟨fun c => (ord_norm2 hOk2 (by norm_num) hw (by norm_num) (by unfold Sz2 normLens; decide) y j hfin c).1,
    fun c hc => ?_, fun c hc => ?_, fun c ha hv hr => ?_⟩
  · rw [h16 c (by right; rw [hanc c hc]; norm_num), hanc c hc]; norm_num
  · rw [h16 c (by left; exact hveto c hc), hveto c hc, mul_zero]
  · have hy := hread c ha hv hr
    rw [h16 c (nrm_code hy), hy]
    rw [show (2:ℝ) ^ (-10:ℤ) = 16 * (2:ℝ) ^ (-14:ℤ) by norm_num]
    ring

end TM.Arith
