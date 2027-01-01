/-
TM.Look.L11Head: the attention clauses' shared conditions for layer 11's heads (`HeadOK`: queries and keys at most 2^35,
values at most 2^100, all finite) on every stream whose entries are finite and at most 2^20; every head output is finite; and the
values of layer 11 at a row: the normalised copy_found and value copies.
-/
import TM.Look.L11Lead
import TM.Look.L11KeyRec
import TM.Look.Heads
import TM.Gen.BlockX

set_option maxRecDepth 100000

open scoped BigOperators
open NetSem NetSem2 B16

namespace TM.Look.L11

open Cert TM.Parse TM.Gen

variable {K : Kernel}

/-- the block conditions of layer 11 at the host's shapes -/
theorem blockOK11 : BlockOKX (shapes Vq dq Hq Gq mq Fq) (normLens dq mq) A11
    ((TM.Look.Data.L11.B.bN : ℝ) / TM.Look.Data.L11.B.bD) (vecV TM.Look.vq40 2560) ((TM.Look.Kn40 : ℝ) / 2 ^ 64)
    (rowE TM.Parse.tqZ 2560) 24 := by
  have hdsz : Sz2 (normLens dq mq) 2560 := ⟨by norm_num, by simp [normLens, dq, mq]⟩
  have hmsz : Sz2 (normLens dq mq) (2 * 64) := ⟨by norm_num, by simp [normLens, dq, mq]⟩
  have hsq : Sh2 (shapes Vq dq Hq Gq mq Fq) (Fin 32 × HD 64) (Fin 2560) :=
    ⟨by simp, by simp [shapes, Fintype.card_prod, HD, Vq, dq, Hq, Gq, mq, Fq]⟩
  have hsk : Sh2 (shapes Vq dq Hq Gq mq Fq) (Fin 8 × HD 64) (Fin 2560) :=
    ⟨by simp, by simp [shapes, Fintype.card_prod, HD, Vq, dq, Hq, Gq, mq, Fq]⟩
  have hso : Sh2 (shapes Vq dq Hq Gq mq Fq) (Fin 2560) (Fin 32 × HD 64) :=
    ⟨by simp [Fintype.card_prod, HD], by simp [shapes, Fintype.card_prod, HD, Vq, dq, Hq, Gq, mq, Fq]⟩
  have hsg : Sh2 (shapes Vq dq Hq Gq mq Fq) (Fin 9728) (Fin 2560) := ⟨by simp, by simp [shapes, Vq, dq, Hq, Gq, mq, Fq]⟩
  have hsd : Sh2 (shapes Vq dq Hq Gq mq Fq) (Fin 2560) (Fin 9728) := ⟨by simp, by simp [shapes, Vq, dq, Hq, Gq, mq, Fq]⟩
  exact TM.Look.Chk.L11.block_ok hdsz hmsz hsq hsk hso hsg hsd

/-- the normalised stream of layer 11: finite, at most 2 d in size -/
theorem norm11_bd (hK : KR3 K) {T : ℕ} (y : Fin T → Fin dq → B16) (hall : ∀ j c, (y j c).fin ∧ |(y j c).val| ≤ 2 ^ 20)
    (j : Fin T) (c : Fin dq) : (K.norm A11.n1 y j c).fin ∧ |(K.norm A11.n1 y j c).val| ≤ 5120 := by
  have hn1 : (A11.n1 c).fin ∧ (A11.n1 c).val = 1 := Cert.bv_one
  have h := norm_bd2 hK.toOk2 (by norm_num) A11.n1 y j c (W := 1) le_rfl (by norm_num) hn1.1
    (by rw [hn1.2]; norm_num) (fun c => (hall j c).1)
    (fun c => (hall j c).2.trans (by norm_num)) sz_d
  refine ⟨h.1, h.2.trans ?_⟩
  simp [dq]; norm_num

/-- **the shared attention conditions of layer 11's heads** -/
theorem headOK11 (hK : KR3 K) {T : ℕ} (hT : T ≤ 4096) (y : Fin T → Fin dq → B16)
    (hall : ∀ j c, (y j c).fin ∧ |(y j c).val| ≤ 2 ^ 20) (grp : Fin Hq → Fin Gq) :
    HeadOK 64 4096 (K.qRows A11 (K.norm A11.n1 y)) (fun h => K.kRows A11 (K.norm A11.n1 y) (grp h))
      (K.vRows grp A11 (K.norm A11.n1 y)) := by
  have hB := blockOK11
  have hab := norm11_bd hK y hall
  have hqk := fun j => inner_bd2X hK.toOk2 (by norm_num) A11 (by norm_num) hB.dsz hB.msz (by simp [mq]) hB.sq hB.sk hB.qkX hB.q hB.qb
    hB.k hB.kb hB.qn hB.kn (K.norm A11.n1 y) j (fun c => ⟨(hab j c).1, (hab j c).2.trans (by norm_num [dq])⟩)
  refine ⟨by simp [HD, mq], by simp [HD, mq], hT, fun h j f => ?_, fun h j f => ?_, fun h j f => ?_⟩
  · obtain ⟨a1, a2⟩ := (hqk j).1 h f
    exact ⟨a1, a2.trans (by norm_num)⟩
  · obtain ⟨a1, a2⟩ := (hqk j).2 (grp h) f
    exact ⟨a1, a2.trans (by norm_num)⟩
  · -- values: one entry 1 (or none) times a normalised entry
    have hvb : ∑ c, |(A11.v (grp h, f) c).val| ≤ 1 := by
      have := hB.vb (grp h, f)
      have hb : ((TM.Look.Data.L11.B.bN : ℝ) / TM.Look.Data.L11.B.bD) = 5120 := by
        show ((5120 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) = 5120; norm_num
      rw [hb] at this
      have h2d : (0 : ℝ) < 2 * (dq : ℕ) := by norm_num [dq]
      have : (∑ c, |(A11.v (grp h, f) c).val|) * (2 * (dq : ℕ)) ≤ 1 * (2 * (dq : ℕ)) := by
        rw [one_mul]; norm_num [dq] at this ⊢; linarith
      exact le_of_mul_le_mul_right this h2d
    have hA : ∑ c, |(A11.v (grp h, f) c).val * (K.norm A11.n1 y j c).val| ≤ 5120 := by
      calc ∑ c, |(A11.v (grp h, f) c).val * (K.norm A11.n1 y j c).val|
          ≤ ∑ c, |(A11.v (grp h, f) c).val| * 5120 := Finset.sum_le_sum fun c _ => by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hab j c).2 (abs_nonneg _)
        _ = (∑ c, |(A11.v (grp h, f) c).val|) * 5120 := by rw [Finset.sum_mul]
        _ ≤ 1 * 5120 := mul_le_mul_of_nonneg_right hvb (by norm_num)
        _ = 5120 := by ring
    have hsz : ∑ c, (|(A11.v (grp h, f) c).val| + |(K.norm A11.n1 y j c).val|) ≤ (2:ℝ) ^ (24:ℤ) := by
      rw [Finset.sum_add_distrib]
      have h2 : ∑ c : Fin dq, |(K.norm A11.n1 y j c).val| ≤ ∑ _c : Fin dq, (5120 : ℝ) :=
        Finset.sum_le_sum fun c _ => (hab j c).2
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
      norm_num [dq] at h2 ⊢
      linarith
    obtain ⟨a1, a2⟩ := lin_bd2 hK.toOk2 A11.v (K.norm A11.n1 y) j (grp h, f) hB.sk (fun c => hB.vf _ c)
      (fun c => (hab j c).1) hA (by norm_num) (by norm_num) (by norm_num) hsz
    refine ⟨a1, a2.trans ?_⟩
    norm_num

/-- every head output of layer 11 is finite -/
theorem hd11_fin (hK : KR3 K) {T : ℕ} (hT : T ≤ 4096) (y : Fin T → Fin dq → B16)
    (hall : ∀ j c, (y j c).fin ∧ |(y j c).val| ≤ 2 ^ 20) (grp : Fin Hq → Fin Gq) (h : Fin Hq) (p : Fin T) (f : HD mq) :
    (hd11 K grp y h p f).fin := by
  have hh := headOK11 hK hT y hall grp
  exact (hK.attn_bd _ _ _ hh.card hh.card_le hh.len hh.q_ok hh.k_ok hh.v_ok h p f (2 ^ 100)
    (fun j _ => (hh.v_ok h j f).2)).1

end TM.Look.L11
