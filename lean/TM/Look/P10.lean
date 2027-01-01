/-
TM.Look.P10: part P10 of the look-up lemma (TM.Look.Inner), layer 10 of the true-marks file (the record copy).
Section 1: every row but those of MARK, YES and GIVEN stays as it is.  The layer is silent there by the joint paper's
`layer_quiet2`: its block conditions (TM.Look.Chk.L10, relative to v40, its margin Kn40 / 2^64 <= K40 and the table's own
thresholds tq) and the host facts of the interface (plain rows, the unzeroed thresholds, v40) give `Quiet2` for the input rows
of every token but MARK, YES and GIVEN.
-/
import TM.Look.Inner
import TM.Look.Chk.L10
import TM.Look.V40

open scoped BigOperators
open B16 NetSem NetSem2 TM.System1

namespace TM.Look

open Cert Models.Qwen3_4B

/-- a shape of the host's matrices -/
theorem sh2_of {ι κ : Type} [Fintype ι] [Fintype κ] {a b : ℕ} (hi : Fintype.card ι = a) (hk : Fintype.card κ = b)
    (hb : b ≤ 131072) (hm : (a, b) ∈ shapes Vq dq Hq Gq mq Fq) : Sh2 (shapes Vq dq Hq Gq mq Fq) ι κ := by
  unfold Sh2; rw [hi, hk]; exact ⟨hb, hm⟩

/-- layer 10 of the file -/
def A10 : Layer dq Hq Gq mq Fq := layerOf TM.Look.Data.L10.B vq40 2560 32 8 64 9728

/-- a MARK row after the parse is small: every entry at most 1 in size -/
theorem parseRow_small {pl : Option (Line Nm)} {r : Fin dq → B16} (h : ParseRow pl r) (c : Fin dq) : |(r c).val| ≤ 1 := by
  by_cases ha : c.val ∈ Q4.anchors
  · have h1 := h.anchors c.val ha
    unfold at' at h1
    rw [dite_eq_left c.isLt] at h1
    have h2 : (r c).val = 1 := h1
    rw [h2]; norm_num
  · have hb := h.budget
    have hle : (r c).val ^ 2 ≤ normRest r := by
      unfold normRest
      have e : (if c.val ∈ Q4.anchors then (0:ℝ) else (r c).val ^ 2) = (r c).val ^ 2 := by simp [ha]
      rw [← e]
      exact Finset.single_le_sum (f := fun c : Fin dq => if c.val ∈ Q4.anchors then (0:ℝ) else (r c).val ^ 2)
        (fun c _ => by split_ifs <;> positivity) (Finset.mem_univ c)
    have h2 : (r c).val ^ 2 ≤ 1 := by linarith
    exact (sq_le_one_iff_abs_le_one _).mp h2

/-- every entry of the stream after the parse is finite and at most 2^20 in size -/
theorem parseOK_small {host : Net Vq dq Hq Gq mq Fq} {rowE : Fin Vq → Fin dq → B16} (hH : HostFacts host rowE)
    {parse : List (Fin Vq) → Option (Line Nm)} {T : ℕ} {ts : Fin T → Fin Vq} {x : Fin T → Fin dq → B16}
    (hx : ParseOK host parse rowE ts x) (j : Fin T) (c : Fin dq) : (x j c).fin ∧ |(x j c).val| ≤ 2 ^ 20 := by
  by_cases hm : ts j = q4.MARK
  · have hr := hx.marks j hm
    exact ⟨hr.fin c, (parseRow_small hr c).trans (by norm_num)⟩
  · rw [hx.others j hm]
    have hp := hH.plain (ts j) hm
    exact ⟨hp.fin c, hp.size c⟩

/-- **layer 10 is silent** at every row of a token other than MARK, YES and GIVEN -/
theorem p10_ord (host : Net Vq dq Hq Gq mq Fq) (rowE : Fin Vq → Fin dq → B16) (hH : HostFacts host rowE)
    (K : Kernel) (hK : KernelRules K 1000000 host) (parse : List (Fin Vq) → Option (Line Nm)) {T : ℕ} (ts : Fin T → Fin Vq)
    (hsh : Shape q4 ts) (x : Fin T → Fin dq → B16) (hx : ParseOK host parse rowE ts x) (j : Fin T)
    (h1 : ts j ≠ q4.MARK) (h2 : ts j ≠ q4.YES) (h3 : ts j ≠ q4.GIVEN) :
    K.layer host.grp A10 x j = x j := by
  have hOk2 : K.Ok2 (1 / 1000000) mq 4096 (shapes Vq dq Hq Gq mq Fq) (normLens dq mq) := hK.1.toOk2
  have hTab : TableOK (inRow host rowE) (fun t => t ≠ q4.MARK ∧ t ≠ q4.YES ∧ t ≠ q4.GIVEN) (1 / 1000000)
      (vecV TM.Look.vq40 2560) ((TM.Look.Kn40 : ℝ) / 2 ^ 64) (Cert.rowE tq 2560) := by
    refine ⟨fun t ht c => ?_, fun t ht => ?_⟩
    · have hp := hH.plain t ht.1
      exact ⟨hp.fin c, hp.zero c, hp.size c, hH.thrOrd t ht.1 ht.2.1 ht.2.2 c⟩
    · have hv := hH.v40 t ht.1 ht.2.1 ht.2.2
      have hr := rho_pos (by norm_num : (0 : ℝ) < 1 / 1000000) (inRow host rowE t)
      have hK40 := TM.Look.V40.Kn40_le_K40
      have hveq : ∀ c : Fin 2560, vecV TM.Look.vq40 2560 c = veto40 c := fun c => TM.Look.V40.vecV_vq40 c
      unfold VetoMargin at hv
      simp only [← hveq] at hv
      have : -K40 * rho (1 / 1000000) (inRow host rowE t) ≤ -((TM.Look.Kn40 : ℝ) / 2 ^ 64) * rho (1 / 1000000) (inRow host rowE t) := by
        nlinarith
      exact hv.trans this
  have hB := TM.Look.Chk.L10.block_ok (Ws := shapes Vq dq Hq Gq mq Fq) (Ns := normLens dq mq)
    (by unfold Sz2 normLens; decide) (by unfold Sz2 normLens; decide)
    (sh2_of (a := 4096) (b := 2560) (by simp [HD]) (by simp) (by norm_num) (by decide))
    (sh2_of (a := 1024) (b := 2560) (by simp [HD]) (by simp) (by norm_num) (by decide))
    (sh2_of (a := 2560) (b := 4096) (by simp) (by simp [HD]) (by norm_num) (by decide))
    (sh2_of (a := 9728) (b := 2560) (by simp) (by simp) (by norm_num) (by decide))
    (sh2_of (a := 2560) (b := 9728) (by simp) (by simp) (by norm_num) (by decide))
  have hQ := quiet_of_ok (by norm_num) hTab hB
  show K.layerG true host.grp A10 x j = x j
  exact layer_quiet2 hOk2 (by norm_num) hQ x (ts j) j hsh.1 (fun j c => parseOK_small hH hx j c) (hx.others j h1) ⟨h1, h2, h3⟩

end TM.Look
