/-
TM.Arith.Quiet: piece 7 of lemma G.  Layers 13, 14 and 15 of the true-marks file (`layerOf vetoT units13` .. `units15`) are
silent at every row other than a MARK's: under the kernel rules, in a stream of at most 4,096 rows whose entries are finite and
at most 2^20, each of them leaves every plain row (`PlainRow`, the host fact (q1)-(q2) of a token other than MARK) unchanged.
Route: `NetSem2.layer_quiet2` (QK-norm on) with the stream itself as the table (E := x, ord := PlainRow ∘ x); the gate
condition from `PlainRow.veto` by `NetSem2.gate_of_veto` with lam = 2^kv; the block conditions from the kernel checks of every
unit (TM.Arith.QChk13 .. QChk15, the veto facts in TM.Arith.QChk), proved sound in TM.Arith.QuietCore.
-/
import TM.Arith.QChk13
import TM.Arith.QChk14
import TM.Arith.QChk15

open NetSem NetSem2

namespace TM.Arith

open TM.Arith.Data

/-- **layer 13 is silent at every plain row** -/
theorem quiet13 (host : Net Vq dq Hq Gq mq Fq) (K : Kernel) {base : ℝ} (hK : KernelRules K base host) {T : ℕ}
    (hT : T ≤ 4096) (x : Fin T → Fin dq → B16) (hall : ∀ j c, (x j c).fin ∧ |(x j c).val| ≤ 2 ^ 20) (j : Fin T)
    (hj : PlainRow (x j)) : K.layer host.grp (layerOf vetoT units13) x j = x j :=
  quiet_of_chk vetoEnc_A vL1_A qchk13 host K hK hT x hall j hj

/-- **layer 14 is silent at every plain row** -/
theorem quiet14 (host : Net Vq dq Hq Gq mq Fq) (K : Kernel) {base : ℝ} (hK : KernelRules K base host) {T : ℕ}
    (hT : T ≤ 4096) (x : Fin T → Fin dq → B16) (hall : ∀ j c, (x j c).fin ∧ |(x j c).val| ≤ 2 ^ 20) (j : Fin T)
    (hj : PlainRow (x j)) : K.layer host.grp (layerOf vetoT units14) x j = x j :=
  quiet_of_chk vetoEnc_A vL1_A qchk14 host K hK hT x hall j hj

/-- **layer 15 is silent at every plain row** -/
theorem quiet15 (host : Net Vq dq Hq Gq mq Fq) (K : Kernel) {base : ℝ} (hK : KernelRules K base host) {T : ℕ}
    (hT : T ≤ 4096) (x : Fin T → Fin dq → B16) (hall : ∀ j c, (x j c).fin ∧ |(x j c).val| ≤ 2 ^ 20) (j : Fin T)
    (hj : PlainRow (x j)) : K.layer host.grp (layerOf vetoT units15) x j = x j :=
  quiet_of_chk vetoEnc_A vL1_A qchk15 host K hK hT x hall j hj

/-- **piece 7 of lemma G**: each of the layers 13, 14 and 15 leaves every plain row unchanged -/
theorem quiet_layer (host : Net Vq dq Hq Gq mq Fq) (K : Kernel) {base : ℝ} (hK : KernelRules K base host) {T : ℕ}
    (hT : T ≤ 4096) (x : Fin T → Fin dq → B16) (hall : ∀ j c, (x j c).fin ∧ |(x j c).val| ≤ 2 ^ 20) (j : Fin T)
    (hj : PlainRow (x j)) {us : List UnitP} (hus : us = units13 ∨ us = units14 ∨ us = units15) :
    K.layer host.grp (layerOf vetoT us) x j = x j := by
  rcases hus with rfl | rfl | rfl
  · exact quiet13 host K hK hT x hall j hj
  · exact quiet14 host K hK hT x hall j hj
  · exact quiet15 host K hK hT x hall j hj

end TM.Arith

#print axioms TM.Arith.quiet_layer
