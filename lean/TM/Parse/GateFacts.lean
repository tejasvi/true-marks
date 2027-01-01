/-
TM.Parse.GateFacts: **the gate facts that P uses** (P4): the class gates of layer 1 over the whole token table, stated at a MARK
from the row after the attention (the hand-over of P3, the joint paper's MarkIn).  Facts about the host that only P uses are
P's own hypothesis (Interface 1.2); this file states them, P4 proves them for the real host.

* `FeatC`, `featsOf`: the head features of a block: an o row c with one entry (head h, dimension k, a power of two 2^oe) whose
  value row (group h / 4, dimension k) has one entry, at the source column src.
* `MarkIn1`: the row y1 at the MARK p after the attention of layer 1: 1 at the anchors; at a feature column of head h, 2^oe times
  the normalised entry at src of the row h + 1 places before p when that row is not a MARK's (at least 2^-124 in size), +0 when it
  is a MARK's; +0 at every other column (the same fields as the joint paper's VC.TB.MarkIn).
* `GateFacts1`: at such a row, every class unit j of layer 1 (TM.Parse.Feat.featL1: unit, place, token) has a finite gate, exactly
  128 or at most -128, and 128 exactly when the token at its place is its token.
* `NormInS`, `GateFactsS`: the same for the name units of layers 8 and 9 (section below).

Correction (2027-01-01, agreed between P3 piece (3) and P4): in `NormInS.feat`, when the row at the selected place is a MARK's,
the copied feature is not +0 (a slot without an operand reads distance 32, which can be the previous MARK, whose codes are copied).
The MARK case now states the bound |yn c| <= 4 * 2^oe (the copied normalised MARK entry, z 2^-10 with |z| <= 256, is at most 1/4;
equality at the PAYLOAD source columns), in place of yn c = +0.
-/
import TM.Parse.IntModel
import TM.Parse.Feat
import TM.Parse.Data.L01
import TM.Parse.Data.L08
import TM.Parse.Data.L09
import TM.Interface

set_option maxRecDepth 100000

open B16 NetSem NetSem2

namespace TM.Parse

open Cert TM

/-- a head feature: output column, source column, output weight 2^oe, head -/
structure FeatC where
  col : Nat
  src : Nat
  oe : Int
  head : Nat
  deriving DecidableEq, Repr

/-- the exponent of a positive power-of-two bf16 pattern b -/
def pexp (b : Nat) : Int := ((b / 128 : Nat) : Int) - 127

/-- **the head features of a block** -/
def featsOf (B : BlockData) : List FeatC :=
  B.o.filterMap fun r => match r.rest with
    | [(i, b)] => match restOf B.v ((i / 128 / 4) * 128 + i % 128) with
      | some [(src, _)] => some ⟨r.i, src, pexp b, i / 128⟩
      | _ => none
    | _ => none

/-- **the row at a MARK after the attention of layer 1** (the hand-over of P3; VC.TB.MarkIn with anc = the ten anchors) -/
structure MarkIn1 (K : Kernel) {T : ℕ} (x y1 : Fin T → Fin 2560 → B16) (p : Fin T) (feats : List FeatC) (ordAt : Fin T → Prop) :
    Prop where
  anchor : ∀ c : Fin 2560, c.val ∈ anc → y1 p c = bv 16256
  feat : ∀ f ∈ feats, ∀ c : Fin 2560, c.val = f.col → ∀ js : Fin T, js.val + f.head + 1 = p.val →
    (ordAt js → ∃ hs : f.src < 2560, (y1 p c).fin ∧
      (y1 p c).val = (2:ℝ) ^ f.oe * (K.norm (fun _ => bv 16256) x js ⟨f.src, hs⟩).val ∧
      (2:ℝ) ^ (-124:ℤ) ≤ |(y1 p c).val|) ∧
    (¬ ordAt js → y1 p c = 0#16)
  rest : ∀ c : Fin 2560, c.val ∉ anc → (∀ f ∈ feats, f.col ≠ c.val) → y1 p c = 0#16

/-- the class unit j of layer 1 fires at the MARK p: the token at its place is its token -/
def fires1 {T : ℕ} (ordAt : Fin T → Prop) (tokAt : Fin T → Fin Vq) (p : Fin T) (j : ℕ) : Prop :=
  ∃ pl t, (j, pl, t) ∈ featL1 ∧ ∃ js : Fin T, js.val + pl = p.val ∧ ordAt js ∧ (tokAt js).val = t

/-- **the gate facts of layer 1**: at a MARK p (position 32 or later) whose row after the attention is the hand-over, and whose
earlier rows that are not a MARK's are the input rows of their tokens, every class unit's gate is finite, exactly 128 or at most
-128, and 128 exactly when the unit fires -/
def GateFacts1 (host : Net Vq dq Hq Gq mq Fq) (rowE : Fin Vq → Fin dq → B16) : Prop :=
  ∀ (K : Kernel) (eps base : ℝ) (Tmax Pmax : ℕ) (Ws : Finset (ℕ × ℕ)) (Ns : Finset ℕ),
    K.Ok3 eps base 64 Tmax Pmax Ws Ns → eps = 1 / 1000000 → Sz2 Ns 2560 → Sh2 Ws (Fin 9728) (Fin 2560) →
    ∀ (T : ℕ) (x y1 : Fin T → Fin 2560 → B16) (p : Fin T) (ordAt : Fin T → Prop) (tokAt : Fin T → Fin Vq),
      MarkIn1 K x y1 p (featsOf Data.L01.B) ordAt → 32 ≤ p.val →
      (∀ js, ordAt js → tokAt js ≠ q4.MARK ∧ x js = inRow host rowE (tokAt js)) →
      (∀ js, ordAt js → ∀ c, (x js c).fin ∧ |(x js c).val| ≤ (2:ℝ) ^ (56:ℤ)) →
      ∀ j : Fin 9728, (∃ pl t, (j.val, pl, t) ∈ featL1) →
        (K.lin (layerOf Data.L01.B Models.Qwen3_4B.vq 2560 32 8 64 9728).g (K.norm (fun _ => bv 16256) y1) p j).fin ∧
        ((K.lin (layerOf Data.L01.B Models.Qwen3_4B.vq 2560 32 8 64 9728).g (K.norm (fun _ => bv 16256) y1) p j).val = 128 ∨
          (K.lin (layerOf Data.L01.B Models.Qwen3_4B.vq 2560 32 8 64 9728).g (K.norm (fun _ => bv 16256) y1) p j).val ≤
            -128) ∧
        ((K.lin (layerOf Data.L01.B Models.Qwen3_4B.vq 2560 32 8 64 9728).g (K.norm (fun _ => bv 16256) y1) p j).val = 128 ↔
          fires1 ordAt tokAt p j.val)

/-! ## Layers 8 and 9: the name units of the slots

The gate of a name unit of slot s reads anchors, the features of its slot's head (the head h of the layer serves the slot
h + base, base = 0 in layer 8 and 7 in layer 9) and the first 31 selection columns of the slot (weight 2^19 each: 512 times the
slot's flag).  So the hand-over is stated on the normalised row at the MARK: 16 at the anchors, z_c 2^-10 at every column that is
no anchor and no feature column (z: the integer row before the layer), and at a feature column of head h 16 times 2^oe times the
normalised entry at src of the row selPlace z (h + base) places before the MARK when that row is not a MARK's, and at most
4 * 2^oe in size when it is (see the correction in the header). -/

/-- **the normalised row at a MARK after the attention of layer 8 or 9** (the hand-over of P3) -/
structure NormInS (K : Kernel) {T : ℕ} (x : Fin T → Fin 2560 → B16) (yn : Fin 2560 → B16) (p : Fin T) (feats : List FeatC)
    (base : ℕ) (ordAt : Fin T → Prop) (z : ℕ → ℤ) : Prop where
  anchor : ∀ c : Fin 2560, c.val ∈ anc → (yn c).fin ∧ (yn c).val = 16
  code : ∀ c : Fin 2560, c.val ∉ anc → (∀ f ∈ feats, f.col ≠ c.val) → (yn c).fin ∧ (yn c).val = (z c.val : ℝ) * (2:ℝ) ^ (-10:ℤ)
  feat : ∀ f ∈ feats, ∀ c : Fin 2560, c.val = f.col → ∀ js : Fin T, js.val + selPlace z (f.head + base) = p.val →
    (ordAt js → ∃ hs : f.src < 2560, (yn c).fin ∧
      (yn c).val = 16 * (2:ℝ) ^ f.oe * (K.norm (fun _ => bv 16256) x js ⟨f.src, hs⟩).val ∧
      (2:ℝ) ^ (-120:ℤ) ≤ |(yn c).val|) ∧
    (¬ ordAt js → (yn c).fin ∧ |(yn c).val| ≤ 4 * (2:ℝ) ^ f.oe)

/-- the name unit j (of tbl: unit, slot, token) fires at the MARK p: its slot has a selected place, and the token there is its
token -/
def firesS (tbl : List (Nat × Nat × Nat)) {T : ℕ} (ordAt : Fin T → Prop) (tokAt : Fin T → Fin Vq) (z : ℕ → ℤ) (p : Fin T)
    (j : ℕ) : Prop :=
  ∃ s t, (j, s, t) ∈ tbl ∧ flag z s = 1 ∧ ∃ js : Fin T, js.val + selPlace z s = p.val ∧ ordAt js ∧ (tokAt js).val = t

/-- **the gate facts of a slot layer** (B = Data.L08.B, tbl = featL8, base = 0; or Data.L09.B, featL9, 7): at a MARK p whose
normalised row after the attention is the hand-over, with an integer row z that is 0 on the veto's support and whose selection
codes of the layer's slots are one-hot, every name unit's gate is finite, exactly 128 or at most -128, and 128 exactly when the
unit fires -/
def GateFactsS (B : BlockData) (tbl : List (Nat × Nat × Nat)) (base : ℕ) (host : Net Vq dq Hq Gq mq Fq)
    (rowE : Fin Vq → Fin dq → B16) : Prop :=
  ∀ (K : Kernel) (eps base' : ℝ) (Tmax Pmax : ℕ) (Ws : Finset (ℕ × ℕ)) (Ns : Finset ℕ),
    K.Ok3 eps base' 64 Tmax Pmax Ws Ns → eps = 1 / 1000000 → Sz2 Ns 2560 → Sh2 Ws (Fin 9728) (Fin 2560) →
    ∀ (T : ℕ) (x y1 : Fin T → Fin 2560 → B16) (p : Fin T) (ordAt : Fin T → Prop) (tokAt : Fin T → Fin Vq) (z : ℕ → ℤ),
      NormInS K x (K.norm (fun _ => bv 16256) y1 p) p (featsOf B) base ordAt z → 32 ≤ p.val →
      (∀ c, Cert.fld Models.Qwen3_4B.vq c % 32768 ≠ 0 → z c = 0) → (∀ c, |z c| ≤ 2 ^ 60) →
      (∀ s, base ≤ s → s < base + 7 →
        (∀ c ∈ selCols.getD s [], z c = 0 ∨ z c = 1) ∧ ((selCols.getD s []).map z).sum = 1) →
      (∀ js, ordAt js → tokAt js ≠ q4.MARK ∧ x js = inRow host rowE (tokAt js)) →
      (∀ js, ordAt js → ∀ c, (x js c).fin ∧ |(x js c).val| ≤ (2:ℝ) ^ (56:ℤ)) →
      ∀ j : Fin 9728, (∃ s t, (j.val, s, t) ∈ tbl) →
        (K.lin (layerOf B Models.Qwen3_4B.vq 2560 32 8 64 9728).g (K.norm (fun _ => bv 16256) y1) p j).fin ∧
        ((K.lin (layerOf B Models.Qwen3_4B.vq 2560 32 8 64 9728).g (K.norm (fun _ => bv 16256) y1) p j).val = 128 ∨
          (K.lin (layerOf B Models.Qwen3_4B.vq 2560 32 8 64 9728).g (K.norm (fun _ => bv 16256) y1) p j).val ≤ -128) ∧
        ((K.lin (layerOf B Models.Qwen3_4B.vq 2560 32 8 64 9728).g (K.norm (fun _ => bv 16256) y1) p j).val = 128 ↔
          firesS tbl ordAt tokAt z p j.val)

/-- **the gate facts of P**: layer 1's class gates and the name gates of layers 8 and 9 -/
structure GateFacts (host : Net Vq dq Hq Gq mq Fq) (rowE : Fin Vq → Fin dq → B16) : Prop where
  l1 : GateFacts1 host rowE
  l8 : GateFactsS Data.L08.B featL8 0 host rowE
  l9 : GateFactsS Data.L09.B featL9 7 host rowE

end TM.Parse
