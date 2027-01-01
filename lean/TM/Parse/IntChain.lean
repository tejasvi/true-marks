/-
TM.Parse.IntChain: the integer rows of the parse at one MARK, as P2/P3 and P5 share them (proposal).

For the window win of a MARK (win p = the token p places before it, p = 1..32; Shape puts every MARK at position 32 or later), the
integer rows are z 0 = 0 (the MARK's input row: 1 at the anchors, +0 elsewhere) and z (l+1) = the integer model's step of layer
l+1 (TM.Parse.IntModel.stepI, as a whole number), with the units that fire: in layer 1 the class units of the window (fired1), in
layers 8 and 9 the name units of the selected places (firedS with featL8, featL9), in layers 2-7 none (no unit reads a head).
`Bs l` is the block data of layer l+1.

`ChainOK`: the regime of the integer model holds in each of the nine layers, the selection codes of layers 8 and 9 are one-hot
(SelOK, for the slots of the layer), and every real row in integer form with the last integer row is the `ParseRow` of the line.
P5 proves ChainOK at every MARK of a text of the shape (`LemmaP5`); P2/P3 prove that the real layers compute the chain.
-/
import TM.Parse.IntModel
import TM.Parse.Feat
import TM.Parse.MarkInt
import TM.Interface

namespace TM.Parse

open Cert TM TM.System1

/-- the units that fire in layer l+1 at the integer row z, for the window win -/
def firedAt (win : ℕ → ℕ) (l : ℕ) (z : ℕ → ℤ) : ℕ → Bool :=
  match l with
  | 0 => fired1 win
  | 7 => firedS featL8 win z
  | 8 => firedS featL9 win z
  | _ => fun _ => false

/-- the integer rows at a MARK: zAt Bs win 0 = 0, and zAt Bs win (l+1) = the model's step of layer l+1 (columns below 2560;
0 beyond) -/
def zAt (Bs : ℕ → BlockData) (win : ℕ → ℕ) : ℕ → ℕ → ℤ
  | 0 => fun _ => 0
  | l + 1 => fun c => if c < 2560 then ⌊stepI (Bs l) (zAt Bs win l) (firedAt win l (zAt Bs win l)) c⌋ else 0

/-- the selection codes of slot s are one-hot -/
def SelOK (z : ℕ → ℤ) (s : ℕ) : Prop :=
  (∀ c ∈ selCols.getD s [], z c = 0 ∨ z c = 1) ∧ ((selCols.getD s []).map z).sum = 1

/-- **the chain at one MARK**, for the window win and the line pl the interface holds -/
structure ChainOK (Bs : ℕ → BlockData) (vq : ℕ) (win : ℕ → ℕ) (pl : Option (Line Nm)) : Prop where
  regime : ∀ l < 9, Regime (Bs l) vq (zAt Bs win l) (firedAt win l (zAt Bs win l)) (zAt Bs win (l + 1))
  sel8 : ∀ s < 7, SelOK (zAt Bs win 7) s
  sel9 : ∀ s, 7 ≤ s → s < 14 → SelOK (zAt Bs win 8) s
  row : ∀ x : Fin dq → B16, IntRow x (fun c => zAt Bs win 9 c.val) → ParseRow pl x

/-- the window of the MARK at position j: the token p places before it (0 where there is none) -/
def winAt {T : ℕ} (ts : Fin T → Fin Vq) (j : ℕ) (p : ℕ) : ℕ :=
  if h : p ≤ j ∧ j - p < T then (ts ⟨j - p, h.2⟩).val else 0

/-- **P5's deliverable**: the chain holds at every MARK of a text of the shape -/
def LemmaP5 (Bs : ℕ → BlockData) (vq : ℕ) (parse : List (Fin Vq) → Option (Line Nm)) : Prop :=
  ∀ (T : ℕ) (ts : Fin T → Fin Vq), Shape q4 ts → ∀ j : Fin T, ts j = q4.MARK →
    ChainOK Bs vq (winAt ts j.val) (okParse parse (lineAt q4 ts j.val))

end TM.Parse
