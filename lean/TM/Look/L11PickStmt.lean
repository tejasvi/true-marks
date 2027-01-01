/-
TM.Look.L11PickStmt: the statements of the look-up heads' outputs at a MARK (layer 11), between the pick/zero part and the
assembly of P11.  At a MARK p after layer 10, the output of head f < 14 at dimension k < 37 (`hd11`) is `llVal lk k`: for a slot
holding the name n, lk = the value v of the (unique) record of n before p, if there is one; for an empty slot 0.
-/
import TM.Look.L11Kinds

set_option maxRecDepth 100000

open NetSem NetSem2

namespace TM.Look.L11

/-- the value the look-up head of a slot returns at dimension k for the look-up result lk: 127/2048 at the found column and at
the value bits of v that are 1 -/
noncomputable def llVal (lk : Option ℕ) (k : Fin 37) : ℝ :=
  match lk with
  | some v => if k.val = 0 ∨ bcdN v ((k.val - 1) / 4) ((k.val - 1) % 4) = true then 127 / 2048 else 0
  | none => 0

/-- the setting at a MARK p: the host facts, the file's YES and GIVEN rows, the kernel rules, a text of the shape, the stream x
after the parse (ParseOK) and the stream y after layer 10 (Stream10) -/
structure AtMark (host : Net Vq dq Hq Gq mq Fq) (rowE : Fin Vq → Fin dq → B16) (K : Kernel)
    (parse : List (Fin Vq) → Option (TM.System1.Line Nm)) {T : ℕ} (ts : Fin T → Fin Vq) (x y : Fin T → Fin dq → B16)
    (p : Fin T) : Prop where
  hf : HostFacts host rowE
  yes : YesRows rowE
  kr : KernelRules K 1000000 host
  shape : Shape q4 ts
  px : ParseOK host parse rowE ts x
  s10 : Stream10 parse ts x y
  mark : ts p = q4.MARK

/-- **the head of a named slot**: slot f of the MARK p holds the name n; no two YES or GIVEN positions carry a record of n; lk is
the value of the record of n before p, if any: then head f returns llVal lk at every dimension k < 37 -/
def HeadNamed : Prop :=
  ∀ (host : Net Vq dq Hq Gq mq Fq) (rowE : Fin Vq → Fin dq → B16) (K : Kernel)
    (parse : List (Fin Vq) → Option (TM.System1.Line Nm)) (T : ℕ) (ts : Fin T → Fin Vq) (x y : Fin T → Fin dq → B16)
    (p : Fin T), AtMark host rowE K parse ts x y p → ∀ (f : Fin 14) (n : Nm),
    (∀ b : Fin 22, at' (x p) (cCode f b) = sv (codeBit n b)) →
    (∀ q q' : Fin T, (ts q = q4.YES ∨ ts q = q4.GIVEN) → (ts q' = q4.YES ∨ ts q' = q4.GIVEN) → ∀ v v' : ℕ,
      recAt parse ts q = some (n, v) → recAt parse ts q' = some (n, v') → q = q') →
    ∀ lk : Option ℕ, (∀ v, lk = some v ↔ ∃ q : Fin T, q < p ∧ (ts q = q4.YES ∨ ts q = q4.GIVEN) ∧ recAt parse ts q = some (n, v)) →
    ∀ k : Fin 37, (hd11 K host.grp y (hF f) p (dK k)).val = llVal lk k

/-- **the head of an empty slot**: slot f of the MARK p holds no code: head f returns 0 at every dimension k < 37 -/
def HeadEmpty : Prop :=
  ∀ (host : Net Vq dq Hq Gq mq Fq) (rowE : Fin Vq → Fin dq → B16) (K : Kernel)
    (parse : List (Fin Vq) → Option (TM.System1.Line Nm)) (T : ℕ) (ts : Fin T → Fin Vq) (x y : Fin T → Fin dq → B16)
    (p : Fin T), AtMark host rowE K parse ts x y p → ∀ f : Fin 14,
    (∀ b : Fin 22, at' (x p) (cCode f b) = 0) → ∀ k : Fin 37, (hd11 K host.grp y (hF f) p (dK k)).val = 0

end TM.Look.L11
