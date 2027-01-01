/-
NetSem2.Net2: the added block and the model around it.
* The block is one decoder layer of stage one's type (`NetSem.Layer`), with QK-norm (Qwen3, `qk = true`, definitionally stage one's
  `Kernel.layer`) or without it (Llama, Mistral, Phi: `qk = false`).
* The model is seen from its embedding: a table of input rows and ANY function `rest` from the sequence of rows to the logits.  `rest` stands
  for all original layers, the final norm and the head, of any architecture (dense, mixture of experts, sliding windows, ...).  It is a
  function: the same rows give the same bits (one machine, fixed settings).
* The patch: new input rows for the trigger tokens (all other rows as before), and the block between the embedding and `rest`.
-/
import NetSem2.Contract

open scoped BigOperators
open B16 NetSem

namespace NetSem2

variable {V d H G m F T : ℕ}

end NetSem2

namespace NetSem

variable {V d H G m F T : ℕ}

/-- QK-norm when `qk` is true, nothing otherwise -/
def Kernel.qkn (K : Kernel) (qk : Bool) {I : Type} (w : HD m → B16) (y : I → HD m → B16) : I → HD m → B16 :=
  if qk then K.norm w y else y

/-- queries after the optional QK-norm and the rotation -/
def Kernel.qRowsG (K : Kernel) (qk : Bool) (L : Layer d H G m F) (a : Fin T → Fin d → B16) : Fin H → Fin T → HD m → B16 :=
  K.rope (fun h p f => K.qkn qk L.qn (fun (i : Fin H × Fin T) f => K.lin L.q a i.2 (i.1, f)) (h, p) f)

/-- keys after the optional QK-norm and the rotation -/
def Kernel.kRowsG (K : Kernel) (qk : Bool) (L : Layer d H G m F) (a : Fin T → Fin d → B16) : Fin G → Fin T → HD m → B16 :=
  K.rope (fun h p f => K.qkn qk L.kn (fun (i : Fin G × Fin T) f => K.lin L.k a i.2 (i.1, f)) (h, p) f)

def Kernel.headsG (K : Kernel) (qk : Bool) (grp : Fin H → Fin G) (L : Layer d H G m F) (a : Fin T → Fin d → B16) :
    Fin H → Fin T → HD m → B16 :=
  K.attn (K.qRowsG qk L a) (fun h => K.kRowsG qk L a (grp h)) (K.vRows grp L a)

def Kernel.attnPartG (K : Kernel) (qk : Bool) (grp : Fin H → Fin G) (L : Layer d H G m F) (x : Fin T → Fin d → B16) :
    Fin T → Fin d → B16 :=
  K.lin L.o (fun p (i : Fin H × HD m) => K.headsG qk grp L (K.norm L.n1 x) i.1 p i.2)

/-- one decoder layer, with (`qk = true`) or without QK-norm -/
def Kernel.layerG (K : Kernel) (qk : Bool) (grp : Fin H → Fin G) (L : Layer d H G m F) (x : Fin T → Fin d → B16) : Fin T → Fin d → B16 :=
  K.res (K.res x (K.attnPartG qk grp L x)) (K.mlpPart L (K.res x (K.attnPartG qk grp L x)))

/-- with QK-norm the layer is stage one's Qwen3 layer -/
theorem layerG_true (K : Kernel) (grp : Fin H → Fin G) (L : Layer d H G m F) (x : Fin T → Fin d → B16) :
    K.layerG true grp L x = K.layer grp L x := rfl

end NetSem

namespace NetSem2

variable {V d H G m F T : ℕ}

/-- A language model seen from its embedding: input rows, and any function from the rows to the logits. -/
structure Model (V d : ℕ) where
  emb : Fin V → Fin d → B16
  rest : ∀ {T : ℕ}, (Fin T → Fin d → B16) → Fin T → Fin V → B16

/-- all logits of the model on a token sequence -/
def Model.logits (N : Model V d) {T : ℕ} (ts : Fin T → Fin V) : Fin T → Fin V → B16 := N.rest (fun p => N.emb (ts p))

/-- The patched model: tokens outside `ord` (the trigger tokens) get the rows `rows`, every other row stays; the block `blk` runs between
the embedding and the rest. -/
def Model.patch (N : Model V d) (blk : ∀ {T : ℕ}, (Fin T → Fin d → B16) → Fin T → Fin d → B16) (ord : Fin V → Prop) [DecidablePred ord]
    (rows : Fin V → Fin d → B16) : Model V d where
  emb := fun t => if ord t then N.emb t else rows t
  rest := fun x => N.rest (blk x)

/-- If the block hands on the rows of a sequence of ordinary tokens bit for bit, the patched model gives the original logits, bit for bit,
whatever the rest of the model is. -/
theorem patch_logits (N : Model V d) (blk : ∀ {T : ℕ}, (Fin T → Fin d → B16) → Fin T → Fin d → B16) (ord : Fin V → Prop) [DecidablePred ord]
    (rows : Fin V → Fin d → B16) (ts : Fin T → Fin V) (hord : ∀ p, ord (ts p))
    (hid : blk (fun p => N.emb (ts p)) = fun p => N.emb (ts p)) :
    (N.patch blk ord rows).logits ts = N.logits ts := by
  have h1 : (fun p => (N.patch blk ord rows).emb (ts p)) = fun p => N.emb (ts p) := by
    funext p; simp [Model.patch, hord p]
  show N.rest (blk (fun p => (N.patch blk ord rows).emb (ts p))) = N.rest (fun p => N.emb (ts p))
  rw [h1, hid]

end NetSem2
