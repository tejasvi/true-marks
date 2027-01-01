/-
NetSem.Kernel: a Qwen3-type transformer (RMSNorm, rotary positions, QK-norm, grouped-query softmax attention, SwiGLU) on
bfloat16 bit patterns.  What the hardware returns is NOT fixed: a `Kernel` is any family of functions, and `Kernel.Ok` is the short
contract that the theorems assume.  Order of additions, tiling, fused operations and tie-breaking are all left open.
-/
import NetSem.B16

open scoped BigOperators
open B16

namespace NetSem

/-- positions inside one attention head: first half / second half, and the index of the rotary pair -/
abbrev HD (m : ℕ) := Fin 2 × Fin m

/-- The arithmetic of one machine with fixed software and fixed settings (number of threads, batch shape, ...): what its kernels return.
Every operation sees whole tables, so the rounding of one entry may depend on everything else in the call.  The operations are functions:
the same call gives the same bits.  Two networks are always compared on the same `Kernel`; another number of threads can be another one. -/
structure Kernel where
  /-- matrix times every row of a table (linear layer without bias) -/
  lin  : ∀ {T : ℕ} {ι κ : Type} [Fintype κ], (ι → κ → B16) → (Fin T → κ → B16) → Fin T → ι → B16
  /-- `x / sqrt(mean x^2 + eps)`, row by row -/
  rms  : ∀ {I κ : Type} [Fintype κ], (I → κ → B16) → I → κ → B16
  /-- entrywise product -/
  mul  : ∀ {I : Type}, (I → B16) → (I → B16) → I → B16
  /-- entrywise sum (residual connections) -/
  add  : ∀ {I : Type}, (I → B16) → (I → B16) → I → B16
  /-- entrywise SiLU -/
  silu : ∀ {I : Type}, (I → B16) → I → B16
  /-- rotary position embedding -/
  rope : ∀ {T H m : ℕ}, (Fin H → Fin T → HD m → B16) → Fin H → Fin T → HD m → B16
  /-- causal scaled dot-product attention, per head -/
  attn : ∀ {T H : ℕ} {κ : Type} [Fintype κ], (Fin H → Fin T → κ → B16) → (Fin H → Fin T → κ → B16) →
    (Fin H → Fin T → κ → B16) → Fin H → Fin T → κ → B16

/-! ### exact reference values -/

/-- the exact root mean square used by the norms -/
noncomputable def rho (eps : ℝ) {κ : Type} [Fintype κ] (x : κ → B16) : ℝ :=
  Real.sqrt ((∑ c, (x c).val ^ 2) / Fintype.card κ + eps)

/-- number of non-zero summands -/
noncomputable def nnz {κ : Type} [Fintype κ] (f : κ → ℝ) : ℕ := by
  classical exact (Finset.univ.filter fun j => f j ≠ 0).card

/-- not subnormal: zero, or at least 2^-126 in size.  Some matrix units treat smaller numbers as zero. -/
def Nrm (a : B16) : Prop := a.val = 0 ∨ (2:ℝ) ^ (-126:ℤ) ≤ |a.val|

/-- What the sum of the products `w j * x j` may be before the final rounding, with 24-bit accumulation in any order, with or without
treating subnormal numbers as zero: close to the exact sum; zero when all products are zero; and exactly the sum when the products are
whole multiples of one power of two that fit into 24 bits and no factor is subnormal.  (`SumTree.lean`: true for every order of addition.)
The contract asks for it only for the matrix shapes of the network, see `Sh`. -/
structure LinVal {κ : Type} [Fintype κ] (w x : κ → B16) (t : ℝ) : Prop where
  err : |t - ∑ j, (w j).val * (x j).val| ≤ nnz (fun j => (w j).val * (x j).val) *
      ((2:ℝ) ^ (-23 : ℤ) * ∑ j, |(w j).val * (x j).val| + (2:ℝ) ^ (-123 : ℤ)) + (2:ℝ) ^ (-126 : ℤ) * ∑ j, (|(w j).val| + |(x j).val|)
  zero : (∀ j, (w j).val * (x j).val = 0) → t = 0
  exact : ∀ e : ℤ, -126 ≤ e → (∀ j, (w j).val * (x j).val = 0 ∨ (Nrm (w j) ∧ Nrm (x j))) →
    (∀ j, ∃ z : ℤ, (w j).val * (x j).val = z * (2:ℝ) ^ e) → ∑ j, |(w j).val * (x j).val| ≤ (2:ℝ) ^ (24:ℤ) * (2:ℝ) ^ e →
    t = ∑ j, (w j).val * (x j).val

/-- frequency of rotary pair `f` -/
noncomputable def theta (base : ℝ) (m : ℕ) (f : Fin m) : ℝ := base ^ (-((f : ℝ) / m))

/-- the exact rotation at position `p` -/
noncomputable def ropeR (base : ℝ) {m : ℕ} (x : HD m → ℝ) (p : ℕ) : HD m → ℝ := fun i =>
  if i.1 = 0 then x (0, i.2) * Real.cos (p * theta base m i.2) - x (1, i.2) * Real.sin (p * theta base m i.2)
  else x (1, i.2) * Real.cos (p * theta base m i.2) + x (0, i.2) * Real.sin (p * theta base m i.2)

/-- the exact attention score of the stored vectors -/
noncomputable def score {κ : Type} [Fintype κ] (q k : κ → B16) : ℝ := (∑ f, (q f).val * (k f).val) / Real.sqrt (Fintype.card κ)

/-- `n` is one of the lengths `Ns` that the norms of the network have, and at most 1024 -/
def Sz (Ns : Finset ℕ) (n : ℕ) : Prop := n ≤ 1024 ∧ n ∈ Ns

/-- A matrix with outputs `ι` and terms `κ` has one of the shapes `Ws` (outputs, terms) of the matrices of the network, and at most 1024 terms.
The contract is asked only for these shapes, because bf16 matrix products were seen to round partial sums to 8 bits on an A100 in some other shapes:
with an odd number of terms from 291 on, and even with 16 terms if there are 2, 4 or 6 outputs and at most 16 rows. -/
def Sh (Ws : Finset (ℕ × ℕ)) (ι κ : Type) [Fintype ι] [Fintype κ] : Prop := Fintype.card κ ≤ 1024 ∧ (Fintype.card ι, Fintype.card κ) ∈ Ws

/-- The contract.  Each field is a statement about one operation that can be tested on real hardware.  `eps` is the constant of the norms,
`base` the rotary base, `m0` half the head size of the network, `Pmax` the number of positions at which the rotation has to be accurate,
`Ws` the shapes of its matrices, `Ns` the lengths of its norms.
The attention clauses speak only about at most 262144 positions and tables without infinities or NaN. -/
structure Kernel.Ok (K : Kernel) (eps base : ℝ) (m0 Pmax : ℕ) (Ws : Finset (ℕ × ℕ)) (Ns : Finset ℕ) : Prop where
  add_ok : ∀ {I : Type} (x y : I → B16) (i : I), (x i).fin → (y i).fin → |(x i).val + (y i).val| ≤ (2:ℝ) ^ (120:ℤ) →
    IsRound ((x i).val + (y i).val) (K.add x y i)
  mul_ok : ∀ {I : Type} (x y : I → B16) (i : I), (x i).fin → (y i).fin → |(x i).val * (y i).val| ≤ (2:ℝ) ^ (120:ℤ) →
    IsRound ((x i).val * (y i).val) (K.mul x y i)
  lin_ok : ∀ {T : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] (w : ι → κ → B16) (x : Fin T → κ → B16) (p : Fin T) (i : ι),
    Sh Ws ι κ → (∀ j, (w i j).fin) → (∀ j, (x p j).fin) → ∑ j, |(w i j).val * (x p j).val| ≤ (2:ℝ) ^ (120:ℤ) →
    ∃ t, LinVal (w i) (x p) t ∧ IsRound t (K.lin w x p i)
  rms_ok : ∀ {I κ : Type} [Fintype κ] (x : I → κ → B16) (i : I), Sz Ns (Fintype.card κ) → (∀ c, (x i c).fin) →
    (∀ c, |(x i c).val| ≤ (2:ℝ) ^ (56:ℤ)) → ∀ c, ∃ t, |t - (x i c).val / rho eps (x i)| ≤ (2:ℝ) ^ (-14:ℤ) * |(x i c).val / rho eps (x i)| ∧ IsRound t (K.rms x i c)
  silu_neg : ∀ {I : Type} (x : I → B16) (i : I), (x i).fin → (x i).val ≤ -128 → (K.silu x i).fin ∧ (K.silu x i).val = 0
  silu_zero : ∀ {I : Type} (x : I → B16) (i : I), (x i).fin → (x i).val = 0 → (K.silu x i).fin ∧ (K.silu x i).val = 0
  silu_pos : ∀ {I : Type} (x : I → B16) (i : I), (x i).fin → 128 ≤ (x i).val → (K.silu x i).fin ∧ (K.silu x i).val = (x i).val
  silu_bd : ∀ {I : Type} (x : I → B16) (i : I), (x i).fin → (K.silu x i).fin ∧ |(K.silu x i).val| ≤ |(x i).val| + 1
  rope_bd : ∀ {T H m : ℕ} (x : Fin H → Fin T → HD m → B16) (a : Fin H) (p : Fin T), (∀ f, (x a p f).fin) →
    (∀ f, |(x a p f).val| ≤ (2:ℝ) ^ (40:ℤ)) → ∀ f, (K.rope x a p f).fin ∧
    |(K.rope x a p f).val| ≤ 5 / 4 * (|(x a p (0, f.2)).val| + |(x a p (1, f.2)).val|) + (2:ℝ) ^ (-130:ℤ)
  rope_ok : ∀ {T H : ℕ} (x : Fin H → Fin T → HD m0 → B16) (a : Fin H) (p : Fin T), p.val < Pmax → (∀ f, (x a p f).fin) →
    (∀ f, |(x a p f).val| ≤ (2:ℝ) ^ (40:ℤ)) → ∀ f, |(K.rope x a p f).val - ropeR base (fun f => (x a p f).val) p f| ≤
      3 / 256 * (|(x a p (0, f.2)).val| + |(x a p (1, f.2)).val|) + (2:ℝ) ^ (-130:ℤ)
  attn_bd : ∀ {T H : ℕ} {κ : Type} [Fintype κ] (q k v : Fin H → Fin T → κ → B16), Fintype.card κ = 2 * m0 →
    Fintype.card κ ≤ 1024 → T ≤ 262144 →
    (∀ a j f, (q a j f).fin ∧ |(q a j f).val| ≤ (2:ℝ) ^ (40:ℤ)) → (∀ a j f, (k a j f).fin ∧ |(k a j f).val| ≤ (2:ℝ) ^ (40:ℤ)) →
    (∀ a j f, (v a j f).fin ∧ |(v a j f).val| ≤ (2:ℝ) ^ (100:ℤ)) →
    ∀ (a : Fin H) (p : Fin T) (f : κ) (B : ℝ), (∀ j ≤ p, |(v a j f).val| ≤ B) → (K.attn q k v a p f).fin ∧ |(K.attn q k v a p f).val| ≤ 2 * B
  attn_pick : ∀ {T H : ℕ} {κ : Type} [Fintype κ] (q k v : Fin H → Fin T → κ → B16), Fintype.card κ = 2 * m0 →
    Fintype.card κ ≤ 1024 → T ≤ 262144 →
    (∀ a j f, (q a j f).fin ∧ |(q a j f).val| ≤ (2:ℝ) ^ (40:ℤ)) → (∀ a j f, (k a j f).fin ∧ |(k a j f).val| ≤ (2:ℝ) ^ (40:ℤ)) →
    (∀ a j f, (v a j f).fin ∧ |(v a j f).val| ≤ (2:ℝ) ^ (100:ℤ)) →
    ∀ (a : Fin H) (p js : Fin T), js ≤ p → (∀ j ≤ p, ∑ f, |(q a p f).val * (k a j f).val| ≤ 4096 * Real.sqrt (Fintype.card κ)) →
    (∀ j ≤ p, j ≠ js → score (q a p) (k a j) + 200 ≤ score (q a p) (k a js)) →
    ∀ f, Nrm (v a js f) → (K.attn q k v a p f).fin ∧ (K.attn q k v a p f).val = (v a js f).val

/-! ### the network -/

/-- the weights of one decoder layer: width `d`, `H` heads, `G` key/value groups, head size `2*m`, `F` hidden units -/
structure Layer (d H G m F : ℕ) where
  n1 : Fin d → B16
  q  : Fin H × HD m → Fin d → B16
  k  : Fin G × HD m → Fin d → B16
  v  : Fin G × HD m → Fin d → B16
  o  : Fin d → Fin H × HD m → B16
  qn : HD m → B16
  kn : HD m → B16
  n2 : Fin d → B16
  g  : Fin F → Fin d → B16
  u  : Fin F → Fin d → B16
  dn : Fin d → Fin F → B16

/-- a decoder-only language model with vocabulary size `V`; `grp` says which key/value group a head uses -/
structure Net (V d H G m F : ℕ) where
  grp : Fin H → Fin G
  emb : Fin V → Fin d → B16
  layers : List (Layer d H G m F)
  fnorm : Fin d → B16
  head : Fin V → Fin d → B16

variable {V d H G m F T : ℕ}

/-- RMSNorm with a weight vector: `weight * (x * rsqrt(mean x^2 + eps))` -/
def Kernel.norm (K : Kernel) {I κ : Type} [Fintype κ] (w : κ → B16) (x : I → κ → B16) : I → κ → B16 :=
  fun i c => K.mul (fun ic : I × κ => w ic.2) (fun ic => K.rms x ic.1 ic.2) (i, c)

/-- residual addition -/
def Kernel.res (K : Kernel) (x y : Fin T → Fin d → B16) : Fin T → Fin d → B16 :=
  fun p c => K.add (fun i : Fin T × Fin d => x i.1 i.2) (fun i => y i.1 i.2) (p, c)

/-- queries after QK-norm and rotation, from the normalised stream `a` -/
def Kernel.qRows (K : Kernel) (L : Layer d H G m F) (a : Fin T → Fin d → B16) : Fin H → Fin T → HD m → B16 :=
  K.rope (fun h p f => K.norm L.qn (fun (i : Fin H × Fin T) f => K.lin L.q a i.2 (i.1, f)) (h, p) f)

/-- keys after QK-norm and rotation -/
def Kernel.kRows (K : Kernel) (L : Layer d H G m F) (a : Fin T → Fin d → B16) : Fin G → Fin T → HD m → B16 :=
  K.rope (fun h p f => K.norm L.kn (fun (i : Fin G × Fin T) f => K.lin L.k a i.2 (i.1, f)) (h, p) f)

/-- values, repeated for every head of a group -/
def Kernel.vRows (K : Kernel) (grp : Fin H → Fin G) (L : Layer d H G m F) (a : Fin T → Fin d → B16) : Fin H → Fin T → HD m → B16 :=
  fun h p f => K.lin L.v a p (grp h, f)

/-- outputs of the attention heads -/
def Kernel.heads (K : Kernel) (grp : Fin H → Fin G) (L : Layer d H G m F) (a : Fin T → Fin d → B16) : Fin H → Fin T → HD m → B16 :=
  K.attn (K.qRows L a) (fun h => K.kRows L a (grp h)) (K.vRows grp L a)

/-- the attention part of a layer (before the residual addition) -/
def Kernel.attnPart (K : Kernel) (grp : Fin H → Fin G) (L : Layer d H G m F) (x : Fin T → Fin d → B16) : Fin T → Fin d → B16 :=
  K.lin L.o (fun p (i : Fin H × HD m) => K.heads grp L (K.norm L.n1 x) i.1 p i.2)

/-- hidden units of the MLP: `silu(gate) * up` -/
def Kernel.hidden (K : Kernel) (L : Layer d H G m F) (b : Fin T → Fin d → B16) : Fin T → Fin F → B16 :=
  fun p j => K.mul (K.silu (fun i : Fin T × Fin F => K.lin L.g b i.1 i.2)) (fun i : Fin T × Fin F => K.lin L.u b i.1 i.2) (p, j)

/-- the MLP part of a layer (before the residual addition) -/
def Kernel.mlpPart (K : Kernel) (L : Layer d H G m F) (x : Fin T → Fin d → B16) : Fin T → Fin d → B16 :=
  K.lin L.dn (K.hidden L (K.norm L.n2 x))

/-- one decoder layer -/
def Kernel.layer (K : Kernel) (grp : Fin H → Fin G) (L : Layer d H G m F) (x : Fin T → Fin d → B16) : Fin T → Fin d → B16 :=
  K.res (K.res x (K.attnPart grp L x)) (K.mlpPart L (K.res x (K.attnPart grp L x)))

/-- from the residual stream after the embedding to the logits -/
def Kernel.tail (K : Kernel) (N : Net V d H G m F) (x : Fin T → Fin d → B16) : Fin T → Fin V → B16 :=
  K.lin N.head (K.norm N.fnorm (N.layers.foldl (fun y L => K.layer N.grp L y) x))

/-- all logits of the network on a token sequence -/
def Kernel.logits (K : Kernel) (N : Net V d H G m F) (ts : Fin T → Fin V) : Fin T → Fin V → B16 :=
  K.tail N (fun p => N.emb (ts p))

/-- the edit: one more layer in front, and a new input row for the marker token.  Nothing else changes. -/
def Net.edit (N : Net V d H G m F) (A : Layer d H G m F) (M : Fin V) (blank : Fin d → B16) : Net V d H G m F :=
  { N with layers := A :: N.layers, emb := fun t => if t = M then blank else N.emb t }

/-- If the added layer hands on the residual stream bit for bit, the edited network has the logits of the original, bit for bit.
No property of the hardware is needed for this step. -/
theorem logits_edit (K : Kernel) (N : Net V d H G m F) (A : Layer d H G m F) (M : Fin V) (blank : Fin d → B16)
    (ts : Fin T → Fin V) (hM : ∀ p, ts p ≠ M)
    (hid : K.layer N.grp A (fun p => N.emb (ts p)) = fun p => N.emb (ts p)) :
    K.logits (N.edit A M blank) ts = K.logits N ts := by
  have h1 : (fun p => (N.edit A M blank).emb (ts p)) = fun p => N.emb (ts p) := by
    funext p; simp [Net.edit, hM p]
  unfold Kernel.logits
  rw [h1]
  unfold Kernel.tail
  simp only [Net.edit, List.foldl_cons, hid]

end NetSem
