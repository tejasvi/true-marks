/-
NetSem2.Contract: contract v2, for the matrix shapes of real models.
Stage one's contract (NetSem.Kernel, `Kernel.Ok`) asked for accurate 24-bit sums only for the toy's shapes.  Contract v2 asks, for every
shape of a real model: the sum before the last rounding is within 2^-8 of the sum of the sizes of the products (what 24-bit accumulation in
any order gives for up to 65536 terms; on GPUs this needs PyTorch's allow_bf16_reduced_precision_reduction = False, because with bfloat16
partial sums long products were measured 15% off), and it is exact when every partial sum fits into 8 bits.  The other clauses are those of stage one, for any
length up to 65536 entries in a norm and any number of terms up to 131072 in a matrix product.
The network (layers, embedding, attention, MLP) is stage one's `NetSem.Kernel` definition, unchanged.
-/
import NetSem.Kernel

open scoped BigOperators
open B16 NetSem

namespace NetSem2

/-- What the sum of the products `w j * x j` may be before the final rounding (any order and grouping of the additions; subnormal numbers
may be flushed to zero): within 2^-8 of the sum of the sizes of the products; zero when every product is zero; exact when the products are
whole multiples of one power of two (not below 2^-126, no subnormal factor) whose sizes add up to at most 2^8 units, because then every
partial sum is a bfloat16 number. -/
structure LinVal8 {κ : Type} [Fintype κ] (w x : κ → B16) (t : ℝ) : Prop where
  err : |t - ∑ j, (w j).val * (x j).val| ≤ (2:ℝ) ^ (-8:ℤ) * ∑ j, |(w j).val * (x j).val| +
      (2:ℝ) ^ (-126:ℤ) * ∑ j, (|(w j).val| + |(x j).val|) + (2:ℝ) ^ (-126:ℤ)
  zero : (∀ j, (w j).val * (x j).val = 0) → t = 0
  exact : ∀ e : ℤ, -126 ≤ e → (∀ j, (w j).val * (x j).val = 0 ∨ (Nrm (w j) ∧ Nrm (x j))) →
    (∀ j, ∃ z : ℤ, (w j).val * (x j).val = z * (2:ℝ) ^ e) → ∑ j, |(w j).val * (x j).val| ≤ (2:ℝ) ^ (8:ℤ) * (2:ℝ) ^ e →
    t = ∑ j, (w j).val * (x j).val

theorem val_zero16 : B16.val 0#16 = 0 := by simp [B16.val, B16.ival, B16.mag, B16.ex, B16.fr, B16.neg]

/-- `n` is one of the norm lengths `Ns` of the network, and at most 65536 -/
def Sz2 (Ns : Finset ℕ) (n : ℕ) : Prop := n ≤ 65536 ∧ n ∈ Ns

/-- a matrix with outputs `ι` and terms `κ` has one of the shapes `Ws` (outputs, terms) of the network, and at most 131072 terms -/
def Sh2 (Ws : Finset (ℕ × ℕ)) (ι κ : Type) [Fintype ι] [Fintype κ] : Prop := Fintype.card κ ≤ 131072 ∧ (Fintype.card ι, Fintype.card κ) ∈ Ws

end NetSem2

namespace NetSem
open NetSem2

/-- Contract v2.  `eps`: constant of the norms; `m0`: half the head size; `Tmax`: longest sequence the attention clause speaks about;
`Ws`: matrix shapes of the network (outputs, terms); `Ns`: lengths of its norms.  Each field can be tested on real hardware. -/
structure Kernel.Ok2 (K : Kernel) (eps : ℝ) (m0 Tmax : ℕ) (Ws : Finset (ℕ × ℕ)) (Ns : Finset ℕ) : Prop where
  add_ok : ∀ {I : Type} (x y : I → B16) (i : I), (x i).fin → (y i).fin → |(x i).val + (y i).val| ≤ (2:ℝ) ^ (120:ℤ) →
    IsRound ((x i).val + (y i).val) (K.add x y i)
  /-- IEEE rounding to nearest: plus zero plus a zero is plus zero -/
  add_pz : ∀ {I : Type} (x y : I → B16) (i : I), x i = 0#16 → (y i).fin → (y i).val = 0 → K.add x y i = 0#16
  mul_ok : ∀ {I : Type} (x y : I → B16) (i : I), (x i).fin → (y i).fin → |(x i).val * (y i).val| ≤ (2:ℝ) ^ (120:ℤ) →
    IsRound ((x i).val * (y i).val) (K.mul x y i)
  lin_ok : ∀ {T : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] (w : ι → κ → B16) (x : Fin T → κ → B16) (p : Fin T) (i : ι),
    Sh2 Ws ι κ → (∀ j, (w i j).fin) → (∀ j, (x p j).fin) → ∑ j, |(w i j).val * (x p j).val| ≤ (2:ℝ) ^ (120:ℤ) →
    ∃ t, LinVal8 (w i) (x p) t ∧ IsRound t (K.lin w x p i)
  rms_ok : ∀ {I κ : Type} [Fintype κ] (x : I → κ → B16) (i : I), Sz2 Ns (Fintype.card κ) → (∀ c, (x i c).fin) →
    (∀ c, |(x i c).val| ≤ (2:ℝ) ^ (56:ℤ)) → ∀ c, ∃ t, |t - (x i c).val / rho eps (x i)| ≤ (2:ℝ) ^ (-10:ℤ) * |(x i c).val / rho eps (x i)| ∧
      IsRound t (K.rms x i c)
  silu_neg : ∀ {I : Type} (x : I → B16) (i : I), (x i).fin → (x i).val ≤ -128 → (K.silu x i).fin ∧ (K.silu x i).val = 0
  silu_zero : ∀ {I : Type} (x : I → B16) (i : I), (x i).fin → (x i).val = 0 → (K.silu x i).fin ∧ (K.silu x i).val = 0
  silu_pos : ∀ {I : Type} (x : I → B16) (i : I), (x i).fin → 128 ≤ (x i).val → (K.silu x i).fin ∧ (K.silu x i).val = (x i).val
  silu_bd : ∀ {I : Type} (x : I → B16) (i : I), (x i).fin → (K.silu x i).fin ∧ |(K.silu x i).val| ≤ |(x i).val| + 1
  rope_bd : ∀ {T H m : ℕ} (x : Fin H → Fin T → HD m → B16) (a : Fin H) (p : Fin T), (∀ f, (x a p f).fin) →
    (∀ f, |(x a p f).val| ≤ (2:ℝ) ^ (40:ℤ)) → ∀ f, (K.rope x a p f).fin ∧
    |(K.rope x a p f).val| ≤ 5 / 4 * (|(x a p (0, f.2)).val| + |(x a p (1, f.2)).val|) + (2:ℝ) ^ (-130:ℤ)
  attn_bd : ∀ {T H : ℕ} {κ : Type} [Fintype κ] (q k v : Fin H → Fin T → κ → B16), Fintype.card κ = 2 * m0 →
    Fintype.card κ ≤ 1024 → T ≤ Tmax →
    (∀ a j f, (q a j f).fin ∧ |(q a j f).val| ≤ (2:ℝ) ^ (40:ℤ)) → (∀ a j f, (k a j f).fin ∧ |(k a j f).val| ≤ (2:ℝ) ^ (40:ℤ)) →
    (∀ a j f, (v a j f).fin ∧ |(v a j f).val| ≤ (2:ℝ) ^ (100:ℤ)) →
    ∀ (a : Fin H) (p : Fin T) (f : κ) (B : ℝ), (∀ j ≤ p, |(v a j f).val| ≤ B) → (K.attn q k v a p f).fin ∧ |(K.attn q k v a p f).val| ≤ 2 * B

end NetSem
