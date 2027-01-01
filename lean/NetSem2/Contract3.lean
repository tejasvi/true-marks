/-
NetSem2.Contract3: what exact computation inside the block needs, on top of contract v2 (`Kernel.Ok2`).
* the norm within 2^-16 (all real implementations compute it in float32; measured error about 2^-22): together with a finite check that the
  exact value is not within 2^-16 of a rounding boundary, the stored result of a designed row is known exactly;
* sums are exact when the products are whole multiples of one power of two whose sizes add up to at most 2^24 units (24-bit accumulation;
  on GPUs with PyTorch's allow_bf16_reduced_precision_reduction = False; measured exact);
* attention copies one value exactly when its score leads by 200 (stage one's clause, for the head size and lengths of the model);
* the rotation is accurate to 3/256 at the positions the block uses;
* products of at most 4096 terms are summed with 24-bit accuracy (`lin_fp32`).
Tested on A100, L4 and Intel AMX (results/contract3/REPORT.md): lin_exact24, attn_pick, rope_ok (Qwen3, positions < 40,960) and lin_fp32
hold; rms_tight failed only for results in the subnormal range, so it is stated for |x/rho| >= 2^-126. An exact "same value" clause
(all positions near the top score carry one value) was tested and is FALSE on every fast attention path (flash, efficient, cuDNN,
eager): it is not part of the contract; the approximate form `attn_near` (one bf16 step) holds on every path.
-/
import NetSem2.Contract

open scoped BigOperators
open B16 NetSem

namespace NetSem

structure Kernel.Ok3 (K : Kernel) (eps base : ℝ) (m0 Tmax Pmax : ℕ) (Ws : Finset (ℕ × ℕ)) (Ns : Finset ℕ) : Prop extends
    K.Ok2 eps m0 Tmax Ws Ns where
  rms_tight : ∀ {I κ : Type} [Fintype κ] (x : I → κ → B16) (i : I), NetSem2.Sz2 Ns (Fintype.card κ) → (∀ c, (x i c).fin) →
    (∀ c, |(x i c).val| ≤ (2:ℝ) ^ (56:ℤ)) → ∀ c, (2:ℝ) ^ (-126:ℤ) ≤ |(x i c).val / rho eps (x i)| →
      ∃ t, |t - (x i c).val / rho eps (x i)| ≤ (2:ℝ) ^ (-16:ℤ) * |(x i c).val / rho eps (x i)| ∧ IsRound t (K.rms x i c)
  lin_exact24 : ∀ {T : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] (w : ι → κ → B16) (x : Fin T → κ → B16) (p : Fin T) (i : ι),
    NetSem2.Sh2 Ws ι κ → (∀ j, (w i j).fin) → (∀ j, (x p j).fin) → ∀ e : ℤ, -126 ≤ e →
    (∀ j, (w i j).val * (x p j).val = 0 ∨ (Nrm (w i j) ∧ Nrm (x p j))) →
    (∀ j, ∃ z : ℤ, (w i j).val * (x p j).val = z * (2:ℝ) ^ e) → ∑ j, |(w i j).val * (x p j).val| ≤ (2:ℝ) ^ (24:ℤ) * (2:ℝ) ^ e →
    ∑ j, |(w i j).val * (x p j).val| ≤ (2:ℝ) ^ (120:ℤ) → IsRound (∑ j, (w i j).val * (x p j).val) (K.lin w x p i)
  rope_ok : ∀ {T H : ℕ} (x : Fin H → Fin T → HD m0 → B16) (a : Fin H) (p : Fin T), p.val < Pmax → (∀ f, (x a p f).fin) →
    (∀ f, |(x a p f).val| ≤ (2:ℝ) ^ (40:ℤ)) → ∀ f, |(K.rope x a p f).val - ropeR base (fun f => (x a p f).val) p f| ≤
      3 / 256 * (|(x a p (0, f.2)).val| + |(x a p (1, f.2)).val|) + (2:ℝ) ^ (-130:ℤ)
  attn_pick : ∀ {T H : ℕ} {κ : Type} [Fintype κ] (q k v : Fin H → Fin T → κ → B16), Fintype.card κ = 2 * m0 →
    Fintype.card κ ≤ 1024 → T ≤ Tmax →
    (∀ a j f, (q a j f).fin ∧ |(q a j f).val| ≤ (2:ℝ) ^ (40:ℤ)) → (∀ a j f, (k a j f).fin ∧ |(k a j f).val| ≤ (2:ℝ) ^ (40:ℤ)) →
    (∀ a j f, (v a j f).fin ∧ |(v a j f).val| ≤ (2:ℝ) ^ (100:ℤ)) →
    ∀ (a : Fin H) (p js : Fin T), js ≤ p → (∀ j ≤ p, ∑ f, |(q a p f).val * (k a j f).val| ≤ 4096 * Real.sqrt (Fintype.card κ)) →
    (∀ j ≤ p, j ≠ js → score (q a p) (k a j) + 200 ≤ score (q a p) (k a js)) →
    ∀ f, Nrm (v a js f) → (K.attn q k v a p f).fin ∧ (K.attn q k v a p f).val = (v a js f).val
  /-- attention returns a shared value to within one bf16 step (2^-7 relative) when every position within 200 of the top score carries
  that value vector (tested on A100, L4, Intel, all paths, flag False: largest error one step) -/
  attn_near : ∀ {T H : ℕ} {κ : Type} [Fintype κ] (q k v : Fin H → Fin T → κ → B16), Fintype.card κ = 2 * m0 →
    Fintype.card κ ≤ 1024 → T ≤ Tmax →
    (∀ a j f, (q a j f).fin ∧ |(q a j f).val| ≤ (2:ℝ) ^ (40:ℤ)) → (∀ a j f, (k a j f).fin ∧ |(k a j f).val| ≤ (2:ℝ) ^ (40:ℤ)) →
    (∀ a j f, (v a j f).fin ∧ |(v a j f).val| ≤ (2:ℝ) ^ (100:ℤ)) →
    ∀ (a : Fin H) (p js : Fin T), js ≤ p → (∀ j ≤ p, ∑ f, |(q a p f).val * (k a j f).val| ≤ 4096 * Real.sqrt (Fintype.card κ)) →
    (∀ j ≤ p, score (q a p) (k a j) ≤ score (q a p) (k a js)) →
    (∀ j ≤ p, score (q a p) (k a js) < score (q a p) (k a j) + 200 → ∀ f, v a j f = v a js f) →
    ∀ f, ((v a js f).val = 0 ∨ (2:ℝ) ^ (-100:ℤ) ≤ |(v a js f).val|) →
      (K.attn q k v a p f).fin ∧ |(K.attn q k v a p f).val - (v a js f).val| ≤ (2:ℝ) ^ (-7:ℤ) * |(v a js f).val| + (2:ℝ) ^ (-120:ℤ)
  /-- attention returns zero when every position within 200 of the top score has a zero value in that component (tested on A100, L4,
  Intel, all paths, flag False: never a nonzero result; A100 flash can return -0, so only the value is claimed) -/
  attn_zero : ∀ {T H : ℕ} {κ : Type} [Fintype κ] (q k v : Fin H → Fin T → κ → B16), Fintype.card κ = 2 * m0 →
    Fintype.card κ ≤ 1024 → T ≤ Tmax →
    (∀ a j f, (q a j f).fin ∧ |(q a j f).val| ≤ (2:ℝ) ^ (40:ℤ)) → (∀ a j f, (k a j f).fin ∧ |(k a j f).val| ≤ (2:ℝ) ^ (40:ℤ)) →
    (∀ a j f, (v a j f).fin ∧ |(v a j f).val| ≤ (2:ℝ) ^ (100:ℤ)) →
    ∀ (a : Fin H) (p js : Fin T), js ≤ p → (∀ j ≤ p, ∑ f, |(q a p f).val * (k a j f).val| ≤ 4096 * Real.sqrt (Fintype.card κ)) →
    (∀ j ≤ p, score (q a p) (k a j) ≤ score (q a p) (k a js)) →
    ∀ f, (∀ j ≤ p, score (q a p) (k a js) < score (q a p) (k a j) + 200 → (v a j f).val = 0) →
      (K.attn q k v a p f).fin ∧ (K.attn q k v a p f).val = 0
  /-- 24-bit accumulation for products of at most 4096 terms (stage one's LinVal.err): the error before the last rounding is at most
  nnz * (2^-23 * sum |products| + 2^-123) + 2^-126 * sum (|w| + |x|) -/
  lin_fp32 : ∀ {T : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] (w : ι → κ → B16) (x : Fin T → κ → B16) (p : Fin T) (i : ι),
    NetSem2.Sh2 Ws ι κ → Fintype.card κ ≤ 4096 → (∀ j, (w i j).fin) → (∀ j, (x p j).fin) →
    ∑ j, |(w i j).val * (x p j).val| ≤ (2:ℝ) ^ (120:ℤ) →
    ∃ t, |t - ∑ j, (w i j).val * (x p j).val| ≤ nnz (fun j => (w i j).val * (x p j).val) *
        ((2:ℝ) ^ (-23:ℤ) * ∑ j, |(w i j).val * (x p j).val| + (2:ℝ) ^ (-123:ℤ)) + (2:ℝ) ^ (-126:ℤ) * ∑ j, (|(w i j).val| + |(x p j).val|) ∧
      IsRound t (K.lin w x p i)

end NetSem
