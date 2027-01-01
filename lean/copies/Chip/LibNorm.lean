/-
Chip.LibNorm: the two norms of the published code, line by line, in 32 bits.  The main proof uses a rule for them (`NormRule`, `NormRuleG`); here it is proven from the single operations.  The sum of the squares is a sum like every
other one in these files: nothing more is asked of it.  Every operation has the limits of the format (`Lim`).
The code: `Qwen3_5RMSNorm` and `Qwen3_5RMSNormGated` (modeling_qwen3_5.py of transformers 5.27.1).
-/
import Chip.LibOp
import Chip.FloatSay

open scoped BigOperators

namespace Chip

/-! ### the definitions -/

/-- **What stands for `1 / d`** where the code divides all entries of a tensor by one number `d`.  Either the library divides; then this is the true inverse, and only the quotient is rounded.  Or it multiplies with the inverse of `d`
rounded to 32 bits, as PyTorch does on a graphics card for a number of the program; then the inverse is rounded, and the product again. -/
def OneOver (d c : ℚ) : Prop := c = 1 / d ∨ Ieee32 (1 / d) c

/-- the squares of the `N` numbers of a vector -/
def squares (N : ℕ) (x : ℕ → ℚ) : List ℚ := (List.range N).map fun k => x k * x k

/-- **The lines that make the factor of a norm**, the same in both classes: `torch.rsqrt(x.pow(2).mean(-1, keepdim=True) + eps)`.  `x`: a vector of `N` numbers; `s`: the sum of its squares; `c` stands for `1 / N`; `m`: the mean;
`e`: the 32-bit number for `eps`; `t`: the argument of the inverse root; `f`: the factor. -/
structure FactorLines (L : Lib) (N : ℕ) (x : ℕ → ℚ) (f s c m e t : ℚ) : Prop where
  /-- `x.pow(2)`, and the sum in `.mean(-1, keepdim=True)`, in any order.  A square may be rounded before it is added, and below the range it may become 0.  This does happen: after a long tool call a counter of `2 ^ -80` stands in the
  stream, and its square becomes 0. -/
  sum : Sum32 (Lim Op32) (squares N x) s
  /-- the division in `mean`: by `N`, or with the rounded inverse of `N` … -/
  inv : OneOver N c
  /-- … and its result -/
  mean : Lim Ieee32 (s * c) m
  /-- `self.eps`, which is `1e-6` -/
  eps : Ieee32 (1 / 10 ^ 6) e
  /-- `... + self.eps` -/
  add : Lim Ieee32 (m + e) t
  /-- `torch.rsqrt(...)` -/
  root : f = L.rsqrt t

/-- `f` is the factor that the code finds for the vector `x` -/
def LibFactor (L : Lib) (N : ℕ) (x : ℕ → ℚ) (f : ℚ) : Prop := ∃ s c m e t, FactorLines L N x f s c m e t

/-- **The lines for one entry in `Qwen3_5RMSNorm`**, the norm before each half of a layer and behind the last layer.  `f`: the factor of the vector; `g`: the stored weight; `x`, `nx`: the entry and its result, in 16 bits. -/
structure EntryLines (f g x nx p w q : ℚ) : Prop where
  /-- `x * torch.rsqrt(...)` -/
  scale : Lim Ieee32 (x * f) p
  /-- `1.0 + self.weight.float()` -/
  gain : Lim Ieee32 (1 + g) w
  /-- `output * (1.0 + self.weight.float())` -/
  prod : Lim Ieee32 (p * w) q
  /-- `output.type_as(x)` -/
  out : Round16 q nx

/-- **`Qwen3_5RMSNorm` as the code does it**: the vector `x` of `N` numbers goes to `nx`; `g`: the stored weights. -/
def LibNormG (L : Lib) (N : ℕ) (g x nx : ℕ → ℚ) : Prop := ∃ f, LibFactor L N x f ∧ ∀ k, k < N → ∃ p w q, EntryLines f (g k) (x k) (nx k) p w q

/-- the same norm in a machine layer, where the stored weights are 0 -/
def LibNorm (L : Lib) (N : ℕ) (x nx : ℕ → ℚ) : Prop := LibNormG L N (fun _ => 0) x nx

/-- **The lines for one entry in `Qwen3_5RMSNormGated`**, the norm inside a recurrent layer, up to the product with the gate.  `f`: the factor of the vector; `w`: the stored weight; `x`, `y`: the entry and its result, in 16 bits. -/
structure InnerLines (f w x y p a : ℚ) : Prop where
  /-- `hidden_states = hidden_states * torch.rsqrt(variance + self.variance_epsilon)` -/
  scale : Lim Ieee32 (x * f) p
  /-- `hidden_states.to(input_dtype)` -/
  short : Round16 p a
  /-- `hidden_states = self.weight * ...`: 16 bits times 16 bits, with a result in 16 bits -/
  weight : Round16 (w * a) y

/-- **`Qwen3_5RMSNormGated` as the code does it**, up to the product with the gate: the vector `x` of `N` numbers goes to `y`; `w`: the stored weights. -/
def LibNormIn (L : Lib) (N : ℕ) (w x y : ℕ → ℚ) : Prop := ∃ f, LibFactor L N x f ∧ ∀ k, k < N → ∃ p a, InnerLines f (w k) (x k) (y k) p a

/-! ### one operation -/

theorem Ieee32.between {a b : ℚ} (h : Ieee32 a b) (h0 : 0 ≤ a) : a * (1 - 1 / 2 ^ 24) ≤ b ∧ b ≤ a * (1 + 1 / 2 ^ 24) := by
  obtain ⟨h1, h2⟩ := abs_le.mp h.close
  rw [abs_of_nonneg h0, div_eq_mul_one_div] at h1 h2
  constructor <;> linarith

theorem OneOver.between {d c : ℚ} (h : OneOver d c) (h0 : 0 ≤ d) : 1 / d * (1 - 1 / 2 ^ 24) ≤ c ∧ c ≤ 1 / d * (1 + 1 / 2 ^ 24) := by
  have i : 0 ≤ 1 / d := div_nonneg zero_le_one h0
  rcases h with rfl | h
  · constructor <;> linarith
  · exact h.between i

/-- the error of a product, from the errors of its factors -/
theorem close_mul {a b p w u v : ℚ} (h1 : |p - a| ≤ |a| * u) (h2 : |w - b| ≤ |b| * v) : |p * w - a * b| ≤ |a * b| * (u + v + u * v) := by
  have w1 : |w| ≤ |b| * (1 + v) := by have := abs_add_le (w - b) b; rw [sub_add_cancel] at this; linarith
  have s1 : |p - a| * |w| ≤ |a| * u * (|b| * (1 + v)) := mul_le_mul h1 w1 (abs_nonneg _) ((abs_nonneg _).trans h1)
  have s2 : |a| * |w - b| ≤ |a| * (|b| * v) := mul_le_mul_of_nonneg_left h2 (abs_nonneg a)
  calc |p * w - a * b| = |(p - a) * w + a * (w - b)| := by congr 1; ring
    _ ≤ |(p - a) * w| + |a * (w - b)| := abs_add_le _ _
    _ = |p - a| * |w| + |a| * |w - b| := by rw [abs_mul, abs_mul]
    _ ≤ |a| * u * (|b| * (1 + v)) + |a| * (|b| * v) := add_le_add s1 s2
    _ = |a * b| * (u + v + u * v) := by rw [abs_mul]; ring

/-! ### the factor -/

theorem range_sum (N : ℕ) (p : ℕ → ℚ) : ((List.range N).map p).sum = ∑ k ∈ Finset.range N, p k := by
  induction N with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

/-- the sum of up to 4,096 squares is right to one part in 2,047, and up to a tiny number -/
theorem squares_right {N : ℕ} (hN : N ≤ 4096) {x : ℕ → ℚ} {s : ℚ} (h : Sum32 (Lim Op32) (squares N x) s) (hX : ∑ k ∈ Finset.range N, x k ^ 2 ≤ 2 ^ 126) :
    |s - ∑ k ∈ Finset.range N, x k ^ 2| ≤ (∑ k ∈ Finset.range N, x k ^ 2 + 1 / 2 ^ 89) * (1 / 2047) := by
  have e1 : (squares N x).sum = ∑ k ∈ Finset.range N, x k ^ 2 := by
    unfold squares; rw [range_sum]; exact Finset.sum_congr rfl fun k _ => (pow_two _).symm
  have e2 : ((squares N x).map abs).sum = ∑ k ∈ Finset.range N, x k ^ 2 := by
    rw [← e1]; congr 1
    refine (List.map_congr_left fun t ht => ?_).trans (List.map_id _)
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp ht
    exact abs_of_nonneg (mul_self_nonneg _)
  have n0 : nz (squares N x) ≤ N := by unfold nz; refine (List.length_filter_le _ _).trans ?_; unfold squares; rw [List.length_map, List.length_range]
  have a := h.closeL (by rw [e2]; exact hX) ((n0.trans hN).trans (by norm_num))
  unfold sizesL at a
  rw [e1, e2] at a
  have n1 : (nz (squares N x) : ℚ) ≤ 4096 := by exact_mod_cast n0.trans hN
  have n2 : (nz (squares N x) : ℚ) * (1 / 2 ^ 23) ≤ 1 / 2048 := by
    rw [show (1 : ℚ) / 2 ^ 23 = 1 / 2048 * (1 / 4096) by norm_num]; linarith
  have n3 : (nz (squares N x) : ℚ) / 2 ^ 101 ≤ 1 / 2 ^ 89 := by rw [div_le_iff₀ (by positivity)]; exact n1.trans (by norm_num)
  have c := pow_bound (u := 1 / 2 ^ 23) (n := nz (squares N x)) (by norm_num) (by linarith)
  have d : 1 / (1 - (nz (squares N x) : ℚ) * (1 / 2 ^ 23)) ≤ 1 + 1 / 2047 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have X0 : 0 ≤ ∑ k ∈ Finset.range N, x k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  rw [mul_comm]
  exact a.trans (mul_le_mul (by linarith) (by linarith) (add_nonneg X0 (by positivity)) (by norm_num))

/-- **The factor is right**: its square times the mean of the squares (plus `10 ^ -6`) is 1 to one part in 2,000, when the squares do not add up to more than `2 ^ 126`. -/
theorem LibFactor.square {L : Lib} {N : ℕ} {x : ℕ → ℚ} {f : ℚ} (h : LibFactor L N x f) (hN : N ≤ 4096) (hX : ∑ k ∈ Finset.range N, x k ^ 2 ≤ 2 ^ 126) :
    0 < f ∧ |f ^ 2 * ((∑ k ∈ Finset.range N, x k ^ 2) / N + 1 / 10 ^ 6) - 1| ≤ 1 / 2000 := by
  obtain ⟨s, c, m, e, t, h⟩ := h
  have tot := squares_right hN h.sum hX
  have X0 : 0 ≤ ∑ k ∈ Finset.range N, x k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  rw [div_eq_mul_one_div]
  generalize ∑ k ∈ Finset.range N, x k ^ 2 = X at *
  obtain ⟨s1, s2⟩ := abs_le.mp tot
  have n0 : (0 : ℚ) ≤ 1 / N := div_nonneg zero_le_one (Nat.cast_nonneg N)
  have n1 : (1 : ℚ) / N ≤ 1 := by
    rcases Nat.eq_zero_or_pos N with rfl | h0
    · simp
    · exact div_le_one_of_le₀ (by exact_mod_cast h0) (Nat.cast_nonneg N)
  obtain ⟨c1, c2⟩ := h.inv.between (Nat.cast_nonneg N)
  generalize (1 : ℚ) / N = n at *
  have B0 := mul_nonneg X0 n0
  have B1 : X * n ≤ 2 ^ 126 := (mul_le_mul hX n1 n0 (by norm_num)).trans (by norm_num)
  have c0 : 0 ≤ c := le_trans (mul_nonneg n0 (by norm_num)) c1
  have c3 : c ≤ 2 := by norm_num at c2 ⊢; linarith
  have c4 : 1 / 2 ^ 89 * (1 / 2047) * c ≤ 1 / 2 ^ 89 * (1 / 2047) * 2 := mul_le_mul_of_nonneg_left c3 (by norm_num)
  -- the mean
  have p1 : X * n * ((1 - 1 / 2047) * (1 - 1 / 2 ^ 24)) - 1 / 2 ^ 98 ≤ s * c := by
    have a : X * (1 - 1 / 2047) * (n * (1 - 1 / 2 ^ 24)) ≤ X * (1 - 1 / 2047) * c := mul_le_mul_of_nonneg_left c1 (mul_nonneg X0 (by norm_num))
    have b : X * (1 - 1 / 2047) * c ≤ (s + 1 / 2 ^ 89 * (1 / 2047)) * c := mul_le_mul_of_nonneg_right (by linarith) c0
    rw [add_mul] at b
    have e1 : X * n * ((1 - 1 / 2047) * (1 - 1 / 2 ^ 24)) = X * (1 - 1 / 2047) * (n * (1 - 1 / 2 ^ 24)) := by ring
    rw [e1]; norm_num at a b c4 ⊢; linarith
  have p2 : s * c ≤ X * n * ((1 + 1 / 2047) * (1 + 1 / 2 ^ 24)) + 1 / 2 ^ 98 := by
    have a : X * (1 + 1 / 2047) * c ≤ X * (1 + 1 / 2047) * (n * (1 + 1 / 2 ^ 24)) := mul_le_mul_of_nonneg_left c2 (mul_nonneg X0 (by norm_num))
    have b : (s - 1 / 2 ^ 89 * (1 / 2047)) * c ≤ X * (1 + 1 / 2047) * c := mul_le_mul_of_nonneg_right (by linarith) c0
    rw [sub_mul] at b
    have e1 : X * n * ((1 + 1 / 2047) * (1 + 1 / 2 ^ 24)) = X * (1 + 1 / 2047) * (n * (1 + 1 / 2 ^ 24)) := by ring
    rw [e1]; norm_num at a b c4 ⊢; linarith
  generalize X * n = B at *
  clear tot s1 s2 c1 c2 c4
  have hm := h.mean
  generalize s * c = y at *
  have y1 : |y| ≤ B * ((1 + 1 / 2047) * (1 + 1 / 2 ^ 24)) + 1 / 2 ^ 98 := by rw [abs_le]; constructor <;> norm_num at * <;> linarith
  obtain ⟨m1, m2⟩ := abs_le.mp (hm.near (y1.trans (by norm_num at B1 ⊢; linarith)))
  have y2 := div_le_div_of_nonneg_right y1 (show (0 : ℚ) ≤ 2 ^ 24 by norm_num)
  obtain ⟨e1, e2⟩ := h.eps.between (by norm_num)
  have me : 0 < m + e := by norm_num at *; linarith
  have me' : m + e ≤ 2 ^ 127 := by norm_num at *; linarith
  have ht := h.add.near (by rw [abs_of_pos me]; exact me')
  rw [abs_of_pos me] at ht
  obtain ⟨t1, t2⟩ := abs_le.mp ht
  -- the argument of the inverse root
  have up : t ≤ (B + 1 / 10 ^ 6) * (1 + 49 / 100000) := by norm_num at *; linarith
  have low : (B + 1 / 10 ^ 6) * (1 - 49 / 100000) ≤ t := by norm_num at *; linarith
  obtain ⟨f0, f1⟩ := L.rsqrt_close t (by norm_num at low ⊢; linarith)
  rw [← h.root] at f0 f1
  refine ⟨f0, ?_⟩
  obtain ⟨g1, g2⟩ := abs_le.mp f1
  have q0 : 0 ≤ f ^ 2 := sq_nonneg f
  have u1 := mul_le_mul_of_nonneg_left up q0
  have u2 := mul_le_mul_of_nonneg_left low q0
  rw [← mul_assoc] at u1 u2
  clear p1 p2 y1 y2 m1 m2 e1 e2 t1 t2 ht up low
  rw [abs_le]
  constructor <;> norm_num at * <;> linarith

/-- **A better factor for the rule.**  The rule asks for some factor that is right to one part in 4,096 and near which all results lie.  The factor of the code need not be one: in a sum of thousands of squares the errors can all go the
same way.  But a factor between it and the true one is. -/
theorem factor_between {f M : ℚ} (f0 : 0 < f) (h : |f ^ 2 * M - 1| ≤ 1 / 2000) :
    ∃ f', 0 < f' ∧ |f' ^ 2 * M - 1| ≤ 1 / 4096 ∧ (∀ v y, |y - v * f| ≤ |v * f| / 2 ^ 20 → |y - v * f'| ≤ |v * f'| / 4096) ∧ ∀ v, |v * f'| ≤ 2 * |v * f| ∧ |v * f| ≤ 2 * |v * f'| := by
  obtain ⟨z, hz⟩ : ∃ z, z = f ^ 2 * M - 1 := ⟨_, rfl⟩
  rw [← hz] at h
  obtain ⟨z1, z2⟩ := abs_le.mp h
  have r0 : 0 < 1 - z / 3 := by linarith
  refine ⟨f * (1 - z / 3), mul_pos f0 r0, ?_, fun v y hy => ?_, fun v => ?_⟩
  · have e : (f * (1 - z / 3)) ^ 2 * M - 1 = z * (1 / 3 - 5 / 9 * z + z ^ 2 / 9) := by
      have : (f * (1 - z / 3)) ^ 2 * M = (f ^ 2 * M) * (1 - z / 3) ^ 2 := by ring
      rw [this, show f ^ 2 * M = 1 + z by linarith]; ring
    rw [e, abs_mul]
    have b : |1 / 3 - 5 / 9 * z + z ^ 2 / 9| ≤ 2 / 5 := by
      have a := sq_le_sq' z1 z2
      have := sq_nonneg z
      norm_num at a
      rw [abs_le]; constructor <;> linarith
    calc |z| * |1 / 3 - 5 / 9 * z + z ^ 2 / 9| ≤ 1 / 2000 * (2 / 5) := mul_le_mul h b (abs_nonneg _) (by norm_num)
      _ ≤ 1 / 4096 := by norm_num
  · have e : v * (f * (1 - z / 3)) = v * f * (1 - z / 3) := by ring
    rw [e, abs_mul, abs_of_pos r0]
    have a0 := abs_nonneg (v * f)
    have a : |v * f - v * f * (1 - z / 3)| = |v * f| * (|z| / 3) := by
      rw [show v * f - v * f * (1 - z / 3) = v * f * (z / 3) by ring, abs_mul, abs_div, abs_of_pos (show (0 : ℚ) < 3 by norm_num)]
    have b := mul_le_mul_of_nonneg_left h a0
    have c := mul_le_mul_of_nonneg_left z2 a0
    have d : |y - v * f * (1 - z / 3)| ≤ |y - v * f| + |v * f - v * f * (1 - z / 3)| := abs_sub_le _ _ _
    rw [a] at d
    norm_num at *; linarith
  · rw [← mul_assoc, abs_mul (v * f), abs_of_pos r0]
    have a0 := abs_nonneg (v * f)
    have a := mul_le_mul_of_nonneg_left (show 1 - z / 3 ≤ 2 by linarith) a0
    have b := mul_le_mul_of_nonneg_left (show 1 / 2 ≤ 1 - z / 3 by linarith) a0
    constructor <;> linarith

/-- numbers that differ by at most a factor 2 are both 0, or both of about the same size -/
theorem range_double {x y a b : ℚ} (h : x = 0 ∨ a ≤ |x| ∧ |x| ≤ b) (h1 : |x| ≤ 2 * |y|) (h2 : |y| ≤ 2 * |x|) : y = 0 ∨ a / 2 ≤ |y| ∧ |y| ≤ 2 * b := by
  rcases h with rfl | ⟨h3, h4⟩
  · left; rw [abs_zero, mul_zero] at h2; exact abs_nonpos_iff.mp h2
  · right; constructor <;> linarith
theorem part_half {A u : ℚ} (h0 : 0 ≤ A) (h : u ≤ 1 / 2) : A * u ≤ A / 2 := by have := mul_le_mul_of_nonneg_left h h0; linarith
theorem div_half {A d : ℚ} (h0 : 0 ≤ A) (h : 2 ≤ d) : A / d ≤ A / 2 := div_le_div_of_nonneg_left h0 (by norm_num) h
theorem double_of_close {x y : ℚ} (h : |y - x| ≤ |x| / 2) : |x| ≤ 2 * |y| ∧ |y| ≤ 2 * |x| := by
  have a : |x| ≤ |y| + |y - x| := by have := abs_sub y (y - x); rwa [sub_sub_cancel] at this
  have b : |y| ≤ |y - x| + |x| := by simpa using abs_add_le (y - x) x
  have := abs_nonneg x
  constructor <;> linarith

/-! ### the rules -/

/-- an entry that is 0, or whose factor `1 + g` is 0, gives 0 -/
theorem EntryLines.zero {f g x nx p w q : ℚ} (l : EntryLines f g x nx p w q) (h : x = 0 ∨ 1 + g = 0) : nx = 0 := by
  have b := l.prod
  have z : p * w = 0 := by
    rcases h with h | h
    · have a := l.scale
      rw [h, zero_mul] at a
      rw [a.none, zero_mul]
    · have a := l.gain
      rw [h] at a
      rw [a.none, mul_zero]
  rw [z] at b
  rw [l.out.inside (Or.inl b.none), b.none, round8_zero]

/-- **The rule for norms holds**: what the code computes for a vector of up to 4,096 numbers follows `NormRuleG`, the rule that the main proof uses. -/
theorem LibNormG.rule {L : Lib} {N : ℕ} {g x nx : ℕ → ℚ} (h : LibNormG L N g x nx) (hN : N ≤ 4096 := by norm_num) : NormRuleG L.arith N g x nx := by
  intro hX
  obtain ⟨f, hf, h⟩ := h
  obtain ⟨f0, f1⟩ := hf.square hN hX
  obtain ⟨f', g0, g1, g2, g3⟩ := factor_between f0 f1
  refine ⟨f', g0, g1, fun k hk hin => ?_⟩
  obtain ⟨p, w, q, l⟩ := h k hk
  rcases hin with h0 | ⟨i1, i2, i3⟩
  · refine ⟨0, ?_, by rw [h0]; simp⟩
    rw [l.zero ((mul_eq_zero.mp h0).imp (fun h => (mul_eq_zero.mp h).resolve_right (ne_of_gt g0)) id)]; exact round8_zero.symm
  have e : x k * f' * (1 + g k) = x k * (1 + g k) * f' := by ring
  have i : x k * f * (1 + g k) = x k * (1 + g k) * f := by ring
  rw [e] at i3 ⊢
  -- the operations stay in range, one after the other
  have r1 := range_double i1 (g3 (x k)).1 (g3 (x k)).2
  have a := (l.scale.inside (r1.imp id fun h => ⟨le_trans (by norm_num) h.1, h.2.trans (by norm_num)⟩)).close
  have b := (l.gain.inside i2.inRange).close
  rw [div_eq_mul_one_div] at a b
  have d := close_mul a b
  rw [i] at d
  have V0 := abs_nonneg (x k * (1 + g k) * f)
  have r2 := range_double i3 (g3 (x k * (1 + g k))).1 (g3 (x k * (1 + g k))).2
  obtain ⟨d1, d2⟩ := double_of_close (x := x k * (1 + g k) * f) (y := p * w) (d.trans (part_half V0 (by norm_num)))
  have r3 := range_double r2 d1 d2
  have c := (l.prod.inside (r3.imp id fun h => ⟨le_trans (by norm_num) h.1, h.2.trans (by norm_num)⟩)).close
  obtain ⟨d3, d4⟩ := double_of_close (c.trans (div_half (abs_nonneg _) (by norm_num)))
  have r4 := range_double r3 d3 d4
  refine ⟨q, l.out.inside (r4.imp id fun h => ⟨le_trans (by norm_num) h.1, h.2.trans (by norm_num)⟩), g2 _ _ ?_⟩
  rw [div_eq_mul_one_div] at c
  have j : |p * w| ≤ |x k * (1 + g k) * f| * (1 + (1 / 2 ^ 24 + 1 / 2 ^ 24 + 1 / 2 ^ 24 * (1 / 2 ^ 24))) := by
    have := abs_add_le (p * w - x k * (1 + g k) * f) (x k * (1 + g k) * f); rw [sub_add_cancel] at this; linarith
  have k' : |q - x k * (1 + g k) * f| ≤ |q - p * w| + |p * w - x k * (1 + g k) * f| := abs_sub_le _ _ _
  clear r1 r2 r3 r4 d1 d2 d3 d4 i1 i2 i3 hX
  norm_num at *; linarith

/-- the norm of a machine layer -/
theorem LibNorm.rule {L : Lib} {N : ℕ} {x nx : ℕ → ℚ} (h : LibNorm L N x nx) (hN : N ≤ 4096 := by norm_num) : NormRule L.arith N x nx := by
  intro hX
  obtain ⟨f, f0, f1, h⟩ := LibNormG.rule h hN hX
  refine ⟨f, f0, f1, fun k hk hin => ?_⟩
  obtain ⟨y, y1, y2⟩ := h k hk (Or.inr ⟨hin, by rw [add_zero]; exact wellIn_mid (by norm_num) (by norm_num), by rw [add_zero, mul_one]; exact hin⟩)
  rw [add_zero, mul_one] at y2; exact ⟨y, y1, y2⟩

theorem round8_twice (y : ℚ) : round8 (round8 y) = round8 y := by
  have := roundP_exact (p := 8) (by norm_num) (round8_bits y)
  rwa [roundP_eight] at this

/-- **The norm inside a recurrent layer** follows the rule too; its stored weights are 1. -/
theorem LibNormIn.rule {L : Lib} {N : ℕ} {x y : ℕ → ℚ} (h : LibNormIn L N (fun _ => 1) x y) (hN : N ≤ 4096 := by norm_num) : NormRule L.arith N x y := by
  intro hX
  obtain ⟨f, hf, h⟩ := h
  obtain ⟨f0, f1⟩ := hf.square hN hX
  obtain ⟨f', g0, g1, g2, g3⟩ := factor_between f0 f1
  refine ⟨f', g0, g1, fun k hk hin => ?_⟩
  obtain ⟨p, a, l⟩ := h k hk
  have r1 := range_double hin (g3 (x k)).1 (g3 (x k)).2
  have c := (l.scale.inside (r1.imp id fun h => ⟨le_trans (by norm_num) h.1, h.2.trans (by norm_num)⟩)).close
  have X0 := abs_nonneg (x k * f)
  obtain ⟨d1, d2⟩ := double_of_close (c.trans (div_half X0 (by norm_num)))
  have r2 := range_double r1 d1 d2
  have e1 := l.short.inside (r2.imp id fun h => ⟨le_trans (by norm_num) h.1, h.2.trans (by norm_num)⟩)
  have c1 := roundP_close 8 p
  rw [roundP_eight, ← e1] at c1
  obtain ⟨d3, d4⟩ := double_of_close (c1.trans (div_half (abs_nonneg p) (by norm_num)))
  have r3 := range_double r2 d3 d4
  have e2 := l.weight
  rw [one_mul] at e2
  have e2 := e2.inside (r3.imp id fun h => ⟨le_trans (by norm_num) h.1, h.2.trans (by norm_num)⟩)
  refine ⟨p, by rw [e2, e1, round8_twice]; rfl, g2 _ _ (c.trans (div_le_div_of_nonneg_left X0 (by norm_num) (by norm_num)))⟩

/-! ### entries that are 0, and weights that do not matter there -/

theorem LibNormG.zero {L : Lib} {N : ℕ} {g x nx : ℕ → ℚ} (h : LibNormG L N g x nx) {k : ℕ} (hk : k < N) (h0 : x k = 0) : nx k = 0 := by
  obtain ⟨f, _, h⟩ := h
  obtain ⟨p, w, q, l⟩ := h k hk
  exact l.zero (Or.inl h0)

theorem LibNorm.zero {L : Lib} {N : ℕ} {x nx : ℕ → ℚ} (h : LibNorm L N x nx) {k : ℕ} (hk : k < N) (h0 : x k = 0) : nx k = 0 := LibNormG.zero h hk h0

/-- a stored weight counts only where the vector is not 0 -/
theorem LibNormG.plain {L : Lib} {N : ℕ} {g x nx : ℕ → ℚ} (h : LibNormG L N g x nx) (h0 : ∀ k, k < N → g k = 0 ∨ x k = 0) : LibNorm L N x nx := by
  have z := fun k hk => h.zero (k := k) hk
  obtain ⟨f, hf, h⟩ := h
  refine ⟨f, hf, fun k hk => ?_⟩
  rcases h0 k hk with e | e
  · obtain ⟨p, w, q, l⟩ := h k hk
    rw [e] at l; exact ⟨p, w, q, l⟩
  · refine ⟨0, 1, 0, ⟨?_, ?_, ?_, by rw [z k hk e, ← round8_zero]; exact round16_round 0⟩⟩
    · rw [e, zero_mul]; exact lim_same bits24_zero
    · rw [add_zero]; exact lim_same ⟨1, 0, by norm_num, by simp⟩
    · rw [zero_mul]; exact lim_same bits24_zero

/-! ### results exist -/

theorem libFactor_exists (L : Lib) (N : ℕ) (x : ℕ → ℚ) : ∃ f, LibFactor L N x f :=
  ⟨_, _, _, _, _, _, ⟨sumLeft_lim _, Or.inl rfl, lim32_op _, ieee32_round _, lim32_op _, rfl⟩⟩

/-- for every vector and all weights the code has a result -/
theorem libNormG_exists (L : Lib) (N : ℕ) (g x : ℕ → ℚ) : ∃ nx, LibNormG L N g x nx := by
  obtain ⟨f, hf⟩ := libFactor_exists L N x
  exact ⟨fun k => round8 (lim32 (lim32 (x k * f) * lim32 (1 + g k))), f, hf, fun k _ => ⟨_, _, _, ⟨lim32_op _, lim32_op _, lim32_op _, round16_round _⟩⟩⟩
theorem libNorm_exists (L : Lib) (N : ℕ) (x : ℕ → ℚ) : ∃ nx, LibNorm L N x nx := libNormG_exists L N _ x
theorem libNormIn_exists (L : Lib) (N : ℕ) (w x : ℕ → ℚ) : ∃ y, LibNormIn L N w x y := by
  obtain ⟨f, hf⟩ := libFactor_exists L N x
  exact ⟨fun k => round8 (w k * round8 (lim32 (x k * f))), f, hf, fun k _ => ⟨_, _, ⟨lim32_op _, round16_round _, round16_round _⟩⟩⟩

/-! ### there is such a library -/

/-- for every number from `2 ^ -20` on there is a 32-bit number close to its inverse root -/
theorem inverse_root {x : ℚ} (hx : 1 / 2 ^ 20 ≤ x) : ∃ r, Bits24 r ∧ 0 < r ∧ |r ^ 2 * x - 1| ≤ 1 / 2 ^ 20 := by
  have x0 : 0 < x := lt_of_lt_of_le (by norm_num) hx
  obtain ⟨f, f0, f1, f2⟩ := exists_rat_pow_btwn (K := ℚ) (n := 2) (by norm_num) (x := (1 - 1 / 2 ^ 22) / x) (y := (1 + 1 / 2 ^ 22) / x)
    (div_lt_div_of_pos_right (by norm_num) x0) (div_pos (by norm_num) x0)
  rw [Rat.cast_id] at f1 f2
  rw [div_lt_iff₀ x0] at f1
  rw [lt_div_iff₀ x0] at f2
  have c := roundP_close 24 f
  rw [abs_of_pos f0] at c
  obtain ⟨c1, c2⟩ := abs_le.mp c
  have r1 : f * (1 - 1 / 2 ^ 24) ≤ roundP 24 f := by linarith
  have r2 : roundP 24 f ≤ f * (1 + 1 / 2 ^ 24) := by linarith
  have r0 : 0 < roundP 24 f := lt_of_lt_of_le (mul_pos f0 (by norm_num)) r1
  refine ⟨roundP 24 f, roundP_bits 24 f, r0, ?_⟩
  have s1 : f ^ 2 * (1 - 1 / 2 ^ 24) ^ 2 ≤ roundP 24 f ^ 2 := by rw [← mul_pow]; exact pow_le_pow_left₀ (mul_nonneg f0.le (by norm_num)) r1 2
  have s2 : roundP 24 f ^ 2 ≤ f ^ 2 * (1 + 1 / 2 ^ 24) ^ 2 := by rw [← mul_pow]; exact pow_le_pow_left₀ r0.le r2 2
  have t1 := mul_le_mul_of_nonneg_right s1 x0.le
  have t2 := mul_le_mul_of_nonneg_right s2 x0.le
  generalize roundP 24 f ^ 2 * x = R at *
  have e1 : f ^ 2 * (1 - 1 / 2 ^ 24) ^ 2 * x = f ^ 2 * x * (1 - 1 / 2 ^ 24) ^ 2 := by ring
  have e2 : f ^ 2 * (1 + 1 / 2 ^ 24) ^ 2 * x = f ^ 2 * x * (1 + 1 / 2 ^ 24) ^ 2 := by ring
  rw [e1] at t1
  rw [e2] at t2
  generalize f ^ 2 * x = F at *
  rw [abs_le]
  constructor <;> norm_num at * <;> linarith

/-- **There is such a library.**  Its activations are `max y 0` and a step from 0 to 1; its root of 128 is the 32-bit number that is nearest to the true one; softplus and exponential are steps with the values that the rules name. -/
theorem lib_exists : Nonempty Lib := by
  have root : ∀ x : ℚ, ∃ r, Bits24 r ∧ (1 / 2 ^ 20 ≤ x → 0 < r ∧ |r ^ 2 * x - 1| ≤ 1 / 2 ^ 20) ∧ (x = 16384 → r = 1 / 128) := by
    intro x
    by_cases h : x = 16384
    · exact ⟨1 / 128, ⟨1, -7, by norm_num, by norm_num⟩, fun _ => by rw [h]; norm_num, fun _ => rfl⟩
    · by_cases h' : 1 / 2 ^ 20 ≤ x
      · obtain ⟨r, h1, h2, h3⟩ := inverse_root h'
        exact ⟨r, h1, fun _ => ⟨h2, h3⟩, fun e => absurd e h⟩
      · exact ⟨0, bits24_zero, fun e => absurd e h', fun e => absurd e h⟩
  choose r r1 r2 r3 using root
  let plus : ℚ → ℚ := fun x => if x < 0 then 0 else if x < 128 then 1 else 128
  let ex : ℚ → ℚ := fun x => if x = 0 then 1 else if -128 < x then 1 / 2 else 0
  have p0 : plus (-110) = 0 := ite_eq_left (by norm_num)
  have p1 : plus 0 = 1 := by show (if (0 : ℚ) < 0 then (0 : ℚ) else if (0 : ℚ) < 128 then 1 else 128) = 1; norm_num
  have p2 : plus 128 = 128 := by show (if (128 : ℚ) < 0 then (0 : ℚ) else if (128 : ℚ) < 128 then 1 else 128) = 128; norm_num
  have e0 : ex 0 = 1 := ite_eq_left rfl
  have e1 : ex (-1) = 1 / 2 := by show (if (-1 : ℚ) = 0 then (1 : ℚ) else if (-128 : ℚ) < -1 then 1 / 2 else 0) = 1 / 2; norm_num
  have e2 : ex (-128) = 0 := by show (if (-128 : ℚ) = 0 then (1 : ℚ) else if (-128 : ℚ) < -128 then 1 / 2 else 0) = 0; norm_num
  have one : Bits24 1 := ⟨1, 0, by norm_num, by simp⟩
  exact ⟨{
    silu16 := fun y => max y 0
    silu16_id := model.silu_id
    silu16_zero := model.silu_zero
    silu := fun y => max y 0
    silu_id := model.silu_id
    silu_zero := model.silu_zero
    sigm := model.sigm
    sigm_one := model.sigm_one
    sigm_zero := model.sigm_zero
    rsqrt := r
    rsqrt_close := fun x hx => r2 x hx
    rsqrt_one := r3 _ rfl
    softplus := plus
    exp := ex
    bits := fun x => by
      refine ⟨r1 x, ?_, ?_⟩
      · show Bits24 (if x < 0 then 0 else if x < 128 then 1 else 128)
        split_ifs
        · exact bits24_zero
        · exact one
        · exact ⟨128, 0, by norm_num, by norm_num⟩
      · show Bits24 (if x = 0 then 1 else if -128 < x then 1 / 2 else 0)
        split_ifs
        · exact one
        · exact ⟨1, -1, by norm_num, by norm_num⟩
        · exact bits24_zero
    plus_range := by rw [p1, p2]; exact ⟨inRange_mid (by norm_num) (by norm_num), inRange_mid (by norm_num) (by norm_num)⟩
    decay_keep := ⟨p0, e0⟩
    decay_half := by rw [p1, e1]; norm_num
    decay_clear := by rw [p2, e2]
    root := 11863283 / 2 ^ 20
    root_close := by norm_num [abs_of_neg] }⟩

end Chip
