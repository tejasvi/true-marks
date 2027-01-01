/-
Chip.FloatHead: one attention head of the recurrent layers as the machine computes it: the rules for the recurrent step on the inputs that occur, and what follows from them.

The rules speak about whole operations of the layer on inputs of a special form, so that they can be tested as they stand: a key that is 128 in one place and 0 elsewhere (or 0 everywhere), a query
that is 128 in one or two places (or 0 everywhere), a write number of at least 128 or at most -128, and one of three decay numbers.  They speak about entries of the state that are well inside the range
of the format.
-/
import Chip.Arith
import Chip.Table

open scoped BigOperators

namespace Chip

/-! ### the rules -/

/-- **Rule for the recurrent step, the state.**  `K`, `V`: key and value after the activation; `a`, `b`: decay number and write number; `S`, `S'`: the state before and behind, 128 rows and
columns.  A row that is not chosen, or all rows when nothing is written, keeps its number (`a = 0`), about half of it (`a = 110`) or nothing (`a = 238`); a chosen row takes the value when the old
number is not negative and not larger than it, or when the value is 0. -/
structure StateRule (K V : ℕ → ℚ) (a b : ℚ) (S S' : St) : Prop where
  keep : ∀ r c, r < 128 → c < 128 → WellIn (S r c) → (b ≤ -128 ∨ (∀ i, i < 128 → K i = 0) ∨ (∃ r0, r0 < 128 ∧ r ≠ r0 ∧ ∀ i, i < 128 → K i = if i = r0 then 128 else 0)) →
    (a = 0 → S' r c = S r c) ∧ (a = 110 → |S' r c - S r c / 2| ≤ |S r c| / 2 ^ 21) ∧ (a = 238 → S' r c = 0)
  write : ∀ r c, r < 128 → c < 128 → WellIn (S r c) → 128 ≤ b → (∀ i, i < 128 → K i = if i = r then 128 else 0) → (a = 0 ∨ a = 110 ∨ a = 238) → 0 ≤ S r c →
    (V c = 0 ∨ ((V c = 128 ∨ V c = 16777216) ∧ S r c ≤ V c)) → S' r c = V c

/-- **Rule for the recurrent step, the read.**  With no query row the result is 0; with one row it is the rounded value of a number close to `S r c / √128`; with two rows close to a sixteenth
of the sum of two numbers that are not negative. -/
structure ReadRule (A : Arith) (Q : ℕ → ℚ) (S : St) (out : ℕ → ℚ) : Prop where
  none : (∀ i, i < 128 → Q i = 0) → ∀ c, c < 128 → out c = 0
  one : ∀ r, r < 128 → (∀ i, i < 128 → Q i = if i = r then 128 else 0) → ∃ κ : ℚ, 0 < κ ∧ |κ ^ 2 * 128 - 1| ≤ 1 / 2 ^ 20 ∧
    ∀ c, c < 128 → WellIn (S r c) → ∃ w, out c = A.rb w ∧ |w - κ * S r c| ≤ κ * |S r c| / 2 ^ 20
  two : ∀ r r', r < 128 → r' < 128 → r ≠ r' → (∀ i, i < 128 → Q i = if i = r ∨ i = r' then 128 else 0) → ∀ c, c < 128 → WellIn (S r c) → WellIn (S r' c) → 0 ≤ S r c → 0 ≤ S r' c →
    ∃ w, out c = A.rb w ∧ |w - (S r c + S r' c) / 16| ≤ (S r c + S r' c) / 2 ^ 24

/-! ### the read -/

/-- 0 or a power of two between `2 ^ -100` and `2 ^ 24` -/
def TwoPow (y : ℚ) : Prop := y = 0 ∨ ∃ e : ℤ, -100 ≤ e ∧ e ≤ 24 ∧ y = (2 : ℚ) ^ e

/-- `1 / √128` has the eight leading bits 181, with room to spare -/
theorem kappa_round {A : Arith} {κ : ℚ} (k0 : 0 < κ)
    (hk : |κ ^ 2 * 128 - 1| ≤ 1 / 2 ^ 20) {e : ℤ} (h1 : -100 ≤ e) (h2 : e ≤ 24) {s w : ℚ} (hs : |s - (2 : ℚ) ^ e| ≤ (2 : ℚ) ^ e / 1024) (hw : |w - κ * s| ≤ κ * |s| / 2 ^ 20) :
    A.rb w = 181 * (2 : ℚ) ^ (e - 11) := by
  have two : (2 : ℚ) ≠ 0 := by norm_num
  have := A.rb_unit w 181 (e - 11) (by norm_num) (by norm_num) (by omega) (by omega)
  refine (this ?_).trans (by norm_num)
  push_cast
  obtain ⟨p, hp⟩ : ∃ p : ℚ, p = (2 : ℚ) ^ (e - 11) := ⟨_, rfl⟩
  have p0 : 0 < p := by rw [hp]; positivity
  have e1 : (2 : ℚ) ^ e = 2048 * p := by
    rw [hp, show (2048 : ℚ) = 2 ^ (11 : ℤ) by norm_num, ← zpow_add₀ two]; congr 1; ring
  rw [e1] at hs
  rw [← hp]
  obtain ⟨s1, s2⟩ := abs_le.mp hs
  have spos : 0 < s := by linarith
  rw [abs_of_pos spos] at hw
  obtain ⟨w1, w2⟩ := abs_le.mp hw
  obtain ⟨k1, k2⟩ := abs_le.mp hk
  -- 0.08838 < κ < 0.08839
  have kl : (8838 / 100000 : ℚ) < κ := by
    by_contra hc
    have hc := not_lt.mp hc
    have : κ ^ 2 ≤ (8838 / 100000) ^ 2 := pow_le_pow_left₀ k0.le hc 2
    norm_num at this k1; linarith
  have ku : κ < 8839 / 100000 := by
    by_contra hc
    have hc := not_lt.mp hc
    have : (8839 / 100000 : ℚ) ^ 2 ≤ κ ^ 2 := pow_le_pow_left₀ (by norm_num) hc 2
    norm_num at this k2; linarith
  rw [abs_le]
  constructor
  · have : (8838 / 100000 : ℚ) * (2046 * p) ≤ κ * s := mul_le_mul kl.le (by linarith) (by positivity) k0.le
    nlinarith
  · have : κ * s ≤ 8839 / 100000 * (2050 * p) := mul_le_mul ku.le (by linarith) spos.le (by norm_num)
    nlinarith

/-- the norm inside a head, when the two constant columns hold the same large number `M`: every other column is divided by `M / 8` -/
theorem head_norm {A : Arith} {o y : ℕ → ℚ} (h : NormRule A 128 o y) {M : ℚ} (hM : 8192 ≤ M) (hM' : M ≤ 2 ^ 40) (h0 : o 0 = M) (h1 : o 1 = M) (hs : ∀ c, 2 ≤ c → c < 128 → |o c| ≤ M / 2 ^ 12)
    {c : ℕ} (hc : c < 128) {t : ℚ} (ht : o c = t * (M / 8)) (hsh : Short t) : y c = t := by
  have M0 : 0 < M := by linarith
  obtain ⟨R, hR⟩ : ∃ R : ℚ, R = ∑ k ∈ Finset.range 126, o (2 + k) ^ 2 := ⟨_, rfl⟩
  have sum : ∑ k ∈ Finset.range 128, o k ^ 2 = (128 : ℕ) * (M / 8) ^ 2 + R := by
    rw [show 128 = 2 + 126 from rfl, Finset.sum_range_add, ← hR, Finset.sum_range_succ, Finset.sum_range_one, h0, h1]; push_cast; ring
  have R0 : 0 ≤ R := by rw [hR]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have R1 : R ≤ (128 : ℕ) * (M / 8) ^ 2 / 2 ^ 15 := by
    have each : ∀ k ∈ Finset.range 126, o (2 + k) ^ 2 ≤ (M / 2 ^ 12) ^ 2 := by
      intro k hk
      have := hs (2 + k) (by omega) (by have := Finset.mem_range.mp hk; omega)
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
    have := Finset.sum_le_sum each
    rw [← hR, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
    refine this.trans ?_
    have p : 0 ≤ M ^ 2 := sq_nonneg M
    have e1 : ((126 : ℕ) : ℚ) * (M / 2 ^ 12) ^ 2 = 126 / 2 ^ 24 * M ^ 2 := by push_cast; ring
    have e2 : ((128 : ℕ) : ℚ) * (M / 8) ^ 2 / 2 ^ 15 = 2 / 2 ^ 15 * M ^ 2 := by push_cast; ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_right (by norm_num) p
  exact h.scale (by norm_num) (by norm_num) (s := M / 8) (by linarith) (by linarith) R0 R1 sum hc ht hsh

/-- One query row that holds the constant and powers of two: the read and the norm give the exact numbers, divided by an eighth of the constant. -/
theorem read_one {A : Arith} {Q : ℕ → ℚ} {T S : St} {o y : ℕ → ℚ} (R : ReadRule A Q T o) (hn : NormRule A 128 o y) {e : ℚ} (e1 : e ≤ 1 / 1024) {r : ℕ}
    (h : ∀ c, c < 128 → |T r c - S r c| ≤ e * |S r c|) (hr : r < 128) (hQ : ∀ i, i < 128 → Q i = if i = r then 128 else 0) (h0 : S r 0 = 16777216) (h1 : S r 1 = 16777216)
    (hS : ∀ c, 2 ≤ c → c < 128 → S r c = 0 ∨ ∃ a : ℤ, -90 ≤ a ∧ a ≤ 11 ∧ S r c = (2 : ℚ) ^ a) {c : ℕ} (hc : c < 128) (h2 : 2 ≤ c) : y c = S r c / 2097152 := by
  obtain ⟨κ, k0, k1, k2⟩ := R.one r hr hQ
  have two : (2 : ℚ) ≠ 0 := by norm_num
  have cl : ∀ c, c < 128 → |T r c - S r c| ≤ |S r c| / 1024 := fun c hc => (h c hc).trans (by
    have := mul_le_mul_of_nonneg_right e1 (abs_nonneg (S r c)); linarith)
  have c24 : (16777216 : ℚ) = (2 : ℚ) ^ (24 : ℤ) := by norm_num
  -- the entries are well inside the range
  have ins : ∀ c, c < 128 → WellIn (T r c) := by
    intro c hc
    have a : S r c = 0 ∨ ∃ a : ℤ, -90 ≤ a ∧ a ≤ 24 ∧ S r c = (2 : ℚ) ^ a := by
      by_cases h2 : 2 ≤ c
      · rcases hS c h2 hc with h | ⟨a, a1, a2, h⟩
        · exact Or.inl h
        · exact Or.inr ⟨a, a1, by omega, h⟩
      · rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl
        · exact Or.inr ⟨24, by norm_num, le_rfl, by rw [h0, c24]⟩
        · exact Or.inr ⟨24, by norm_num, le_rfl, by rw [h1, c24]⟩
    have b := cl c hc
    rcases a with a | ⟨a, a1, a2, e⟩
    · left; rw [a, sub_zero, abs_zero, zero_div] at b; exact abs_nonpos_iff.mp b
    · right
      have p1 : (2 : ℚ) ^ (-90 : ℤ) ≤ 2 ^ a := zpow_le_zpow_right₀ (by norm_num) a1
      have p2 : (2 : ℚ) ^ a ≤ 2 ^ (24 : ℤ) := zpow_le_zpow_right₀ (by norm_num) a2
      rw [e, abs_of_pos (show (0 : ℚ) < (2 : ℚ) ^ a by positivity)] at b
      obtain ⟨b1, b2⟩ := abs_le.mp b
      norm_num at p1 p2
      have p3 : 0 < T r c := by linarith
      rw [abs_of_pos p3]; norm_num; constructor <;> linarith
  -- a column with a power of two
  have pw : ∀ c, c < 128 → ∀ a : ℤ, -100 ≤ a → a ≤ 24 → S r c = (2 : ℚ) ^ a → o c = 181 * (2 : ℚ) ^ (a - 11) := by
    intro c hc a h1 h2 hs
    obtain ⟨w, w1, w2⟩ := k2 c hc (ins c hc)
    rw [w1]
    refine kappa_round k0 k1 h1 h2 ?_ w2
    have := cl c hc
    rw [hs, abs_of_pos (show (0 : ℚ) < (2 : ℚ) ^ a by positivity)] at this
    exact this
  have ze : ∀ c, c < 128 → S r c = 0 → o c = 0 := by
    intro c hc hs
    obtain ⟨w, w1, w2⟩ := k2 c hc (ins c hc)
    have t0 : T r c = 0 := by
      have := cl c hc
      rw [hs, sub_zero, abs_zero, zero_div] at this
      exact abs_nonpos_iff.mp this
    rw [t0, mul_zero, sub_zero, abs_zero, mul_zero, zero_div] at w2
    rw [w1, abs_nonpos_iff.mp w2, A.rb_short 0 short_zero]
  obtain ⟨M, hM⟩ : ∃ M : ℚ, M = 181 * (2 : ℚ) ^ (13 : ℤ) := ⟨_, rfl⟩
  have m0 : o 0 = M := by rw [pw 0 (by norm_num) 24 (by norm_num) (by norm_num) (by rw [h0, c24]), hM]; norm_num
  have m1 : o 1 = M := by rw [pw 1 (by norm_num) 24 (by norm_num) (by norm_num) (by rw [h1, c24]), hM]; norm_num
  have small : ∀ c, 2 ≤ c → c < 128 → |o c| ≤ M / 2 ^ 12 := by
    intro c h2 hc
    rcases hS c h2 hc with hs | ⟨a, a1, a2, hs⟩
    · rw [ze c hc hs, abs_zero, hM]; positivity
    · rw [pw c hc a (by omega) (by omega) hs, abs_of_pos (by positivity), hM]
      have : (2 : ℚ) ^ (a - 11) ≤ 2 ^ (0 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      rw [zpow_zero] at this
      rw [show (181 : ℚ) * 2 ^ (13 : ℤ) / 2 ^ 12 = 362 by norm_num]; linarith
  rcases hS c h2 hc with hs | ⟨a, a1, a2, hs⟩
  · rw [hs, zero_div]
    exact head_norm hn (by rw [hM]; norm_num) (by rw [hM]; norm_num) m0 m1 small hc (t := 0) (by rw [ze c hc hs]; ring) short_zero
  · have e2 : S r c / 2097152 = (2 : ℚ) ^ (a - 21) := by
      rw [hs, zpow_sub₀ two, show (2097152 : ℚ) = 2 ^ (21 : ℤ) by norm_num]
    rw [e2]
    refine head_norm hn (by rw [hM]; norm_num) (by rw [hM]; norm_num) m0 m1 small hc ?_ ⟨1, a - 21, by norm_num, by omega, by omega, by simp⟩
    rw [pw c hc a (by omega) (by omega) hs, hM]
    have : (2 : ℚ) ^ (a - 11) = 2 ^ (a - 21) * 2 ^ (10 : ℤ) := by rw [← zpow_add₀ two]; congr 1; ring
    rw [this]; norm_num; ring

/-- Two query rows: their sums are read, divided by an eighth of the sum of the constants, when these are short numbers. -/
theorem read_two {A : Arith} {Q : ℕ → ℚ} {T S : St} {o y : ℕ → ℚ} (R : ReadRule A Q T o) (hn : NormRule A 128 o y) {e : ℚ} (e1 : e ≤ 1 / 1024) {r r' : ℕ}
    (h : ∀ q, (q = r ∨ q = r') → ∀ c, c < 128 → |T q c - S q c| ≤ e * |S q c|) (ins : ∀ q, (q = r ∨ q = r') → ∀ c, c < 128 → WellIn (T q c)) (hr : r < 128) (hr' : r' < 128) (hne : r ≠ r') (hQ : ∀ i, i < 128 → Q i = if i = r ∨ i = r' then 128 else 0) {k : ℤ} (hk : k = 24 ∨ k = 25)
    (h0 : S r 0 + S r' 0 = (2 : ℚ) ^ k) (h1 : S r 1 + S r' 1 = (2 : ℚ) ^ k) (pos : ∀ c, c < 128 → 0 ≤ S r c ∧ 0 ≤ S r' c)
    (hS : ∀ c, 2 ≤ c → c < 128 → ∃ z a : ℤ, |z| ≤ 256 ∧ -90 ≤ a ∧ a ≤ 0 ∧ S r c + S r' c = z * (2 : ℚ) ^ a) {c : ℕ} (hc : c < 128) (h2 : 2 ≤ c) :
    y c = (S r c + S r' c) * 8 / (2 : ℚ) ^ k := by
  have two : (2 : ℚ) ≠ 0 := by norm_num
  have tpos : ∀ q, (q = r ∨ q = r') → ∀ c, c < 128 → 0 ≤ T q c ∧ |T q c - S q c| ≤ S q c / 1024 := by
    intro q hq c hc
    have p : 0 ≤ S q c := by rcases hq with rfl | rfl; exacts [(pos c hc).1, (pos c hc).2]
    have c1 := h q hq c hc
    rw [abs_of_nonneg p] at c1
    have c2 : |T q c - S q c| ≤ S q c / 1024 := c1.trans (by have := mul_le_mul_of_nonneg_right e1 p; linarith)
    exact ⟨by have := (abs_le.mp c2).1; linarith, c2⟩
  -- a column whose sum is a short number
  have rd : ∀ c, c < 128 → ∀ z a : ℤ, |z| ≤ 256 → -90 ≤ a → a ≤ 25 → S r c + S r' c = z * (2 : ℚ) ^ a → o c = (S r c + S r' c) / 16 := by
    intro c hc z a hz a1 a2 hs
    obtain ⟨p1, p2⟩ := tpos r (Or.inl rfl) c hc
    obtain ⟨q1, q2⟩ := tpos r' (Or.inr rfl) c hc
    obtain ⟨w, w1, w2⟩ := R.two r r' hr hr' hne hQ c hc (ins r (Or.inl rfl) c hc) (ins r' (Or.inr rfl) c hc) p1 q1
    have s0 : 0 ≤ S r c + S r' c := add_nonneg (pos c hc).1 (pos c hc).2
    rw [w1]
    refine A.rb_near _ w ⟨z, a - 4, hz, by omega, by omega, by rw [hs, zpow_sub₀ two]; norm_num; ring⟩ ?_
    rw [abs_of_nonneg (show 0 ≤ (S r c + S r' c) / 16 by positivity)]
    obtain ⟨x1, x2⟩ := abs_le.mp p2
    obtain ⟨y1, y2⟩ := abs_le.mp q2
    obtain ⟨z1, z2⟩ := abs_le.mp w2
    rw [abs_le]; constructor <;> linarith
  have ks : -90 ≤ k ∧ k ≤ 25 := by omega
  obtain ⟨M, hM⟩ : ∃ M : ℚ, M = (2 : ℚ) ^ k / 16 := ⟨_, rfl⟩
  have m0 : o 0 = M := by rw [rd 0 (by norm_num) 1 k (by norm_num) ks.1 ks.2 (by rw [h0]; simp), h0, hM]
  have m1 : o 1 = M := by rw [rd 1 (by norm_num) 1 k (by norm_num) ks.1 ks.2 (by rw [h1]; simp), h1, hM]
  have Mb : 2 ^ 20 ≤ M := by rw [hM]; rcases hk with rfl | rfl <;> norm_num
  have Mb' : M ≤ 2 ^ 40 := by rw [hM]; rcases hk with rfl | rfl <;> norm_num
  have small : ∀ c, 2 ≤ c → c < 128 → |o c| ≤ M / 2 ^ 12 := by
    intro c h2 hc
    obtain ⟨z, a, hz, a1, a2, hs⟩ := hS c h2 hc
    rw [rd c hc z a hz a1 (by omega) hs, hs, abs_div, abs_mul, abs_of_pos (show (0 : ℚ) < 2 ^ a by positivity), abs_of_pos (show (0 : ℚ) < 16 by norm_num)]
    have z1 : |(z : ℚ)| ≤ 256 := by exact_mod_cast hz
    have z2 : (2 : ℚ) ^ a ≤ 2 ^ (0 : ℤ) := zpow_le_zpow_right₀ (by norm_num) a2
    rw [zpow_zero] at z2
    have : |(z : ℚ)| * 2 ^ a ≤ 256 * 1 := mul_le_mul z1 z2 (by positivity) (by norm_num)
    have m2 : (2 : ℚ) ^ 20 / 2 ^ 12 ≤ M / 2 ^ 12 := div_le_div_of_nonneg_right Mb (by norm_num)
    norm_num at m2 ⊢; linarith
  obtain ⟨z, a, hz, a1, a2, hs⟩ := hS c h2 hc
  have M0 : M ≠ 0 := by have : (0 : ℚ) < M := by linarith [show (0 : ℚ) < 2 ^ 20 by norm_num]
                        exact ne_of_gt this
  refine head_norm hn (by linarith [show (8192 : ℚ) ≤ 2 ^ 20 by norm_num]) Mb' m0 m1 small hc ?_ ⟨z, a + 3 - k, hz, by omega, by omega, ?_⟩
  · rw [rd c hc z a hz a1 (by omega) hs, hM]; have : (2 : ℚ) ^ k ≠ 0 := by positivity
    field_simp
  · rw [hs, zpow_sub₀ two, zpow_add₀ two]; norm_num; ring

end Chip
