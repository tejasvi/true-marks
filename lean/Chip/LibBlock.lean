/-
Chip.LibBlock: the block addition of a matrix unit is a sum in the sense of `Sum32`.  Such a unit adds up to 16 products and the sum that runs so far in one go: every number is cut off at the same place, at least 24 binary places
behind the leading digit of the greatest one; the cut numbers are added exactly; and the sum is rounded to 24 bits.  (Measured and published for NVIDIA's units: Khattak and Mikaitis, arXiv:2512.07004: 8 products and place 24 on the
A100 and on Ada cards, 16 products and place 25 on the H100 and the B200.)  Shown here: what comes out is also the result of a chain of ordinary additions, each of them exact or off by at most one part in `2 ^ 23`.
-/
import Chip.LibSum

open scoped BigOperators

namespace Chip

/-! ### multiples of a place -/

theorem Multiple.plus {f : ℤ} {x y : ℚ} (h : Multiple f x) (h' : Multiple f y) : Multiple f (x + y) := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨b, rfl⟩ := h'
  exact ⟨a + b, by push_cast; ring⟩
theorem Multiple.minus {f : ℤ} {x y : ℚ} (h : Multiple f x) (h' : Multiple f y) : Multiple f (x - y) := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨b, rfl⟩ := h'
  exact ⟨a - b, by push_cast; ring⟩
theorem Multiple.size {f : ℤ} {x : ℚ} (h : Multiple f x) : Multiple f |x| := by
  rcases abs_choice x with e | e <;> rw [e]
  · exact h
  · obtain ⟨a, rfl⟩ := h; exact ⟨-a, by push_cast; ring⟩
theorem Multiple.pow {f k : ℤ} (h : f ≤ k) : Multiple f ((2 : ℚ) ^ k) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = f + n := ⟨(k - f).toNat, by omega⟩
  exact ⟨2 ^ n, by rw [zpow_add₀ (by norm_num), zpow_natCast]; push_cast; ring⟩
/-- two different multiples of a place are at least one place apart -/
theorem Multiple.gap {f : ℤ} {x y : ℚ} (h : Multiple f x) (h' : Multiple f y) (hxy : x < y) : x + (2 : ℚ) ^ f ≤ y := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨b, rfl⟩ := h'
  have p : (0 : ℚ) < 2 ^ f := by positivity
  have c : a + 1 ≤ b := by exact_mod_cast lt_of_mul_lt_mul_right hxy p.le
  have d : ((a + 1 : ℤ) : ℚ) ≤ b := by exact_mod_cast c
  have := mul_le_mul_of_nonneg_right d p.le
  push_cast at this; linarith

/-- a number with few bits that is large has no digit below the place -/
theorem BitsP.multiple {p : ℕ} (hp : 1 ≤ p) {f : ℤ} {x : ℚ} (h : BitsP p x) (hx : (2 : ℚ) ^ (p - 1) * (2 : ℚ) ^ f ≤ |x|) : Multiple f x := by
  obtain ⟨z, k, hz, rfl⟩ := h
  have two : (2 : ℚ) ≠ 0 := by norm_num
  have e : (2 : ℚ) ^ (p - 1) * (2 : ℚ) ^ f = (2 : ℚ) ^ (f + p - 1) := by rw [← zpow_natCast, ← zpow_add₀ two]; congr 1; omega
  rw [e] at hx
  obtain ⟨m, hm⟩ := stepP_grid hp hz hx
  exact ⟨m, by rw [hm]; congr 2; ring⟩
theorem BitsP.small {p : ℕ} (hp : 1 ≤ p) {f : ℤ} {x : ℚ} (h : BitsP p x) (hm : ¬ Multiple f x) : |x| < (2 : ℚ) ^ (p - 1) * (2 : ℚ) ^ f := not_le.mp fun hx => hm (h.multiple hp hx)

/-! ### cutting off, and rounding at the end -/

/-- `z` is `x` cut off at the place `2 ^ f`, in whatever direction -/
structure Cut (f : ℤ) (x z : ℚ) : Prop where
  whole : Multiple f z
  same : Multiple f x → z = x
  close : |z - x| < (2 : ℚ) ^ f

/-- `d` is `x` rounded to 24 bits, in whatever direction: `x` itself if it has 24 bits, and otherwise a number with 24 bits less than one step away -/
structure Beside (x d : ℚ) : Prop where
  bits : Bits24 d
  exact : Bits24 x → d = x
  close : ∀ j : ℤ, (2 : ℚ) ^ j ≤ |x| → |x| < (2 : ℚ) ^ (j + 1) → |d - x| < (2 : ℚ) ^ (j - 23)

theorem Beside.op {x d : ℚ} (h : Beside x d) : Op32 x d := by
  refine ⟨h.exact, ?_⟩
  by_cases h0 : x = 0
  · rw [h.exact (h0 ▸ bits24_zero), sub_self, abs_zero]; positivity
  obtain ⟨j, j1, j2⟩ := size_of (abs_pos.mpr h0)
  refine (h.close j j1 j2).le.trans ?_
  rw [zpow_sub₀ (by norm_num)]; exact div_le_div_of_nonneg_right j1 (by norm_num)

/-- **One number is added, and it loses its digits below the place.**  The partial sum `A` has none there.  As long as the sum is large enough, this is one operation, and the last one may round to 24 bits as well. -/
theorem Cut.last {f : ℤ} {A t t' d : ℚ} (hA : Multiple f A) (ht : ¬ Multiple f t) (hc : Cut f t t') (big : 2 ^ 23 * (2 : ℚ) ^ f ≤ |A + t|) (hd : d = A + t' ∨ Beside (A + t') d) : Op32 (A + t) d := by
  have two : (2 : ℚ) ≠ 0 := by norm_num
  have u0 : (0 : ℚ) < 2 ^ f := by positivity
  have hδ := hc.close
  refine ⟨fun b => absurd ?_ ht, ?_⟩
  · have m : Multiple f (A + t) := BitsP.multiple (p := 24) (by norm_num) b (by norm_num at big ⊢; exact big)
    have := m.minus hA; rwa [add_sub_cancel_left] at this
  have near : d = A + t' → |d - (A + t)| ≤ |A + t| / 2 ^ 23 := fun h => by
    rw [h, show A + t' - (A + t) = t' - t by ring, le_div_iff₀ (by norm_num)]; linarith
  rcases hd with hd | hd
  · exact near hd
  by_cases hb : Bits24 (A + t')
  · exact near (hd.exact hb)
  obtain ⟨D, hD⟩ : ∃ D, D = A + t' := ⟨_, rfl⟩
  rw [← hD] at hd hb
  have mD : Multiple f D := by rw [hD]; exact hA.plus hc.whole
  have D0 : D ≠ 0 := fun h => hb (h ▸ bits24_zero)
  obtain ⟨j, j1, j2⟩ := size_of (abs_pos.mpr D0)
  have hj : f + 24 ≤ j := by
    by_contra hj
    refine hb (mD.bits24 (j2.le.trans ((zpow_le_zpow_right₀ (by norm_num) (show j + 1 ≤ f + 24 by omega)).trans (le_of_eq ?_))))
    rw [zpow_add₀ two]; norm_num; ring
  obtain ⟨w, hw⟩ : ∃ w : ℚ, w = (2 : ℚ) ^ (j - 23) := ⟨_, rfl⟩
  have w1 : (2 : ℚ) ^ j = 2 ^ 23 * w := by rw [hw, zpow_sub₀ two]; norm_num; ring
  have w2 : 2 * (2 : ℚ) ^ f ≤ w := by
    rw [hw, show 2 * (2 : ℚ) ^ f = 2 ^ (f + 1) by rw [zpow_add₀ two]; norm_num; ring]; exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have cl := hd.close j j1 j2
  rw [← hw] at cl
  have dD : |D| ≤ |d| + |d - D| := by have := abs_sub d (d - D); rwa [sub_sub_cancel] at this
  have md : Multiple f d := BitsP.multiple (p := 24) (by norm_num) hd.bits (by norm_num at w1 ⊢; linarith)
  -- both are whole numbers of places: so the last rounding costs at least one place less than a step
  have g1 := (md.minus mD).size.gap (by rw [hw]; exact Multiple.pow (by omega)) cl
  have g2 : (2 : ℚ) ^ j + (2 : ℚ) ^ f ≤ |D| := by
    refine (Multiple.pow (by omega)).gap mD.size (lt_of_le_of_ne j1 fun h => hb ?_)
    rcases abs_choice D with c | c <;> rw [c] at h
    · rw [← h]; exact ⟨1, j, by norm_num, by simp⟩
    · rw [show D = -(2 : ℚ) ^ j by linarith]; exact ⟨-1, j, by norm_num, by push_cast; ring⟩
  have a1 : |d - (A + t)| ≤ |d - D| + |t' - t| := by
    calc |d - (A + t)| = |(d - D) + (t' - t)| := by rw [hD]; congr 1; ring
      _ ≤ _ := abs_add_le _ _
  have a2 : |D| ≤ |A + t| + |t' - t| := by
    calc |D| = |(A + t) + (t' - t)| := by rw [hD]; congr 1; ring
      _ ≤ _ := abs_add_le _ _
  rw [le_div_iff₀ (by norm_num)]
  rw [w1] at g2
  norm_num at g2 ⊢; linarith

/-- the same step, with up to half a place more: what the sum that runs so far will lose -/
theorem Cut.more {f : ℤ} {A t t' e : ℚ} (hA : Multiple f A) (ht : ¬ Multiple f t) (hc : Cut f t t') (he : |e| ≤ (2 : ℚ) ^ f / 2) (big : 3 * 2 ^ 22 * (2 : ℚ) ^ f ≤ |A + t|) : Op32 (A + t) (A + t' + e) := by
  have u0 : (0 : ℚ) < 2 ^ f := by positivity
  have hδ := hc.close
  refine ⟨fun b => absurd ?_ ht, ?_⟩
  · have m : Multiple f (A + t) := BitsP.multiple (p := 24) (by norm_num) b (by norm_num at big ⊢; linarith)
    have := m.minus hA; rwa [add_sub_cancel_left] at this
  have a1 : |A + t' + e - (A + t)| ≤ |t' - t| + |e| := by
    calc |A + t' + e - (A + t)| = |(t' - t) + e| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
  rw [le_div_iff₀ (by norm_num)]
  norm_num at big ⊢; linarith

/-! ### the chain -/

/-- An operation that allows every rounding in 32 bits, where the true value is 0 or not below the place `2 ^ f`: `Op32` itself, and `Op32` with the limits of the format, when the place lies in range. -/
def Allows (f : ℤ) (op : ℚ → ℚ → Prop) : Prop := ∀ x y, Op32 x y → (x = 0 ∨ (2 : ℚ) ^ f ≤ |x|) → op x y

theorem allows_op32 (f : ℤ) : Allows f Op32 := fun _ _ h _ => h
/-- a large true value -/
theorem Allows.large {f : ℤ} {op : ℚ → ℚ → Prop} (ho : Allows f op) {x y : ℚ} (h : Op32 x y) (hx : 2 ^ 23 * (2 : ℚ) ^ f ≤ |x|) : op x y :=
  ho x y h (Or.inr (by have : (0 : ℚ) < 2 ^ f := by positivity
                       linarith))

variable {op : ℚ → ℚ → Prop}

/-- products that lose digits, one after the other -/
theorem Cut.chain {f : ℤ} (ho : Allows f op) {cut : ℚ → ℚ} (hcut : ∀ t, Cut f t (cut t)) : ∀ (L as : List ℚ) (A : ℚ), Sum32 op as A → Multiple f A → (∀ t ∈ L, BitsP 16 t ∧ ¬ Multiple f t) → (2 ^ 23 + L.length * 2 ^ 16) * (2 : ℚ) ^ f ≤ |A| →
    Sum32 op (as ++ L) (A + (L.map cut).sum) ∧ Multiple f (A + (L.map cut).sum) ∧ |A| - L.length * 2 ^ 16 * (2 : ℚ) ^ f ≤ |A + (L.map cut).sum|
  | [], as, A, h, m, _, _ => by simpa using ⟨h, m⟩
  | p :: L, as, A, h, m, hL, big => by
    have u0 : (0 : ℚ) < 2 ^ f := by positivity
    obtain ⟨p1, p2⟩ := hL p (by simp)
    have s := p1.small (by norm_num) p2
    have c := (hcut p).close
    have n0 : (0 : ℚ) ≤ (L.length : ℚ) * 2 ^ 16 * 2 ^ f := by positivity
    rw [List.length_cons] at big
    push_cast at big
    have a1 : |A| ≤ |A + p| + |p| := by have := abs_sub (A + p) p; rwa [add_sub_cancel_right] at this
    have a2 : |A| ≤ |A + cut p| + |p| + |cut p - p| := by
      have h1 := abs_sub (A + cut p) (cut p); rw [add_sub_cancel_right] at h1
      have h2 : |cut p| ≤ |cut p - p| + |p| := by simpa using abs_add_le (cut p - p) p
      linarith
    have A0 : A ≠ 0 := by rintro rfl; rw [abs_zero] at big; nlinarith
    have p0 : p ≠ 0 := by rintro rfl; exact p2 ⟨0, by simp⟩
    have large : 2 ^ 23 * (2 : ℚ) ^ f ≤ |A + p| := by norm_num at s big ⊢; linarith
    have step := h.radd (.one p) A0 p0 (ho.large (Cut.last m p2 (hcut p) large (Or.inl rfl)) large)
    obtain ⟨r1, r2, r3⟩ := Cut.chain ho hcut L (as ++ [p]) (A + cut p) step (m.plus (hcut p).whole) (fun t ht => hL t (List.mem_cons_of_mem _ ht)) (by norm_num at s big ⊢; linarith)
    rw [List.append_assoc, List.singleton_append] at r1
    rw [List.map_cons, List.sum_cons, ← add_assoc, List.length_cons]
    refine ⟨r1, r2, ?_⟩
    push_cast
    norm_num at s r3 ⊢; linarith

/-- A great number and the products that lose digits: the cut sum `x`, or a neighbour of it with 24 bits, is a sum of these terms. -/
theorem Cut.products {f : ℤ} (ho : Allows f op) {cut : ℚ → ℚ} (hcut : ∀ t, Cut f t (cut t)) {L as : List ℚ} {m d : ℚ} (h : Sum32 op as m) (hm : Bits24 m) (big : 2 ^ 24 * (2 : ℚ) ^ f ≤ |m|) (hL : ∀ t ∈ L, BitsP 16 t ∧ ¬ Multiple f t) (hn : L.length ≤ 16)
    (hd : d = m + (L.map cut).sum ∨ Beside (m + (L.map cut).sum) d) : Sum32 op (as ++ L) d := by
  have u0 : (0 : ℚ) < 2 ^ f := by positivity
  have mm : Multiple f m := BitsP.multiple (p := 24) (by norm_num) hm (by norm_num at big ⊢; linarith)
  rcases List.eq_nil_or_concat' L with rfl | ⟨L', p, rfl⟩
  · rw [List.map_nil, List.sum_nil, add_zero] at hd
    have : d = m := hd.elim id fun h => h.exact hm
    rw [this, List.append_nil]; exact h
  · have len : (L'.length : ℚ) ≤ 15 := by
      have : L'.length ≤ 15 := by rw [List.length_append, List.length_singleton] at hn; omega
      exact_mod_cast this
    have lu := mul_le_mul_of_nonneg_right len u0.le
    obtain ⟨r1, r2, r3⟩ := Cut.chain ho hcut L' as m h mm (fun t ht => hL t (by simp [ht])) (by norm_num at big ⊢; nlinarith)
    obtain ⟨p1, p2⟩ := hL p (by simp)
    have s := p1.small (by norm_num) p2
    obtain ⟨A, hA⟩ : ∃ A, A = m + (L'.map cut).sum := ⟨_, rfl⟩
    rw [← hA] at r1 r2 r3
    have a0 : 2 ^ 23 * (2 : ℚ) ^ f + 2 ^ 20 * (2 : ℚ) ^ f ≤ |A| := by norm_num at big r3 ⊢; nlinarith
    have a1 : |A| ≤ |A + p| + |p| := by have := abs_sub (A + p) p; rwa [add_sub_cancel_right] at this
    have A0 : A ≠ 0 := by rintro rfl; rw [abs_zero] at a0; nlinarith
    have p0 : p ≠ 0 := by rintro rfl; exact p2 ⟨0, by simp⟩
    have e : m + ((L' ++ [p]).map cut).sum = A + cut p := by rw [hA, List.map_append, List.sum_append]; simp [add_assoc]
    rw [e] at hd
    have large : 2 ^ 23 * (2 : ℚ) ^ f ≤ |A + p| := by norm_num at s a0 ⊢; linarith
    have := r1.radd (.one p) A0 p0 (ho.large (Cut.last r2 p2 (hcut p) large hd) large)
    rwa [List.append_assoc] at this

/-- The same, and at the end the sum `c` that runs so far, which loses digits too. -/
theorem Cut.products_sum {f : ℤ} (ho : Allows f op) {cut : ℚ → ℚ} (hcut : ∀ t, Cut f t (cut t)) {L as cs : List ℚ} {m c d : ℚ} (h : Sum32 op as m) (hm : Bits24 m) (big : 2 ^ 24 * (2 : ℚ) ^ f ≤ |m|) (hL : ∀ t ∈ L, BitsP 16 t ∧ ¬ Multiple f t)
    (hn : L.length ≤ 16) (hs : Sum32 op cs c) (hc : Bits24 c) (c2 : ¬ Multiple f c) (hd : d = m + (L.map cut).sum + cut c ∨ Beside (m + (L.map cut).sum + cut c) d) : Sum32 op (as ++ L ++ cs) d := by
  have u0 : (0 : ℚ) < 2 ^ f := by positivity
  have mm : Multiple f m := BitsP.multiple (p := 24) (by norm_num) hm (by norm_num at big ⊢; linarith)
  have c0 : c ≠ 0 := by rintro rfl; exact c2 ⟨0, by simp⟩
  have sc := BitsP.small (p := 24) (by norm_num) hc c2
  have len : (L.length : ℚ) ≤ 16 := by exact_mod_cast hn
  have lu := mul_le_mul_of_nonneg_right len u0.le
  obtain ⟨r1, r2, r3⟩ := Cut.chain ho hcut L as m h mm hL (by norm_num at big ⊢; nlinarith)
  obtain ⟨A, hA⟩ : ∃ A, A = m + (L.map cut).sum := ⟨_, rfl⟩
  rw [← hA] at r1 r2 r3 hd
  have a0 : 2 ^ 23 * (2 : ℚ) ^ f + 14 * 2 ^ 19 * (2 : ℚ) ^ f ≤ |A| := by norm_num at big r3 ⊢; nlinarith
  have A0 : A ≠ 0 := by rintro rfl; rw [abs_zero] at a0; nlinarith
  by_cases hb : 2 ^ 23 * (2 : ℚ) ^ f ≤ |A + c|
  · exact r1.radd hs A0 c0 (ho.large (Cut.last r2 c2 (hcut c) hb hd) hb)
  -- `c` takes away half of the great number: then it has one digit below the place, and the last product takes over its loss
  have hb := not_le.mp hb
  have a1 : |A| ≤ |A + c| + |c| := by have := abs_sub (A + c) c; rwa [add_sub_cancel_right] at this
  have half : (2 : ℚ) ^ (f - 1) = (2 : ℚ) ^ f / 2 := by rw [zpow_sub₀ (by norm_num)]; norm_num
  have c3 : Multiple (f - 1) c := BitsP.multiple (p := 24) (by norm_num) hc (by rw [half]; norm_num at a0 hb a1 ⊢; linarith)
  have loss : |cut c - c| ≤ (2 : ℚ) ^ f / 2 := by
    have w : Multiple (f - 1) (cut c) := by
      obtain ⟨z, hz⟩ := (hcut c).whole
      exact ⟨2 * z, by rw [hz, half]; push_cast; ring⟩
    have g := (w.minus c3).size.gap (Multiple.pow (show f - 1 ≤ f by omega)) (hcut c).close
    rw [half] at g; linarith
  rcases List.eq_nil_or_concat' L with rfl | ⟨L', p, rfl⟩
  · exfalso
    rw [List.map_nil, List.sum_nil, add_zero] at hA
    rw [hA] at hb a1; norm_num at sc hb big a1; linarith
  have len' : (L'.length : ℚ) ≤ 15 := by
    have : L'.length ≤ 15 := by rw [List.length_append, List.length_singleton] at hn; omega
    exact_mod_cast this
  have lu' := mul_le_mul_of_nonneg_right len' u0.le
  obtain ⟨q1, q2, q3⟩ := Cut.chain ho hcut L' as m h mm (fun t ht => hL t (by simp [ht])) (by norm_num at big ⊢; nlinarith)
  obtain ⟨p1, p2⟩ := hL p (by simp)
  have s := p1.small (by norm_num) p2
  obtain ⟨B, hB⟩ : ∃ B, B = m + (L'.map cut).sum := ⟨_, rfl⟩
  rw [← hB] at q1 q2 q3
  have b0 : 2 ^ 23 * (2 : ℚ) ^ f + 14 * 2 ^ 19 * (2 : ℚ) ^ f ≤ |B| := by norm_num at big q3 ⊢; nlinarith
  have b1 : |B| ≤ |B + p| + |p| := by have := abs_sub (B + p) p; rwa [add_sub_cancel_right] at this
  have B0 : B ≠ 0 := by rintro rfl; rw [abs_zero] at b0; nlinarith
  have p0 : p ≠ 0 := by rintro rfl; exact p2 ⟨0, by simp⟩
  have e : A = B + cut p := by rw [hA, hB, List.map_append, List.sum_append]; simp [add_assoc]
  have large : 3 * 2 ^ 22 * (2 : ℚ) ^ f ≤ |B + p| := by norm_num at s b0 ⊢; linarith
  have step := (q1.radd (.one p) B0 p0 (ho.large (Cut.more q2 p2 (hcut p) loss large) (by norm_num at large ⊢; linarith))).add hs
  rw [show B + cut p + (cut c - c) + c = A + cut c by rw [e]; ring, List.append_assoc as] at step
  have small : Bits24 (A + cut c) := (r2.plus (hcut c).whole).bits24 (by
    have a2 : |A + cut c| ≤ |A + c| + |cut c - c| := by
      calc |A + cut c| = |(A + c) + (cut c - c)| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
    norm_num at hb ⊢; linarith)
  have : d = A + cut c := hd.elim id fun h => h.exact small
  rw [this]; exact step

/-- terms can be added without any rounding -/
theorem Sum32.plain (ts : List ℚ) : Sum32 op ts ts.sum := by
  induction ts with
  | nil => exact .none
  | cons t ts ih => have := (Sum32.one (op := op) t).add ih; rwa [List.singleton_append, ← List.sum_cons] at this

/-- a partial sum `x` that is reached exactly and with a last rounding, and another one that loses nothing: the last rounding can wait for the whole -/
theorem Cut.rest {f : ℤ} (ho : Allows f op) {xs rs : List ℚ} {x r d : ℚ} (x0 : x ≠ 0) (hx : ∀ d, d = x ∨ Beside x d → Sum32 op xs d) (hr : Sum32 op rs r) (hm : Multiple f (x + r)) (hd : Beside (x + r) d) : Sum32 op (xs ++ rs) d := by
  by_cases r0 : r = 0
  · rw [r0, add_zero] at hd
    have := (hx d (Or.inr hd)).add hr; rwa [r0, add_zero] at this
  · refine (hx x (Or.inl rfl)).radd hr x0 r0 (ho _ _ hd.op ?_)
    by_cases h0 : x + r = 0
    · exact Or.inl h0
    · right; have := (Multiple.size (f := f) ⟨0, by simp⟩).gap hm.size (x := |(0 : ℚ)|) (by rw [abs_zero]; exact abs_pos.mpr h0); rwa [abs_zero, zero_add] at this

/-! ### the block addition -/

/-- **The block addition of a matrix unit is a sum in 32 bits.**  `ts` are at most 16 products of 16-bit numbers (at most 16 significant bits each), `c` is the sum that runs so far, a 32-bit number, itself a sum of the terms `cs`.  One
of these numbers is at least `2 ^ (f + 24)` in size (`big`).  The unit cuts every number off at the place `2 ^ f`, adds what is left exactly, and rounds to 24 bits (`hd`).  Then `d` is a sum of all the terms in the sense of
`Sum32`, for `Op32` and for every other operation that allows as much. -/
theorem Sum32.block {f : ℤ} (ho : Allows f op) {cut : ℚ → ℚ} (hcut : ∀ t, Cut f t (cut t)) {ts cs : List ℚ} {c d : ℚ} (hn : ts.length ≤ 16) (ht : ∀ t ∈ ts, BitsP 16 t) (hs : Sum32 op cs c) (hc : Bits24 c)
    (big : ∃ t ∈ c :: ts, 2 ^ 24 * (2 : ℚ) ^ f ≤ |t|) (hd : Beside (cut c + (ts.map cut).sum) d) : Sum32 op (cs ++ ts) d := by
  classical
  have mD : Multiple f (cut c + (ts.map cut).sum) := (hcut c).whole.plus (Multiple.sum fun t ht => by obtain ⟨y, _, rfl⟩ := List.mem_map.mp ht; exact (hcut y).whole)
  have u0 : (0 : ℚ) < 2 ^ f := by positivity
  -- the terms of a list: those that lose digits, and the others
  have parts : ∀ l : List ℚ, l.length ≤ 16 → (∀ t ∈ l, BitsP 16 t) → ∃ L R : List ℚ, (L ++ R).Perm l ∧ L.length ≤ 16 ∧ (∀ t ∈ L, BitsP 16 t ∧ ¬ Multiple f t) ∧ (R.map cut).sum = R.sum := fun l hl hb => by
    refine ⟨l.filter fun t => decide (¬ Multiple f t), l.filter fun t => !decide (¬ Multiple f t), List.filter_append_perm _ _, (List.length_filter_le _ _).trans hl, fun t ht => ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := List.mem_filter.mp ht
      exact ⟨hb t h1, by simpa using h2⟩
    · congr 1
      conv_rhs => rw [← List.map_id (l.filter fun t => !decide (¬ Multiple f t))]
      refine List.map_congr_left fun t ht => ?_
      obtain ⟨_, h2⟩ := List.mem_filter.mp ht
      exact (hcut t).same (by simpa using h2)
  -- a great number with its products is never 0
  have far : ∀ (L : List ℚ) (m : ℚ), Bits24 m → 2 ^ 24 * (2 : ℚ) ^ f ≤ |m| → (∀ t ∈ L, BitsP 16 t ∧ ¬ Multiple f t) → L.length ≤ 16 → 2 ^ 23 * (2 : ℚ) ^ f + 14 * 2 ^ 19 * (2 : ℚ) ^ f ≤ |m + (L.map cut).sum| := fun L m hm hb hL hl => by
    have mm : Multiple f m := BitsP.multiple (p := 24) (by norm_num) hm (by norm_num at hb ⊢; linarith)
    have len : (L.length : ℚ) ≤ 16 := by exact_mod_cast hl
    have lu := mul_le_mul_of_nonneg_right len u0.le
    obtain ⟨_, _, r3⟩ := Cut.chain (allows_op32 f) hcut L [m] m (.one m) mm hL (by norm_num at hb ⊢; nlinarith)
    norm_num at hb r3 ⊢; nlinarith
  by_cases cbig : 2 ^ 24 * (2 : ℚ) ^ f ≤ |c|
  · -- the great number is the sum that runs so far
    obtain ⟨L, R, hp, hl, hL, hR⟩ := parts ts hn ht
    have cc : cut c = c := (hcut c).same (BitsP.multiple (p := 24) (by norm_num) hc (by norm_num at cbig ⊢; linarith))
    rw [cc, ← (hp.map cut).sum_eq, List.map_append, List.sum_append, hR, ← add_assoc] at hd mD
    have n0 := far L c hc cbig hL hl
    have x0 : c + (L.map cut).sum ≠ 0 := fun h => by rw [h, abs_zero] at n0; nlinarith
    have := Cut.rest ho x0 (fun d hd => Cut.products ho hcut hs hc cbig hL hl hd) (.plain R) mD hd
    rw [List.append_assoc] at this
    exact this.order (hp.append_left cs)
  · -- it is one of the products
    obtain ⟨m, hm, mbig⟩ : ∃ m ∈ ts, 2 ^ 24 * (2 : ℚ) ^ f ≤ |m| := by
      obtain ⟨t, h1, h2⟩ := big
      rcases List.mem_cons.mp h1 with rfl | h1
      · exact absurd h2 cbig
      · exact ⟨t, h1, h2⟩
    have mb : Bits24 m := (ht m hm).mono (by norm_num)
    have p0 := List.perm_cons_erase hm
    obtain ⟨L, R, hp, hl, hL, hR⟩ := parts (ts.erase m) ((List.length_erase_le).trans hn) fun t h => ht t (List.mem_of_mem_erase h)
    have mc : cut m = m := (hcut m).same (BitsP.multiple (p := 24) (by norm_num) mb (by norm_num at mbig ⊢; linarith))
    have sum : cut c + (ts.map cut).sum = m + (L.map cut).sum + (cut c + R.sum) := by
      rw [(p0.map cut).sum_eq, List.map_cons, List.sum_cons, ← (hp.map cut).sum_eq, List.map_append, List.sum_append, hR, mc]; ring
    have whole : (ts : Multiset ℚ) = {m} + ((L : Multiset ℚ) + (R : Multiset ℚ)) := by
      rw [Multiset.coe_add, Multiset.coe_eq_coe.mpr hp, Multiset.coe_eq_coe.mpr p0]; rfl
    have n0 := far L m mb mbig hL hl
    rw [sum] at hd mD
    by_cases c2 : Multiple f c
    · rw [(hcut c).same c2] at hd mD
      have x0 : m + (L.map cut).sum ≠ 0 := fun h => by rw [h, abs_zero] at n0; nlinarith
      have := Cut.rest ho x0 (fun d hd => Cut.products ho hcut (.one m) mb mbig hL hl hd) (hs.add (.plain R)) mD hd
      refine this.order (Multiset.coe_eq_coe.mp ?_)
      simp only [← Multiset.coe_add]; rw [whole, Multiset.coe_singleton]; abel
    · have x0 : m + (L.map cut).sum + cut c ≠ 0 := fun h => by
        have s := BitsP.small (p := 24) (by norm_num) hc c2
        have cl := (hcut c).close
        have a1 : |m + (L.map cut).sum| ≤ |cut c| := by rw [show m + (L.map cut).sum = -cut c by linarith, abs_neg]
        have a2 : |cut c| ≤ |cut c - c| + |c| := by simpa using abs_add_le (cut c - c) c
        norm_num at n0 s; linarith
      rw [show m + (L.map cut).sum + (cut c + R.sum) = m + (L.map cut).sum + cut c + R.sum by ring] at hd mD
      have := Cut.rest ho x0 (fun d hd => Cut.products_sum ho hcut (.one m) mb mbig hL hl hs hc c2 hd) (.plain R) mD hd
      refine this.order (Multiset.coe_eq_coe.mp ?_)
      simp only [← Multiset.coe_add]; rw [whole, Multiset.coe_singleton]; abel

/-! ### the published model -/

/-- cut off towards zero at the place `2 ^ f` -/
def cutAt (f : ℤ) (x : ℚ) : ℚ := if 0 ≤ x then ⌊x / (2 : ℚ) ^ f⌋ * (2 : ℚ) ^ f else -(⌊-x / (2 : ℚ) ^ f⌋ * (2 : ℚ) ^ f)
/-- cut off towards zero behind 24 significant bits -/
def cut24 (x : ℚ) : ℚ := cutAt (Int.log 2 |x| - 23) x
/-- **One block addition**, as it is published for NVIDIA's units: the sum `c` that runs so far and the products `ts` are cut off at the place `2 ^ f`, added, and the sum is cut off behind 24 significant bits. -/
def blockAdd (f : ℤ) (c : ℚ) (ts : List ℚ) : ℚ := cut24 (cutAt f c + (ts.map (cutAt f)).sum)

theorem cutAt_cut (f : ℤ) (x : ℚ) : Cut f x (cutAt f x) := by
  have p : (0 : ℚ) < 2 ^ f := by positivity
  -- for a number that is not negative
  have pos : ∀ y : ℚ, 0 ≤ y → Cut f y (⌊y / (2 : ℚ) ^ f⌋ * (2 : ℚ) ^ f) := fun y _ => by
    refine ⟨⟨_, rfl⟩, fun ⟨z, hz⟩ => ?_, ?_⟩
    · rw [hz, mul_div_assoc, div_self (ne_of_gt p), mul_one, Int.floor_intCast]
    · have h1 := Int.floor_le (y / (2 : ℚ) ^ f)
      have h2 := Int.lt_floor_add_one (y / (2 : ℚ) ^ f)
      rw [le_div_iff₀ p] at h1
      rw [div_lt_iff₀ p] at h2
      rw [abs_lt]; constructor <;> linarith
  unfold cutAt
  split_ifs with h
  · exact pos x h
  · obtain ⟨a, b, c⟩ := pos (-x) (by linarith [not_le.mp h])
    refine ⟨?_, fun hx => ?_, ?_⟩
    · obtain ⟨z, hz⟩ := a; exact ⟨-z, by rw [hz]; push_cast; ring⟩
    · rw [b (by obtain ⟨z, hz⟩ := hx; exact ⟨-z, by rw [hz]; push_cast; ring⟩), neg_neg]
    · rw [show -(⌊-x / (2 : ℚ) ^ f⌋ * (2 : ℚ) ^ f) - x = -(⌊-x / (2 : ℚ) ^ f⌋ * (2 : ℚ) ^ f - -x) by ring, abs_neg]; exact c

theorem cut24_beside (x : ℚ) : Beside x (cut24 x) := by
  by_cases h0 : x = 0
  · subst h0
    have : cut24 0 = 0 := by unfold cut24 cutAt; simp
    rw [this]; exact ⟨bits24_zero, fun _ => rfl, fun j h => absurd h (not_le.mpr (by rw [abs_zero]; positivity))⟩
  obtain ⟨j, j1, j2⟩ := size_of (abs_pos.mpr h0)
  have e : cut24 x = cutAt (j - 23) x := by unfold cut24; rw [log_of j1 j2]
  have p : (0 : ℚ) < 2 ^ (j - 23) := by positivity
  obtain ⟨⟨z, hz⟩, b, c⟩ := cutAt_cut (j - 23) x
  rw [e]
  have top : (2 : ℚ) ^ (j + 1) = 2 ^ 24 * (2 : ℚ) ^ (j - 23) := by rw [zpow_add₀ (by norm_num), zpow_sub₀ (by norm_num)]; norm_num; ring
  refine ⟨⟨z, j - 23, ?_, hz⟩, fun hx => b (BitsP.multiple (p := 24) (by norm_num) hx ?_), fun k k1 k2 => ?_⟩
  · -- at most `2 ^ 24` places
    rw [hz] at c
    have h1 : |(z : ℚ) * (2 : ℚ) ^ (j - 23)| < (2 ^ 24 + 1) * (2 : ℚ) ^ (j - 23) := by
      have := abs_add_le ((z : ℚ) * (2 : ℚ) ^ (j - 23) - x) x
      rw [sub_add_cancel] at this; rw [top] at j2; linarith
    rw [abs_mul, abs_of_pos p] at h1
    have h2 := lt_of_mul_lt_mul_right h1 p.le
    have h3 : |z| < 2 ^ 24 + 1 := by exact_mod_cast h2
    omega
  · refine le_trans (le_of_eq ?_) j1
    rw [zpow_sub₀ (by norm_num)]; norm_num; ring
  · have : k = j := by
      have a := (zpow_lt_zpow_iff_right₀ (a := (2 : ℚ)) (by norm_num)).mp (k1.trans_lt j2)
      have b := (zpow_lt_zpow_iff_right₀ (a := (2 : ℚ)) (by norm_num)).mp (j1.trans_lt k2)
      omega
    rw [this]; exact c

/-- **What the published unit gives is a sum in 32 bits**, when it cuts off at least 24 places behind the leading digit of one of its numbers. -/
theorem blockAdd_sum {f : ℤ} {ts cs : List ℚ} {c : ℚ} (hn : ts.length ≤ 16) (ht : ∀ t ∈ ts, BitsP 16 t) (hs : Sum32 Op32 cs c) (hc : Bits24 c) (big : ∃ t ∈ c :: ts, 2 ^ 24 * (2 : ℚ) ^ f ≤ |t|) :
    Sum32 Op32 (cs ++ ts) (blockAdd f c ts) := hs.block (allows_op32 f) (cutAt_cut f) hn ht hc big (cut24_beside _)

/-- **Why `Op32` does not ask for a result with 24 bits.**  For the three products 3/2, 3/2 * 2^-24 and -3/2 a matrix unit gives 2^-24: it cuts the small product off one place behind the last digit that a 24-bit number between 1 and 2
can have. -/
theorem card_block : blockAdd (-24) 0 [3 / 2, 3 / 2 * (1 / 2 ^ 24), -(3 / 2)] = 1 / 2 ^ 24 := by decide +kernel
/-- As a sum: 3/2 and the small product give `3/2 + 2^-24`, a number with 25 bits, which is close enough; the last product is added exactly. -/
theorem card_example : Sum32 Op32 [3 / 2, 3 / 2 * (1 / 2 ^ 24), -(3 / 2)] (1 / 2 ^ 24) := by
  have h : Op32 (3 / 2 + 3 / 2 * (1 / 2 ^ 24)) (3 / 2 + 1 / 2 ^ 24) := by
    refine ⟨fun b => absurd (BitsP.multiple (p := 24) (f := -24) (by norm_num) b (by norm_num)) fun ⟨z, hz⟩ => ?_, by norm_num⟩
    have : ((2 * z : ℤ) : ℚ) = (50331651 : ℤ) := by push_cast; norm_num at hz ⊢; linarith
    have := Int.cast_injective this; omega
  have := ((Sum32.one (op := Op32) (3 / 2)).radd (.one (3 / 2 * (1 / 2 ^ 24))) (by norm_num) (by norm_num) h).add (.one (-(3 / 2)))
  rwa [show (3 / 2 + 1 / 2 ^ 24 + -(3 / 2) : ℚ) = 1 / 2 ^ 24 by norm_num] at this

end Chip
