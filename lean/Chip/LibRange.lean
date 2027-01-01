/-
Chip.LibRange: sums in 32 bits with the limits of the format.  Where the sizes of the terms add up to at most `2 ^ 126`, no partial sum leaves the range at the top; partial sums below the range cost a tiny error each; and where
all terms are multiples of a power of two inside the range, nothing is rounded at all.  So the rule for rows follows from single operations with limits.
-/
import Chip.LibSum

open scoped BigOperators

namespace Chip

/-! ### the range -/

theorem inRange_zero : InRange 0 := Or.inl rfl
theorem Lim.zero {op : ℚ → ℚ → Prop} {u : ℚ} (hop : Rounds u op) {y : ℚ} (h : Lim op 0 y) : y = 0 := hop.exact (h.inside inRange_zero) bits24_zero

/-- a multiple of a power of two inside the range is 0 or not below the range -/
theorem Multiple.inRange {e : ℤ} {x : ℚ} (h : Multiple e x) (he : -126 ≤ e) (hx : |x| ≤ 2 ^ 127) : InRange x := by
  obtain ⟨z, rfl⟩ := h
  rcases eq_or_ne z 0 with rfl | hz
  · left; simp
  · right
    refine ⟨?_, hx⟩
    have p : (0 : ℚ) < 2 ^ e := by positivity
    have a : (2 : ℚ) ^ (-126 : ℤ) ≤ 2 ^ e := zpow_le_zpow_right₀ (by norm_num) he
    have b : (1 : ℚ) ≤ |(z : ℚ)| := by exact_mod_cast Int.one_le_abs hz
    rw [abs_mul, abs_of_pos p]
    calc (1 : ℚ) / 2 ^ 126 = 1 * 2 ^ (-126 : ℤ) := by norm_num
      _ ≤ |(z : ℚ)| * 2 ^ e := mul_le_mul b a (by positivity) (abs_nonneg _)

/-! ### exact sums -/

/-- **Exact sums, with the limits of the format.**  Every partial sum is 0 or in range, and it has at most 24 bits; so no operation changes it. -/
theorem Sum32.exactL {u : ℚ} {op : ℚ → ℚ → Prop} (hop : Rounds u op) {ts : List ℚ} {s : ℚ} (h : Sum32 (Lim op) ts s) (he : Exact24 ts) : s = ts.sum := by
  obtain ⟨e, h1, h2, h3, h4⟩ := he
  induction h with
  | none => rfl
  | one t => simp
  | @prod t y hy =>
    have m := h1 t (by simp)
    rw [hop.exact (hy.inside (m.inRange h3 ((show |t| ≤ 2 ^ 126 by simpa using h4).trans (by norm_num)))) (m.bits24 (by simpa using h2))]; simp
  | @add a b x y _ _ iha ihb =>
    rw [List.map_append, List.sum_append] at h2 h4
    have A := sizes_nonneg a
    have B := sizes_nonneg b
    rw [iha (fun t ht => h1 t (List.mem_append_left _ ht)) (by linarith) (by linarith), ihb (fun t ht => h1 t (List.mem_append_right _ ht)) (by linarith) (by linarith), List.sum_append]
  | @radd a b x y z _ _ _ _ hz iha ihb =>
    have m := Multiple.sum h1
    have i := m.inRange h3 (((abs_sum_le (a ++ b)).trans h4).trans (by norm_num))
    have whole := m.bits24 ((abs_sum_le (a ++ b)).trans h2)
    rw [List.map_append, List.sum_append] at h2 h4
    have A := sizes_nonneg a
    have B := sizes_nonneg b
    rw [iha (fun t ht => h1 t (List.mem_append_left _ ht)) (by linarith) (by linarith), ihb (fun t ht => h1 t (List.mem_append_right _ ht)) (by linarith) (by linarith), ← List.sum_append] at hz
    exact hop.exact (hz.inside i) whole
  | @order a b x p _ ih =>
    rw [← p.sum_eq]
    exact ih (fun t ht => h1 t (p.mem_iff.mp ht)) (by rw [(p.map abs).sum_eq]; exact h2) (by rw [(p.map abs).sum_eq]; exact h4)

/-! ### the error -/

/-- the sizes of the terms, and a tiny part for every term that is not 0 -/
def sizesL (ts : List ℚ) : ℚ := (ts.map abs).sum + nz ts / 2 ^ 101

theorem sizesL_nonneg (ts : List ℚ) : 0 ≤ sizesL ts := add_nonneg (sizes_nonneg ts) (by positivity)
theorem sizesL_split (a b : List ℚ) : sizesL (a ++ b) = sizesL a + sizesL b := by
  unfold sizesL; rw [nz_split, List.map_append, List.sum_append]; push_cast; ring
theorem sizesL_perm {a b : List ℚ} (h : a.Perm b) : sizesL a = sizesL b := by unfold sizesL; rw [nz_perm h, (h.map abs).sum_eq]
theorem sizesL_zero {ts : List ℚ} (h : nz ts = 0) : ts.sum = 0 ∧ sizesL ts = 0 := by
  obtain ⟨a, b⟩ := sizes_zero (nz_zero h)
  exact ⟨a, by unfold sizesL; rw [b, h]; simp⟩
theorem sizesL_pos {ts : List ℚ} (h : 1 ≤ nz ts) : 1 / 2 ^ 101 ≤ sizesL ts := by
  have a := sizes_nonneg ts
  have b : (1 : ℚ) ≤ nz ts := by exact_mod_cast h
  have c : (1 : ℚ) / 2 ^ 101 ≤ nz ts / 2 ^ 101 := div_le_div_of_nonneg_right b (by norm_num)
  unfold sizesL; linarith

/-- the error factor of up to `2 ^ 22` roundings is below 7/9 -/
theorem pow_top {k : ℕ} (h : k ≤ 2 ^ 22) : (1 + 1 / 2 ^ 23 : ℚ) ^ k ≤ 16 / 9 := by
  have a : (1 + 1 / 2 ^ 23 : ℚ) ^ (2 ^ 21) ≤ 4 / 3 := (pow_bound (by norm_num) (by norm_num)).trans (by norm_num)
  calc (1 + 1 / 2 ^ 23 : ℚ) ^ k ≤ (1 + 1 / 2 ^ 23) ^ (2 ^ 22) := pow_le_pow_right₀ (by norm_num) h
    _ = ((1 + 1 / 2 ^ 23) ^ (2 ^ 21)) ^ 2 := by rw [← pow_mul]; norm_num
    _ ≤ (4 / 3) ^ 2 := pow_le_pow_left₀ (by positivity) a 2
    _ = 16 / 9 := by norm_num

/-- one operation with limits, on a partial sum `x` of terms that are not all 0: the error is one part in `2 ^ 23` of the size of these terms, also below the range -/
theorem Lim.cost {a : List ℚ} {x z : ℚ} {k : ℕ} (hz : Lim Op32 x z) (hk : k ≤ 2 ^ 22) (n1 : 1 ≤ nz a) (hn : nz a ≤ 2 ^ 22) (hs : (a.map abs).sum ≤ 2 ^ 126) (e : |x - a.sum| ≤ ((1 + 1 / 2 ^ 23) ^ k - 1) * sizesL a) :
    |z - a.sum| ≤ ((1 + 1 / 2 ^ 23) ^ (k + 1) - 1) * sizesL a := by
  have S0 := sizesL_nonneg a
  have S1 := sizesL_pos n1
  have one : (1 : ℚ) ≤ (1 + 1 / 2 ^ 23) ^ k := one_le_pow₀ (by norm_num)
  have sx : |x| ≤ (1 + 1 / 2 ^ 23) ^ k * sizesL a := by
    have h1 : |x| ≤ |x - a.sum| + |a.sum| := by simpa using abs_add_le (x - a.sum) a.sum
    have h2 := abs_sum_le a
    have h3 : (a.map abs).sum ≤ sizesL a := by unfold sizesL; exact le_add_of_nonneg_right (by positivity)
    linarith
  have c : |z - x| ≤ (1 + 1 / 2 ^ 23) ^ k * sizesL a / 2 ^ 23 := by
    by_cases hx : |x| ≤ 1 / 2 ^ 126
    · -- below the range: both numbers are tiny
      have h1 := hz.below hx
      have h2 := abs_sub z x
      have h3 := div_le_div_of_nonneg_right (mul_le_mul one S1 (by norm_num) ((zero_le_one' ℚ).trans one)) (show (0 : ℚ) ≤ 2 ^ 23 by norm_num)
      norm_num at hx h1 h3 ⊢; linarith
    · have top : |x| ≤ 2 ^ 127 := by
        have h1 : sizesL a ≤ 2 ^ 126 + 2 ^ 22 / 2 ^ 101 := by
          have : (nz a : ℚ) ≤ 2 ^ 22 := by exact_mod_cast hn
          unfold sizesL; exact add_le_add hs (div_le_div_of_nonneg_right this (by norm_num))
        exact (sx.trans (mul_le_mul (pow_top hk) h1 S0 (by norm_num))).trans (by norm_num)
      exact (hz.inside (Or.inr ⟨(not_le.mp hx).le, top⟩)).close.trans (div_le_div_of_nonneg_right sx (by norm_num))
  calc |z - a.sum| = |(z - x) + (x - a.sum)| := by congr 1; ring
    _ ≤ |z - x| + |x - a.sum| := abs_add_le _ _
    _ ≤ (1 + 1 / 2 ^ 23) ^ k * sizesL a / 2 ^ 23 + ((1 + 1 / 2 ^ 23) ^ k - 1) * sizesL a := by linarith
    _ = ((1 + 1 / 2 ^ 23) ^ (k + 1) - 1) * sizesL a := by rw [pow_succ (1 + 1 / 2 ^ 23 : ℚ) k]; ring

/-- **The error of a sum, with the limits of the format**: one factor `1 + 2 ^ -23` for every term that is not 0. -/
theorem Sum32.closeL {ts : List ℚ} {s : ℚ} (h : Sum32 (Lim Op32) ts s) : (ts.map abs).sum ≤ 2 ^ 126 → nz ts ≤ 2 ^ 22 → |s - ts.sum| ≤ ((1 + 1 / 2 ^ 23) ^ nz ts - 1) * sizesL ts := by
  have pos : ∀ {a : List ℚ} {x : ℚ}, |x - a.sum| ≤ ((1 + 1 / 2 ^ 23) ^ nz a - 1) * sizesL a → x ≠ 0 → 1 ≤ nz a := fun {a x} e x0 => by
    by_contra h
    obtain ⟨s1, s2⟩ := sizesL_zero (show nz a = 0 by omega)
    rw [s1, s2, mul_zero, sub_zero] at e
    exact x0 (abs_nonpos_iff.mp e)
  have free : ∀ a : List ℚ, 0 ≤ ((1 + 1 / 2 ^ 23 : ℚ) ^ nz a - 1) * sizesL a := fun a => mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) (sizesL_nonneg a)
  -- two partial sums, and a number of roundings that is enough for both
  have both : ∀ {a b : List ℚ} {x y : ℚ} {k : ℕ}, |x - a.sum| ≤ ((1 + 1 / 2 ^ 23) ^ nz a - 1) * sizesL a → |y - b.sum| ≤ ((1 + 1 / 2 ^ 23) ^ nz b - 1) * sizesL b → nz a ≤ k → nz b ≤ k →
      |x + y - (a ++ b).sum| ≤ ((1 + 1 / 2 ^ 23) ^ k - 1) * sizesL (a ++ b) := fun {a b x y k} e1 e2 k1 k2 => by
    rw [List.sum_append, sizesL_split]
    have n1 := mul_le_mul_of_nonneg_right (sub_le_sub_right (pow_le_pow_right₀ (a := (1 + 1 / 2 ^ 23 : ℚ)) (by norm_num) k1) 1) (sizesL_nonneg a)
    have n2 := mul_le_mul_of_nonneg_right (sub_le_sub_right (pow_le_pow_right₀ (a := (1 + 1 / 2 ^ 23 : ℚ)) (by norm_num) k2) 1) (sizesL_nonneg b)
    calc |x + y - (a.sum + b.sum)| = |(x - a.sum) + (y - b.sum)| := by congr 1; ring
      _ ≤ |x - a.sum| + |y - b.sum| := abs_add_le _ _
      _ ≤ _ := by rw [mul_add]; linarith
  induction h with
  | none => intro _ _; rw [List.sum_nil, sub_zero, abs_zero]; exact free _
  | one t => intro _ _; rw [List.sum_singleton, sub_self, abs_zero]; exact free _
  | @prod t y hy =>
    intro hs hn
    by_cases t0 : t = 0
    · subst t0; rw [hy.zero op32_rounds, List.sum_singleton, sub_self, abs_zero]; exact free _
    · have n1 : nz [t] = 1 := by unfold nz; simp [t0]
      have := hy.cost (a := [t]) (k := 0) (by norm_num) (by omega) hn hs (by rw [List.sum_singleton, sub_self, abs_zero, pow_zero, sub_self, zero_mul])
      rw [n1]; exact this
  | @add a b x y _ _ iha ihb =>
    intro hs hn
    rw [nz_split] at hn ⊢
    rw [List.map_append, List.sum_append] at hs
    have A := sizes_nonneg a
    have B := sizes_nonneg b
    exact both (iha (by linarith) (by omega)) (ihb (by linarith) (by omega)) (by omega) (by omega)
  | @radd a b x y z _ _ x0 y0 hz iha ihb =>
    intro hs hn
    have hs' := hs
    have hn' := hn
    rw [nz_split] at hn
    rw [List.map_append, List.sum_append] at hs
    have A := sizes_nonneg a
    have B := sizes_nonneg b
    have e1 := iha (by linarith) (by omega)
    have e2 := ihb (by linarith) (by omega)
    have n1 := pos e1 x0
    have n2 := pos e2 y0
    refine (hz.cost (k := max (nz a) (nz b)) (by omega) (by rw [nz_split]; omega) hn' hs' (both e1 e2 (le_max_left _ _) (le_max_right _ _))).trans ?_
    exact mul_le_mul_of_nonneg_right (sub_le_sub_right (pow_le_pow_right₀ (by norm_num) (by rw [nz_split]; omega)) 1) (sizesL_nonneg _)
  | @order a b x p _ ih =>
    intro hs hn
    rw [← nz_perm p, ← p.sum_eq, ← sizesL_perm p]
    exact ih (by rw [(p.map abs).sum_eq]; exact hs) (by rw [nz_perm p]; exact hn)

theorem sizes_nonpos {a : List ℚ} (h : ∀ t ∈ a, t ≤ 0) : (a.map abs).sum = -a.sum := by
  induction a with
  | nil => simp
  | cons t a ih => rw [List.map_cons, List.sum_cons, List.sum_cons, ih fun u hu => h u (List.mem_cons_of_mem _ hu), abs_of_nonpos (h t List.mem_cons_self)]; ring

/-- a sum of terms of one sign, none of them below the range or close to its lower end, is in range -/
theorem Sum32.inRange {a : List ℚ} {x : ℚ} (h : Sum32 Op32 a x) (sg : (∀ t ∈ a, 0 ≤ t) ∨ ∀ t ∈ a, t ≤ 0) (lo : ∀ t ∈ a, t = 0 ∨ 3 / 2 ^ 127 ≤ |t|) (hs : (a.map abs).sum ≤ 2 ^ 126) (hn : nz a ≤ 2 ^ 20) : InRange x := by
  -- the partial sum is 0, or as large as one of its terms, up to a small part
  have e := h.close op32_rounds
  have f : (1 + 1 / 2 ^ 23 : ℚ) ^ nz a - 1 ≤ 1 / 6 := by
    have := (pow_le_pow_right₀ (a := (1 + 1 / 2 ^ 23 : ℚ)) (by norm_num) hn).trans (pow_bound (by norm_num) (by norm_num))
    refine (sub_le_sub_right this 1).trans ?_; norm_num
  have same : |a.sum| = (a.map abs).sum := by
    rcases sg with sg | sg
    · rw [abs_of_nonneg (List.sum_nonneg sg)]
      congr 1; conv_lhs => rw [← List.map_id a]
      exact List.map_congr_left fun t ht => (abs_of_nonneg (sg t ht)).symm
    · rw [sizes_nonpos sg, abs_of_nonpos]
      have := sizes_nonneg a; rw [sizes_nonpos sg] at this; linarith
  have S0 := sizes_nonneg a
  have e' := e.trans (mul_le_mul_of_nonneg_right f S0)
  by_cases h0 : nz a = 0
  · obtain ⟨z1, z2⟩ := sizes_zero (nz_zero h0)
    rw [z1, z2, mul_zero, sub_zero] at e'
    exact Or.inl (abs_nonpos_iff.mp e')
  · right
    obtain ⟨t, ht, t0⟩ : ∃ t ∈ a, t ≠ 0 := by
      by_contra hc
      push Not at hc
      exact h0 (by unfold nz; rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro t ht; simp [hc t ht])
    have big : 3 / 2 ^ 127 ≤ (a.map abs).sum := ((lo t ht).resolve_left t0).trans (List.single_le_sum (fun y hy => by obtain ⟨t, _, rfl⟩ := List.mem_map.mp hy; exact abs_nonneg t) _ (List.mem_map.mpr ⟨t, ht, rfl⟩))
    have u1 : |x| ≤ |x - a.sum| + |a.sum| := by simpa using abs_add_le (x - a.sum) a.sum
    have u2 : |a.sum| ≤ |x| + |x - a.sum| := by have := abs_sub x (x - a.sum); rwa [sub_sub_cancel] at this
    rw [same] at u1 u2
    norm_num at big e' u1 u2 hs ⊢
    constructor <;> linarith

/-- Terms of one sign, none of them below the range or close to its lower end: then no partial sum leaves the range, and the limits play no role. -/
theorem Sum32.unlimit {ts : List ℚ} {s : ℚ} (h : Sum32 (Lim Op32) ts s) : ((∀ t ∈ ts, 0 ≤ t) ∨ ∀ t ∈ ts, t ≤ 0) → (∀ t ∈ ts, t = 0 ∨ 3 / 2 ^ 127 ≤ |t|) → (ts.map abs).sum ≤ 2 ^ 126 → nz ts ≤ 2 ^ 20 →
    Sum32 Op32 ts s := by
  -- what holds for a list holds for its two parts
  have parts : ∀ {a b : List ℚ}, ((∀ t ∈ a ++ b, 0 ≤ t) ∨ ∀ t ∈ a ++ b, t ≤ 0) → (∀ t ∈ a ++ b, t = 0 ∨ 3 / 2 ^ 127 ≤ |t|) → ((a ++ b).map abs).sum ≤ 2 ^ 126 → nz (a ++ b) ≤ 2 ^ 20 →
      ((((∀ t ∈ a, 0 ≤ t) ∨ ∀ t ∈ a, t ≤ 0) ∧ (∀ t ∈ a, t = 0 ∨ 3 / 2 ^ 127 ≤ |t|) ∧ (a.map abs).sum ≤ 2 ^ 126 ∧ nz a ≤ 2 ^ 20) ∧
        ((∀ t ∈ b, 0 ≤ t) ∨ ∀ t ∈ b, t ≤ 0) ∧ (∀ t ∈ b, t = 0 ∨ 3 / 2 ^ 127 ≤ |t|) ∧ (b.map abs).sum ≤ 2 ^ 126 ∧ nz b ≤ 2 ^ 20) := fun {a b} sg lo hs hn => by
    rw [nz_split] at hn
    rw [List.map_append, List.sum_append] at hs
    have A := sizes_nonneg a
    have B := sizes_nonneg b
    exact ⟨⟨sg.imp (fun h t ht => h t (List.mem_append_left _ ht)) fun h t ht => h t (List.mem_append_left _ ht), fun t ht => lo t (List.mem_append_left _ ht), by linarith, by omega⟩,
      sg.imp (fun h t ht => h t (List.mem_append_right _ ht)) fun h t ht => h t (List.mem_append_right _ ht), fun t ht => lo t (List.mem_append_right _ ht), by linarith, by omega⟩
  induction h with
  | none => intro _ _ _ _; exact .none
  | one t => intro _ _ _ _; exact .one t
  | @prod t y hy => intro sg lo hs hn; exact .prod (hy.inside ((Sum32.one t).inRange sg lo hs hn))
  | @add a b x y _ _ iha ihb =>
    intro sg lo hs hn
    obtain ⟨⟨a1, a2, a3, a4⟩, b1, b2, b3, b4⟩ := parts sg lo hs hn
    exact (iha a1 a2 a3 a4).add (ihb b1 b2 b3 b4)
  | @radd a b x y z _ _ x0 y0 hz iha ihb =>
    intro sg lo hs hn
    obtain ⟨⟨a1, a2, a3, a4⟩, b1, b2, b3, b4⟩ := parts sg lo hs hn
    have ha := iha a1 a2 a3 a4
    have hb := ihb b1 b2 b3 b4
    exact ha.radd hb x0 y0 (hz.inside ((ha.add hb).inRange sg lo hs hn))
  | @order a b x p _ ih =>
    intro sg lo hs hn
    exact (ih (sg.imp (fun h t ht => h t (p.mem_iff.mp ht)) fun h t ht => h t (p.mem_iff.mp ht)) (fun t ht => lo t (p.mem_iff.mp ht)) (by rw [(p.map abs).sum_eq]; exact hs) (by rw [nz_perm p]; exact hn)).order p

/-! ### the rule for rows -/

/-- **The rule for sums of products holds for every list**, whatever its length and its terms: a library that computes a row as `LibRow` says, with the limits of the formats, follows `RowRule`. -/
theorem LibRow.rule (L : Lib) {ts : List ℚ} {out : ℚ} (h : LibRow ts out) : RowRule L.arith ts out := by
  obtain ⟨s, hs, ho⟩ := h
  refine ⟨fun he => ?_, fun h1 h2 => ?_⟩
  · have e := hs.exactL op32_rounds he
    obtain ⟨_, m, _, a, b⟩ := he
    have i : InRange s := by rw [e]; exact (Multiple.sum m).inRange a (((abs_sum_le ts).trans b).trans (by norm_num))
    rw [ho.inside i, e]; rfl
  · have c := hs.closeL h1 h2
    have top : |s| ≤ 2 ^ 127 := by
      have a : |s| ≤ |s - ts.sum| + |ts.sum| := by simpa using abs_add_le (s - ts.sum) ts.sum
      have b := abs_sum_le ts
      have n1 : (nz ts : ℚ) ≤ 2 ^ 22 := by exact_mod_cast h2
      have d : sizesL ts ≤ 2 ^ 126 + 2 ^ 22 / 2 ^ 101 := by unfold sizesL; exact add_le_add h1 (div_le_div_of_nonneg_right n1 (by norm_num))
      have g := mul_le_mul (sub_le_sub_right (pow_top h2) 1) d (sizesL_nonneg ts) (by norm_num)
      norm_num at g h1 a c ⊢; linarith
    have sz : sizesL ts = (ts.map abs).sum + nz ts / 2 ^ 101 := rfl
    have n0 : (0 : ℚ) ≤ nz ts := Nat.cast_nonneg _
    have f0 : (0 : ℚ) ≤ (1 + 1 / 2 ^ 23) ^ nz ts - 1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
    by_cases hx : s = 0 ∨ 1 / 2 ^ 126 < |s|
    · refine ⟨s, ho.inside (hx.imp id fun h => ⟨h.le, top⟩), c.trans (mul_le_mul_of_nonneg_left ?_ f0)⟩
      rw [sz]; have := div_nonneg n0 (show (0 : ℚ) ≤ 2 ^ 101 by norm_num); norm_num at this ⊢; linarith
    · -- below the range: the 16-bit number itself is such a sum
      obtain ⟨s0, s1⟩ := not_or.mp hx
      have s1 := not_lt.mp s1
      obtain ⟨o1, o2⟩ := ho.below s1
      refine ⟨out, ?_, ?_⟩
      · have := roundP_exact (p := 8) (by norm_num) o2
        rw [roundP_eight] at this; exact this.symm
      · have n1 : 1 ≤ nz ts := by
          by_contra hc
          obtain ⟨z1, z2⟩ := sizesL_zero (show nz ts = 0 by omega)
          rw [z1, z2, mul_zero, sub_zero] at c; exact s0 (abs_nonpos_iff.mp c)
        have n2 : (1 : ℚ) ≤ nz ts := by exact_mod_cast n1
        have f1 : (1 : ℚ) / 2 ^ 23 ≤ (1 + 1 / 2 ^ 23) ^ nz ts - 1 := by
          have := pow_le_pow_right₀ (a := (1 + 1 / 2 ^ 23 : ℚ)) (by norm_num) n1
          rw [pow_one] at this; linarith
        have g : (1 : ℚ) / 2 ^ 23 * (1 / 2 ^ 101) ≤ ((1 + 1 / 2 ^ 23) ^ nz ts - 1) * (nz ts / 2 ^ 101) := mul_le_mul f1 (div_le_div_of_nonneg_right n2 (by norm_num)) (by norm_num) f0
        have t : |out - ts.sum| ≤ |out| + |s| + |s - ts.sum| := by
          calc |out - ts.sum| = |(out - s) + (s - ts.sum)| := by congr 1; ring
            _ ≤ |out - s| + |s - ts.sum| := abs_add_le _ _
            _ ≤ _ := by have := abs_sub out s; linarith
        have sp : ((1 + 1 / 2 ^ 23 : ℚ) ^ nz ts - 1) * ((ts.map abs).sum + nz ts / 2 ^ 100) = ((1 + 1 / 2 ^ 23) ^ nz ts - 1) * sizesL ts + ((1 + 1 / 2 ^ 23) ^ nz ts - 1) * (nz ts / 2 ^ 101) := by rw [sz]; ring
        rw [sp]; norm_num at g o1 s1 ⊢; norm_num at t c; linarith

/-! ### a library with these limits exists -/

/-- rounding does not lead out of a range that ends at a power of two -/
theorem roundP_small {p : ℕ} (hp : 1 ≤ p) {x : ℚ} {e : ℤ} (h : |x| ≤ (2 : ℚ) ^ e) : |roundP p x| ≤ (2 : ℚ) ^ e := by
  by_cases h0 : x = 0
  · rw [h0, roundP_zero, abs_zero]; positivity
  obtain ⟨f, h1, h2⟩ := size_of (abs_pos.mpr h0)
  have two : (2 : ℚ) ≠ 0 := by norm_num
  have fe : f ≤ e := (zpow_le_zpow_iff_right₀ (by norm_num)).mp (h1.trans h)
  rcases eq_or_lt_of_le fe with rfl | fe
  · -- the end itself
    have b : BitsP p x := by
      have a := le_antisymm h h1
      rcases abs_choice x with c | c <;> rw [c] at a
      · exact ⟨1, f, by simpa using one_le_pow₀ (M₀ := ℤ) (by norm_num), by rw [a]; simp⟩
      · exact ⟨-1, f, by simpa using one_le_pow₀ (M₀ := ℤ) (by norm_num), by push_cast; linarith⟩
    rw [roundP_exact hp b]; exact h
  · obtain ⟨z, k, hz, hr⟩ := roundP_bits p x
    have q : (0 : ℚ) < (2 : ℚ) ^ (f - p + 1) := by positivity
    rw [roundP_of h1 h2, abs_mul, abs_of_pos q]
    have b : |x / (2 : ℚ) ^ (f - p + 1)| ≤ 2 ^ p := by
      rw [abs_div, abs_of_pos q, div_le_iff₀ q]
      refine h2.le.trans (le_of_eq ?_)
      rw [← zpow_natCast, ← zpow_add₀ two]; congr 1; ring
    obtain ⟨b1, b2⟩ := abs_le.mp b
    have c1 := near_mono (x := ((-2 ^ p : ℤ) : ℚ)) (by push_cast; exact b1)
    have c2 := near_mono (y := ((2 ^ p : ℤ) : ℚ)) (by push_cast; exact b2)
    rw [near_int] at c1 c2
    have c3 : |(near (x / (2 : ℚ) ^ (f - p + 1)) : ℚ)| ≤ 2 ^ p := by exact_mod_cast abs_le.mpr ⟨c1, c2⟩
    calc _ ≤ (2 : ℚ) ^ p * (2 : ℚ) ^ (f - p + 1) := mul_le_mul_of_nonneg_right c3 q.le
      _ = (2 : ℚ) ^ (f + 1) := by rw [← zpow_natCast, ← zpow_add₀ two]; congr 1; ring
      _ ≤ (2 : ℚ) ^ e := zpow_le_zpow_right₀ (by norm_num) (by omega)

theorem small_zpow : (1 : ℚ) / 2 ^ 126 = (2 : ℚ) ^ (-126 : ℤ) := by norm_num

/-- rounding to 24 bits is such an operation, with the limits of the format -/
theorem lim_round {op : ℚ → ℚ → Prop} {x : ℚ} (h : op x (roundP 24 x)) : Lim op x (roundP 24 x) :=
  ⟨fun _ => h, fun hx => by rw [small_zpow] at hx ⊢; exact roundP_small (by norm_num) hx⟩
theorem round16_round (x : ℚ) : Round16 x (round8 x) :=
  ⟨fun _ => rfl, fun hx => ⟨by rw [small_zpow] at hx ⊢; rw [← roundP_eight]; exact roundP_small (by norm_num) hx, round8_bits x⟩⟩

theorem sumLeft_lim (ts : List ℚ) : Sum32 (Lim Op32) ts (sumLeft ts) := sumBy_sum (fun x => lim_round (near32_round x).op) roundP_twice ts
theorem libRow_exists (ts : List ℚ) : LibRow ts (round8 (sumLeft ts)) := ⟨_, sumLeft_lim ts, round16_round _⟩

end Chip
