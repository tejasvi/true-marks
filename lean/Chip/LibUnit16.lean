/-
Chip.LibUnit16: a whole row as a matrix unit computes it, block after block, after the published model (Khattak and Mikaitis, arXiv:2512.07004).  A block has up to 16 pairs of 16-bit numbers.  The place where everything is cut off is
counted from the largest exponent in the block: for a product that is the sum of the exponents of its two factors, for the running sum its own.  Such a row is a sum in 32 bits as `LibRow` assumes it.
-/
import Chip.LibBlockRange

open scoped BigOperators

namespace Chip

/-- the exponents that count in a block: of the running sum `c` and of the products; a 0 has none -/
def exponents (c : ℚ) (ps : List (ℚ × ℚ)) : List ℤ :=
  (if c = 0 then [] else [Int.log 2 |c|]) ++ (ps.filter fun p => decide (p.1 * p.2 ≠ 0)).map fun p => Int.log 2 |p.1| + Int.log 2 |p.2|

/-- **One step of the unit**: 23 places behind the largest exponent, and `extra` more, everything is cut off (`extra = 1`: A100 and Ada; `extra = 2`: H100 and B200) -/
def unitStep (extra : ℕ) (c : ℚ) (ps : List (ℚ × ℚ)) : ℚ :=
  match (exponents c ps).max? with
  | none => 0
  | some E => blockAdd (E - 23 - extra) c (ps.map fun p => p.1 * p.2)

/-- **A row**: the blocks one after the other, from 0 on -/
def unitRow (extra : ℕ) (blocks : List (List (ℚ × ℚ))) : ℚ := blocks.foldl (unitStep extra) 0

/-- all products of a row -/
def rowProducts (blocks : List (List (ℚ × ℚ))) : List ℚ := (blocks.map fun ps => ps.map fun p => p.1 * p.2).flatten

theorem blockAdd_bits (f : ℤ) (c : ℚ) (ts : List ℚ) : Bits24 (blockAdd f c ts) := (cut24_beside _).bits

theorem log_le_size {x : ℚ} (h : x ≠ 0) : (2 : ℚ) ^ Int.log 2 |x| ≤ |x| := by exact_mod_cast Int.zpow_log_le_self (b := 2) (by norm_num) (abs_pos.mpr h)

/-- the largest exponent belongs to a number of at least this size -/
theorem exponents_big {c : ℚ} {ps : List (ℚ × ℚ)} {E : ℤ} (h : (exponents c ps).max? = some E) : ∃ t ∈ c :: ps.map (fun p => p.1 * p.2), (2 : ℚ) ^ E ≤ |t| ∧ t ≠ 0 := by
  have m := (List.max?_eq_some_iff.mp h).1
  rcases List.mem_append.mp m with m | m
  · by_cases c0 : c = 0
    · rw [ite_eq_left c0] at m; simp at m
    · rw [ite_eq_right c0, List.mem_singleton] at m
      exact ⟨c, by simp, by rw [m]; exact log_le_size c0, c0⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp m
    obtain ⟨p1, p2⟩ := List.mem_filter.mp hp
    have p2 : p.1 * p.2 ≠ 0 := by simpa using p2
    obtain ⟨a, b⟩ := mul_ne_zero_iff.mp p2
    refine ⟨p.1 * p.2, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p, p1, rfl⟩), ?_, p2⟩
    rw [zpow_add₀ (by norm_num), abs_mul]
    exact mul_le_mul (log_le_size a) (log_le_size b) (by positivity) (abs_nonneg _)

/-- a block without exponents holds only zeros -/
theorem exponents_none {c : ℚ} {ps : List (ℚ × ℚ)} (h : (exponents c ps).max? = none) : c = 0 ∧ ∀ t ∈ ps.map (fun p => p.1 * p.2), t = 0 := by
  have e := List.max?_eq_none_iff.mp h
  obtain ⟨e1, e2⟩ := List.append_eq_nil_iff.mp e
  refine ⟨by by_contra c0; rw [ite_eq_right c0] at e1; simp at e1, fun t ht => ?_⟩
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
  by_contra hne
  have : p ∈ ps.filter fun p => decide (p.1 * p.2 ≠ 0) := List.mem_filter.mpr ⟨hp, by simpa using hne⟩
  rw [List.map_eq_nil_iff.mp e2] at this; simp at this

/-- one step keeps the running sum a sum of the terms so far, with 24 bits -/
theorem unitStep_sum {extra : ℕ} (hx : 1 ≤ extra) {ps : List (ℚ × ℚ)} {cs : List ℚ} {c : ℚ} (hn : ps.length ≤ 16) (hb : ∀ p ∈ ps, BitsP 8 p.1 ∧ BitsP 8 p.2) (hs : Sum32 Op32 cs c) (hc : Bits24 c) :
    Sum32 Op32 (cs ++ ps.map fun p => p.1 * p.2) (unitStep extra c ps) ∧ Bits24 (unitStep extra c ps) := by
  unfold unitStep
  rcases h : (exponents c ps).max? with _ | E
  · obtain ⟨c0, z⟩ := exponents_none h
    have := hs.add (.plain (ps.map fun p => p.1 * p.2))
    rw [c0, zero_add, List.sum_eq_zero z] at this
    exact ⟨this, bits24_zero⟩
  · obtain ⟨t, t1, t2, _⟩ := exponents_big h
    refine ⟨blockAdd_sum (by simpa using hn) (fun t ht => ?_) hs hc ⟨t, t1, le_trans ?_ t2⟩, blockAdd_bits _ _ _⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
      exact (hb p hp).1.mul (hb p hp).2
    · rw [show (2 : ℚ) ^ 24 = (2 : ℚ) ^ (24 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)

/-- **A row that the published unit computes is a sum in 32 bits.**  Each block has at most 16 pairs of 16-bit numbers; A100 and Ada (`extra = 1`, blocks of 8), H100 and B200 (`extra = 2`, blocks of 16). -/
theorem unitRow_sum {extra : ℕ} (hx : 1 ≤ extra) {blocks : List (List (ℚ × ℚ))} (hn : ∀ ps ∈ blocks, ps.length ≤ 16) (hb : ∀ ps ∈ blocks, ∀ p ∈ ps, BitsP 8 p.1 ∧ BitsP 8 p.2) :
    Sum32 Op32 (rowProducts blocks) (unitRow extra blocks) := by
  suffices h : ∀ (bs : List (List (ℚ × ℚ))) (cs : List ℚ) (c : ℚ), (∀ ps ∈ bs, ps.length ≤ 16) → (∀ ps ∈ bs, ∀ p ∈ ps, BitsP 8 p.1 ∧ BitsP 8 p.2) → Sum32 Op32 cs c → Bits24 c → Sum32 Op32 (cs ++ rowProducts bs) (bs.foldl (unitStep extra) c) by
    have := h blocks [] 0 hn hb .none bits24_zero; rwa [List.nil_append] at this
  intro bs
  induction bs with
  | nil => intro cs c _ _ hs _; simpa [rowProducts] using hs
  | cons ps bs ih =>
    intro cs c hn hb hs hc
    obtain ⟨a, b⟩ := unitStep_sum hx (hn ps (by simp)) (hb ps (by simp)) hs hc
    have := ih _ _ (fun q hq => hn q (List.mem_cons_of_mem _ hq)) (fun q hq => hb q (List.mem_cons_of_mem _ hq)) a b
    rw [List.append_assoc] at this
    simpa [rowProducts] using this

/-- the smallest case that tells the units from ordinary additions: 3/2, 3/2 * 2^-24 and -3/2 give 2^-24 on the A100 and on Ada cards (an L4 gives this), and the true sum on the H100 and the B200 -/
theorem card_row : unitRow 1 [[(3 / 2, 1), (3 / 2 * (1 / 2 ^ 24), 1), (-(3 / 2), 1)]] = 1 / 2 ^ 24 ∧ unitRow 2 [[(3 / 2, 1), (3 / 2 * (1 / 2 ^ 24), 1), (-(3 / 2), 1)]] = 3 / 2 * (1 / 2 ^ 24) := by decide +kernel

/-! ### with the limits of the format -/

/-- a running sum and products that are all 0: nothing happens -/
theorem blockAdd_alone {f : ℤ} {c : ℚ} {ts : List ℚ} (hc : Bits24 c) (hf : 2 ^ 23 * (2 : ℚ) ^ f ≤ |c|) (h0 : ∀ t ∈ ts, t = 0) : blockAdd f c ts = c := by
  have z : (ts.map (cutAt f)).sum = 0 := List.sum_eq_zero fun y hy => by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hy
    rw [h0 t ht]; exact (cutAt_cut f 0).same ⟨0, by simp⟩
  have e : cutAt f c = c := (cutAt_cut f c).same (BitsP.multiple (p := 24) (by norm_num) hc (by norm_num at hf ⊢; exact hf))
  unfold blockAdd; rw [z, e, add_zero]; exact (cut24_beside c).exact hc

/-- one step, when no product is smaller than `2 ^ -100` (but it may be 0) -/
theorem unitStep_lim {extra : ℕ} (hx : 1 ≤ extra) (hx2 : extra ≤ 2) {ps : List (ℚ × ℚ)} {cs : List ℚ} {c : ℚ} (hn : ps.length ≤ 16) (hb : ∀ p ∈ ps, BitsP 8 p.1 ∧ BitsP 8 p.2) (low : ∀ p ∈ ps, p.1 * p.2 = 0 ∨ 1 / 2 ^ 100 ≤ |p.1 * p.2|)
    (hs : Sum32 (Lim Op32) cs c) (hc : Bits24 c) : Sum32 (Lim Op32) (cs ++ ps.map fun p => p.1 * p.2) (unitStep extra c ps) ∧ Bits24 (unitStep extra c ps) := by
  have two : (2 : ℚ) ≠ 0 := by norm_num
  unfold unitStep
  rcases h : (exponents c ps).max? with _ | E
  · obtain ⟨c0, z⟩ := exponents_none h
    have := hs.add (.plain (ps.map fun p => p.1 * p.2))
    rw [c0, zero_add, List.sum_eq_zero z] at this
    exact ⟨this, bits24_zero⟩
  · obtain ⟨t, t1, t2, t0⟩ := exponents_big h
    refine ⟨?_, blockAdd_bits _ _ _⟩
    by_cases z : ∀ t ∈ ps.map (fun p => p.1 * p.2), t = 0
    · -- only the running sum
      have tc : t = c := (List.mem_cons.mp t1).elim id fun h => absurd (z t h) t0
      rw [tc] at t2
      have := hs.add (.plain (ps.map fun p => p.1 * p.2))
      rw [List.sum_eq_zero z, add_zero] at this
      simp only
      rw [blockAdd_alone hc (le_trans ?_ t2) z]
      · exact this
      · rw [show (2 : ℚ) ^ 23 = (2 : ℚ) ^ (23 : ℤ) by norm_num, ← zpow_add₀ two]
        exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    · -- a product that is not 0 keeps the place in range
      push Not at z
      obtain ⟨y, hy, y0⟩ := z
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
      obtain ⟨a0, b0⟩ := mul_ne_zero_iff.mp y0
      have m : Int.log 2 |p.1| + Int.log 2 |p.2| ∈ exponents c ps := List.mem_append_right _ (List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp, by simpa using y0⟩, rfl⟩)
      have le := (List.max?_eq_some_iff.mp h).2 _ m
      have up : ∀ x : ℚ, |x| < (2 : ℚ) ^ (Int.log 2 |x| + 1) := fun x => by exact_mod_cast Int.lt_zpow_succ_log_self (b := 2) (by norm_num) |x|
      have s1 : |p.1 * p.2| < (2 : ℚ) ^ (Int.log 2 |p.1| + 1 + (Int.log 2 |p.2| + 1)) := by
        rw [abs_mul, zpow_add₀ two]; exact mul_lt_mul'' (up _) (up _) (abs_nonneg _) (abs_nonneg _)
      have s2 := ((low p hp).resolve_left y0).trans_lt s1
      rw [show (1 : ℚ) / 2 ^ 100 = (2 : ℚ) ^ (-100 : ℤ) by norm_num] at s2
      have s3 := (zpow_lt_zpow_iff_right₀ (by norm_num)).mp s2
      refine blockAdd_sumL (by omega) (by simpa using hn) (fun t ht => ?_) hs hc ⟨t, t1, le_trans ?_ t2⟩
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
        exact (hb p hp).1.mul (hb p hp).2
      · rw [show (2 : ℚ) ^ 24 = (2 : ℚ) ^ (24 : ℤ) by norm_num, ← zpow_add₀ two]
        exact zpow_le_zpow_right₀ (by norm_num) (by omega)

/-- **A row that the published unit computes, rounded to 16 bits, is a row as the theorem assumes it** (`LibRow`), when no product is smaller than `2 ^ -100` in size, unless it is 0.  A100 and Ada: `extra = 1`, blocks of 8; H100 and
B200: `extra = 2`, blocks of 16. -/
theorem unitRow_row {extra : ℕ} (hx : 1 ≤ extra) (hx2 : extra ≤ 2) {blocks : List (List (ℚ × ℚ))} (hn : ∀ ps ∈ blocks, ps.length ≤ 16) (hb : ∀ ps ∈ blocks, ∀ p ∈ ps, BitsP 8 p.1 ∧ BitsP 8 p.2)
    (low : ∀ ps ∈ blocks, ∀ p ∈ ps, p.1 * p.2 = 0 ∨ 1 / 2 ^ 100 ≤ |p.1 * p.2|) {out : ℚ} (ho : Round16 (unitRow extra blocks) out) : LibRow (rowProducts blocks) out := by
  refine ⟨unitRow extra blocks, ?_, ho⟩
  suffices h : ∀ (bs : List (List (ℚ × ℚ))) (cs : List ℚ) (c : ℚ), (∀ ps ∈ bs, ps.length ≤ 16) → (∀ ps ∈ bs, ∀ p ∈ ps, BitsP 8 p.1 ∧ BitsP 8 p.2) → (∀ ps ∈ bs, ∀ p ∈ ps, p.1 * p.2 = 0 ∨ 1 / 2 ^ 100 ≤ |p.1 * p.2|) →
      Sum32 (Lim Op32) cs c → Bits24 c → Sum32 (Lim Op32) (cs ++ rowProducts bs) (bs.foldl (unitStep extra) c) by
    have := h blocks [] 0 hn hb low .none bits24_zero; rwa [List.nil_append] at this
  intro bs
  induction bs with
  | nil => intro cs c _ _ _ hs _; simpa [rowProducts] using hs
  | cons ps bs ih =>
    intro cs c hn hb low hs hc
    obtain ⟨a, b⟩ := unitStep_lim hx hx2 (hn ps (by simp)) (hb ps (by simp)) (low ps (by simp)) hs hc
    have := ih _ _ (fun q hq => hn q (List.mem_cons_of_mem _ hq)) (fun q hq => hb q (List.mem_cons_of_mem _ hq)) (fun q hq => low q (List.mem_cons_of_mem _ hq)) a b
    rw [List.append_assoc] at this
    simpa [rowProducts] using this

end Chip
