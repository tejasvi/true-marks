/-
Chip.Sem: what it means that values hold the bits of a number, and the lemmas on rows, nibbles, literal lists and sums of gates that
all families use.
-/
import Chip.Nodes

open scoped BigOperators

namespace Chip

/-- the node equation holds under `σ` -/
def Eqn (σ : Val) (n : Node) : Prop := σ n.d = evS σ n.us / 2 ^ (n.sc + 1)

/-- every node of the list has the value that its units compute -/
def Eqns (σ : Val) (ns : List Node) : Prop := ∀ n ∈ ns, Eqn σ n

theorem Eqns.append {σ : Val} {a b : List Node} : Eqns σ (a ++ b) ↔ Eqns σ a ∧ Eqns σ b := by
  simp only [Eqns, List.mem_append]
  exact ⟨fun h => ⟨fun n hn => h n (Or.inl hn), fun n hn => h n (Or.inr hn)⟩, fun h n hn => hn.elim (h.1 n) (h.2 n)⟩

/-- the forms `f 0, …, f (n - 1)` hold the lowest `n` bits of `a` -/
def Bits (σ : Val) (f : ℕ → Form) (n : ℕ) (a : ℕ) : Prop := ∀ i, i < n → ev σ (f i) = B (a.testBit i = true)

/-- the form is 0 or 1 -/
def Bool01 (σ : Val) (f : Form) : Prop := ev σ f = 0 ∨ ev σ f = 1

theorem Bool01.lit {σ : Val} {f : Form} (h : Bool01 σ f) : Lit (ev σ f) := by
  rcases h with h | h <;> rw [h]
  · exact Lit.zero
  · exact Lit.one
theorem Bits.lit {σ : Val} {f : ℕ → Form} {n a i : ℕ} (h : Bits σ f n a) (hi : i < n) : Lit (ev σ (f i)) := by
  rw [h i hi]; exact Lit.b _
theorem Bits.mono {σ : Val} {f : ℕ → Form} {n m a : ℕ} (h : Bits σ f n a) (hm : m ≤ n) : Bits σ f m a := fun i hi => h i (by omega)

/-- forms that are 0 or 1 hold the bits of some number -/
theorem exists_bits (σ : Val) (f : ℕ → Form) (n : ℕ) (h : ∀ i, i < n → Bool01 σ (f i)) : ∃ a : ℕ, a < 2 ^ n ∧ Bits σ f n a := by
  induction n with
  | zero => exact ⟨0, by simp, fun i hi => absurd hi (by omega)⟩
  | succ n ih =>
    obtain ⟨a, ha, hb⟩ := ih fun i hi => h i (by omega)
    rcases h n (by omega) with h0 | h1
    · refine ⟨a, by rw [pow_succ]; omega, fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact hb i hi
      · rw [h0, Nat.testBit_lt_two_pow ha]; simp [B]
    · refine ⟨a + 2 ^ n, by rw [pow_succ]; omega, fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · rw [hb i hi, Nat.add_comm, Nat.testBit_two_pow_add_gt hi]
      · rw [h1, Nat.add_comm, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow ha]; simp [B]

/-! ### lists of forms and gates -/

theorem mem_catFrom {α : Type} {f : ℕ → List α} {x : α} (n lo : ℕ) : x ∈ catFrom f lo n ↔ ∃ i, i < n ∧ x ∈ f (lo + i) := by
  induction n generalizing lo with
  | zero => simp [catFrom]
  | succ n ih =>
    rw [catFrom, List.mem_append, ih]
    constructor
    · rintro (h | ⟨i, hi, h⟩)
      · exact ⟨0, by omega, by simpa using h⟩
      · exact ⟨i + 1, by omega, by rw [show lo + (i + 1) = lo + 1 + i by ring]; exact h⟩
    · rintro ⟨i, hi, h⟩
      cases i with
      | zero => exact Or.inl (by simpa using h)
      | succ i => exact Or.inr ⟨i, by omega, by rw [show lo + 1 + i = lo + (i + 1) by ring]; exact h⟩

theorem mem_cat {α : Type} {f : ℕ → List α} {x : α} (n : ℕ) : x ∈ cat n f ↔ ∃ i, i < n ∧ x ∈ f i := by
  simp [cat, mem_catFrom]

theorem evS_catFrom (σ : Val) (f : ℕ → List U) (n lo : ℕ) : evS σ (catFrom f lo n) = ∑ i ∈ Finset.range n, evS σ (f (lo + i)) := by
  induction n generalizing lo with
  | zero => simp [catFrom]
  | succ n ih =>
    rw [catFrom, evS_append, ih, Finset.sum_range_succ', add_comm]
    simp only [add_zero]
    congr 1
    apply Finset.sum_congr rfl; intro i _
    rw [show lo + 1 + i = lo + (i + 1) by ring]

theorem evS_cat (σ : Val) (f : ℕ → List U) (n : ℕ) : evS σ (cat n f) = ∑ i ∈ Finset.range n, evS σ (f i) := by
  simp [cat, evS_catFrom]

theorem ev_catFrom (σ : Val) (f : ℕ → Form) (n lo : ℕ) : ev σ (catFrom f lo n) = ∑ i ∈ Finset.range n, ev σ (f (lo + i)) := by
  induction n generalizing lo with
  | zero => simp [catFrom]
  | succ n ih =>
    rw [catFrom, ev_append, ih, Finset.sum_range_succ', add_comm]
    simp only [add_zero]
    congr 1
    apply Finset.sum_congr rfl; intro i _
    rw [show lo + 1 + i = lo + (i + 1) by ring]

theorem ev_cat (σ : Val) (f : ℕ → Form) (n : ℕ) : ev σ (cat n f) = ∑ i ∈ Finset.range n, ev σ (f i) := by
  simp [cat, ev_catFrom]

theorem mem_row {f : ℕ → Form} {x : Form} (n lo : ℕ) : x ∈ row f lo n ↔ ∃ i, i < n ∧ x = f (lo + i) := by
  induction n generalizing lo with
  | zero => simp [row]
  | succ n ih =>
    rw [row, List.mem_cons, ih]
    constructor
    · rintro (h | ⟨i, hi, h⟩)
      · exact ⟨0, by omega, by simpa using h⟩
      · exact ⟨i + 1, by omega, by rw [show lo + (i + 1) = lo + 1 + i by ring]; exact h⟩
    · rintro ⟨i, hi, h⟩
      cases i with
      | zero => exact Or.inl (by simpa using h)
      | succ i => exact Or.inr ⟨i, by omega, by rw [show lo + 1 + i = lo + (i + 1) by ring]; exact h⟩

@[simp] theorem row_length (f : ℕ → Form) (lo n : ℕ) : (row f lo n).length = n := by
  induction n generalizing lo with
  | zero => rfl
  | succ n ih => simp [row, ih]

theorem ev_sum_row (σ : Val) (f : ℕ → Form) (n lo : ℕ) : ev σ (sum (row f lo n)) = ∑ i ∈ Finset.range n, ev σ (f (lo + i)) := by
  induction n generalizing lo with
  | zero => simp [row, sum]
  | succ n ih =>
    have : sum (row f lo (n + 1)) = f lo ++ sum (row f (lo + 1) n) := rfl
    rw [this, ev_append, ih, Finset.sum_range_succ', add_comm]
    simp only [add_zero]
    congr 1
    apply Finset.sum_congr rfl; intro i _
    rw [show lo + 1 + i = lo + (i + 1) by ring]

theorem all_append (σ : Val) (l m : List Form) : All σ (l ++ m) ↔ All σ l ∧ All σ m := by
  simp only [All, List.mem_append]
  exact ⟨fun h => ⟨fun x hx => h x (Or.inl hx), fun x hx => h x (Or.inr hx)⟩, fun h x hx => hx.elim (h.1 x) (h.2 x)⟩
theorem all_cons (σ : Val) (f : Form) (l : List Form) : All σ (f :: l) ↔ ev σ f = 1 ∧ All σ l := by simp [All]
theorem all_row (σ : Val) (f : ℕ → Form) (lo n : ℕ) : All σ (row f lo n) ↔ ∀ i, i < n → ev σ (f (lo + i)) = 1 := by
  simp only [All, mem_row]
  exact ⟨fun h i hi => h _ ⟨i, hi, rfl⟩, by rintro h _ ⟨i, hi, rfl⟩; exact h i hi⟩

/-- a list with one literal that is not 1 is not all 1 -/
theorem not_all_of (σ : Val) {l : List Form} {f : Form} (hf : f ∈ l) (h : ev σ f ≠ 1) : ¬All σ l := fun hh => h (hh f hf)

/-! ### numbers spelled by bits -/

theorem B_testBit_zero (a : ℕ) : B (a.testBit 0 = true) = ((a % 2 : ℕ) : ℚ) := by
  rcases Nat.mod_two_eq_zero_or_one a with h | h <;> simp [B, Nat.testBit_zero, h]

/-- `n` consecutive bits as a number -/
theorem ev_fromBits_row (σ : Val) (f : ℕ → Form) (a : ℕ) (n lo : ℕ) (h : ∀ i, i < n → ev σ (f (lo + i)) = B (a.testBit (lo + i) = true)) :
    ev σ (fromBits (row f lo n)) = ((a / 2 ^ lo % 2 ^ n : ℕ) : ℚ) := by
  induction n generalizing lo with
  | zero => simp [row, fromBits, Nat.mod_one]
  | succ n ih =>
    rw [row, fromBits, ev_append, ev_smul, ih (lo + 1) fun i hi => by
      have := h (i + 1) (by omega); rwa [show lo + (i + 1) = lo + 1 + i by ring] at this]
    have h0 := h 0 (by omega)
    simp only [add_zero] at h0
    rw [h0]
    have e1 : a.testBit lo = (a / 2 ^ lo).testBit 0 := by simp [Nat.testBit_eq_decide_div_mod_eq]
    rw [e1, B_testBit_zero]
    have e2 : a / 2 ^ (lo + 1) = a / 2 ^ lo / 2 := by rw [pow_succ, Nat.div_div_eq_div_mul]
    rw [e2]
    have e3 : a / 2 ^ lo % 2 ^ (n + 1) = a / 2 ^ lo % 2 + 2 * (a / 2 ^ lo / 2 % 2 ^ n) := by
      rw [pow_succ, mul_comm, Nat.mod_mul]
    rw [e3]; push_cast; ring

/-- nibble `k` of a 32-bit vector -/
theorem ev_nib {σ : Val} {f : ℕ → Form} {n a : ℕ} (h : Bits σ f n a) (k : ℕ) (hk : 4 * k + 4 ≤ n) :
    ev σ (nib f k) = ((a / 16 ^ k % 16 : ℕ) : ℚ) := by
  unfold nib
  rw [ev_fromBits_row σ f a 4 (4 * k) fun i hi => h _ (by omega)]
  rw [show (2 : ℕ) ^ (4 * k) = 16 ^ k by rw [pow_mul]; norm_num, show (2 : ℕ) ^ 4 = 16 from rfl]

theorem ev_nibInv {σ : Val} (h0 : σ 0 = 1) {f : ℕ → Form} {n a : ℕ} (h : Bits σ f n a) (k : ℕ) (hk : 4 * k + 4 ≤ n) :
    ev σ (nibInv f k) = ((15 - a / 16 ^ k % 16 : ℕ) : ℚ) := by
  unfold nibInv
  rw [ev_append, ev_smul, ev_nib h k hk, ev_cst σ h0]
  have : a / 16 ^ k % 16 < 16 := Nat.mod_lt _ (by norm_num)
  rw [Nat.cast_sub (by omega)]; push_cast; ring

/-- the literals that spell `v` are all 1 exactly when the bits hold `v` -/
theorem all_litsOf (σ : Val) (h0 : σ 0 = 1) (f : ℕ → Form) (a : ℕ) (n lo v : ℕ) (hv : v < 2 ^ n)
    (h : ∀ i, i < n → ev σ (f (lo + i)) = B (a.testBit (lo + i) = true)) :
    All σ (litsOf (row f lo n) v) ↔ a / 2 ^ lo % 2 ^ n = v := by
  induction n generalizing lo v with
  | zero => simp only [pow_zero] at hv ⊢; simp [row, litsOf, All, Nat.mod_one]; omega
  | succ n ih =>
    rw [row, litsOf, all_cons, ih (lo + 1) (v / 2) (by rw [pow_succ] at hv; omega) fun i hi => by
      have := h (i + 1) (by omega); rwa [show lo + (i + 1) = lo + 1 + i by ring] at this]
    have h0' := h 0 (by omega)
    simp only [add_zero] at h0'
    have e1 : a.testBit lo = (a / 2 ^ lo).testBit 0 := by simp [Nat.testBit_eq_decide_div_mod_eq]
    rw [e1] at h0'
    have e2 : a / 2 ^ (lo + 1) = a / 2 ^ lo / 2 := by rw [pow_succ, Nat.div_div_eq_div_mul]
    rw [e2]
    have e3 : a / 2 ^ lo % 2 ^ (n + 1) = a / 2 ^ lo % 2 + 2 * (a / 2 ^ lo / 2 % 2 ^ n) := by
      rw [pow_succ, mul_comm, Nat.mod_mul]
    rw [e3]
    have key : ev σ (bif Nat.beq (v % 2) 1 then f lo else neg (f lo)) = 1 ↔ a / 2 ^ lo % 2 = v % 2 := by
      rcases Nat.mod_two_eq_zero_or_one v with hh | hh
      · have : Nat.beq (v % 2) 1 = false := by rw [hh]; rfl
        rw [this, Bool.cond_false, ev_neg σ h0, h0', B_testBit_zero, hh]
        rcases Nat.mod_two_eq_zero_or_one (a / 2 ^ lo) with g | g <;> rw [g] <;> norm_num
      · have : Nat.beq (v % 2) 1 = true := by rw [hh]; rfl
        rw [this, Bool.cond_true, h0', B_testBit_zero, hh]
        rcases Nat.mod_two_eq_zero_or_one (a / 2 ^ lo) with g | g <;> rw [g] <;> norm_num
    rw [key]; omega

/-- the literals of `litsOf` are literals when the bits are 0 or 1 -/
theorem lit_litsOf (σ : Val) (h0 : σ 0 = 1) (l : List Form) (h : ∀ f ∈ l, Bool01 σ f) (v : ℕ) : ∀ f ∈ litsOf l v, Lit (ev σ f) := by
  induction l generalizing v with
  | nil => simp [litsOf]
  | cons b l ih =>
    intro f hf
    rw [litsOf, List.mem_cons] at hf
    rcases hf with rfl | hf
    · have hb := h b List.mem_cons_self
      cases Nat.beq (v % 2) 1
      · rw [Bool.cond_false, ev_neg σ h0]
        rcases hb with hb | hb <;> rw [hb]
        · simpa using Lit.one
        · simpa using Lit.zero
      · rw [Bool.cond_true]; exact hb.lit
    · exact ih (fun f hf => h f (List.mem_cons_of_mem _ hf)) _ f hf

theorem Bits.bool {σ : Val} {f : ℕ → Form} {n a i : ℕ} (h : Bits σ f n a) (hi : i < n) : Bool01 σ (f i) := by
  unfold Bool01
  rw [h i hi]; by_cases hh : a.testBit i = true
  · right; exact B_true hh
  · left; exact B_false hh

theorem Bool01.neg {σ : Val} (h0 : σ 0 = 1) {f : Form} (h : Bool01 σ f) : Bool01 σ (neg f) := by
  unfold Bool01; rw [ev_neg σ h0]
  rcases h with h | h <;> rw [h]
  · right; norm_num
  · left; norm_num

/-! ### bit functions of small integers by thresholds -/

/-- the threshold gates at the points where bit `j` of `g` changes add up to the change of that bit since `lo = 0` -/
theorem evS_flips (σ : Val) (h0 : σ 0 = 1) (z : Form) (hi : ℕ) (g : ℕ → ℕ) (j : ℕ) (lits : List Form)
    (h : ∀ l ∈ lits, Lit (ev σ l)) (y : ℕ) (hy : ev σ z = y) (h2 : y ≤ hi) :
    evS σ (flips z 0 hi g hi j lits) =
      2 * ((((g y / 2 ^ j % 2 : ℕ) : ℚ) - ((g 0 / 2 ^ j % 2 : ℕ) : ℚ)) * B (All σ lits)) := by
  unfold flips
  rw [evS_cat]
  have hterm : ∀ i ∈ Finset.range hi, evS σ (let θ := i + 1
      let new := g θ / 2 ^ j % 2
      let old := g (θ - 1) / 2 ^ j % 2
      bif Nat.beq new old then [] else tGe z θ 0 hi (bif Nat.beq new 1 then 1 else -1) lits) =
      2 * (((((g (i + 1) / 2 ^ j % 2 : ℕ) : ℚ) - ((g i / 2 ^ j % 2 : ℕ) : ℚ)) * B (i + 1 ≤ y)) * B (All σ lits)) := by
    intro i hi'
    simp only [Nat.add_sub_cancel]
    have a1 := Nat.mod_two_eq_zero_or_one (g (i + 1) / 2 ^ j)
    have a2 := Nat.mod_two_eq_zero_or_one (g i / 2 ^ j)
    have hc : B (((i + 1 : ℕ) : ℤ) ≤ (y : ℤ) ∧ All σ lits) = B (i + 1 ≤ y) * B (All σ lits) := by
      rw [← B_and]; apply B_congr
      constructor
      · rintro ⟨p, q⟩; exact ⟨by omega, q⟩
      · rintro ⟨p, q⟩; exact ⟨by omega, q⟩
    have ge : ∀ c : ℤ, evS σ (tGe z ((i + 1 : ℕ) : ℤ) 0 hi c lits) = 2 * (c * (B (i + 1 ≤ y) * B (All σ lits))) := by
      intro c
      rw [evS_tGe σ h0 z _ 0 hi c lits h (y : ℤ) (by exact_mod_cast hy) (by omega) (by exact_mod_cast h2) (by omega), hc]
    rcases a1 with p | p <;> rcases a2 with q | q <;> rw [p, q]
    · simp
    · simp only [show Nat.beq 0 1 = false from rfl, Bool.cond_false]
      rw [ge]; push_cast; ring
    · simp only [show Nat.beq 1 0 = false from rfl, show Nat.beq 1 1 = true from rfl, Bool.cond_false, Bool.cond_true]
      rw [ge]; push_cast; ring
    · simp
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Finset.sum_mul]
  congr 2
  -- telescoping
  have tel : ∀ n, y ≤ n → ∑ i ∈ Finset.range n, (((g (i + 1) / 2 ^ j % 2 : ℕ) : ℚ) - ((g i / 2 ^ j % 2 : ℕ) : ℚ)) * B (i + 1 ≤ y) =
      ((g y / 2 ^ j % 2 : ℕ) : ℚ) - ((g 0 / 2 ^ j % 2 : ℕ) : ℚ) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      rw [Finset.sum_congr rfl (g := fun i => ((g (i + 1) / 2 ^ j % 2 : ℕ) : ℚ) - ((g i / 2 ^ j % 2 : ℕ) : ℚ)) fun i hi' => by
        rw [B_true (by have := Finset.mem_range.mp hi'; omega), mul_one]]
      exact Finset.sum_range_sub (fun i => ((g i / 2 ^ j % 2 : ℕ) : ℚ)) y
    | succ n hn ih => rw [Finset.sum_range_succ, ih, B_false (by omega)]; ring
  exact tel hi h2

/-- a bit of an integer in `[0, hi]` -/
theorem evS_intBit (σ : Val) (h0 : σ 0 = 1) (z : Form) (hi j : ℕ) (y : ℕ) (hy : ev σ z = y) (h2 : y ≤ hi) :
    evS σ (intBit z hi j) = 2 * B (y.testBit j = true) := by
  unfold intBit
  rw [evS_flips σ h0 z hi id j [] (by simp) y hy h2, B_true (all_nil σ)]
  simp only [id, Nat.zero_div, Nat.zero_mod, Nat.cast_zero, sub_zero, mul_one]
  congr 1
  rw [Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (y / 2 ^ j) with h | h <;> simp [B, h]

/-- the quotient by 16 of an integer in `[lo, hi]` -/
theorem evS_split (σ : Val) (h0 : σ 0 = 1) (z : Form) (lo hi : ℕ) (y : ℕ) (hy : ev σ z = y) (h1 : lo ≤ y) (h2 : y ≤ hi) :
    evS σ (split z lo hi) = 2 * ((y / 16 : ℕ) : ℚ) := by
  unfold split
  rw [evS_append, evS_catFrom]
  have hbase : evS σ (bif Nat.beq (lo / 16) 0 then [] else tConst (lo / 16 : ℕ)) = 2 * ((lo / 16 : ℕ) : ℚ) := by
    cases h : Nat.beq (lo / 16) 0
    · rw [Bool.cond_false, evS_tConst σ h0]; push_cast; rfl
    · rw [Bool.cond_true, Nat.eq_of_beq_eq_true h]; simp
  rw [hbase]
  have hterm : ∀ i ∈ Finset.range (hi / 16 - lo / 16), evS σ (tGe z ((16 * (lo / 16 + 1 + i) : ℕ) : ℤ) lo hi) = 2 * B (lo / 16 + 1 + i ≤ y / 16) := by
    intro i hi'
    rw [evS_tGe σ h0 z _ lo hi 1 [] (by simp) (y : ℤ) (by exact_mod_cast hy) (by exact_mod_cast h1) (by exact_mod_cast h2) (by push_cast; omega)]
    simp only [Int.cast_one, one_mul]
    congr 1; apply B_congr
    constructor
    · rintro ⟨p, _⟩; omega
    · intro p; exact ⟨by omega, all_nil σ⟩
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← mul_add]
  congr 1
  have hlo : lo / 16 ≤ y / 16 := Nat.div_le_div_right h1
  have hhi : y / 16 ≤ hi / 16 := Nat.div_le_div_right h2
  have : ∑ i ∈ Finset.range (hi / 16 - lo / 16), B (lo / 16 + 1 + i ≤ y / 16) = ((y / 16 - lo / 16 : ℕ) : ℚ) := by
    have e : ∀ n m : ℕ, m ≤ n → ∑ i ∈ Finset.range n, B (i < m) = (m : ℚ) := by
      intro n m hm
      induction n, hm using Nat.le_induction with
      | base => rw [Finset.sum_congr rfl (g := fun _ => (1 : ℚ)) fun i hi' => B_true (Finset.mem_range.mp hi')]; simp
      | succ n hn ih => rw [Finset.sum_range_succ, ih, B_false (by omega)]; ring
    rw [← e (hi / 16 - lo / 16) (y / 16 - lo / 16) (by omega)]
    apply Finset.sum_congr rfl; intro i _
    apply B_congr; omega
  rw [this, Nat.cast_sub hlo]; ring

/-! ### the operation marks -/

/-- exactly the mark of operation `u` is set -/
def Mark (σ : Val) (u : ℕ) : Prop := ∀ v, v < 59 → ev σ (uf v) = B (v = u)

/-- the sum of several marks is 1 if the operation is among them, else 0 -/
theorem ev_anyOf {σ : Val} {u : ℕ} (h : Mark σ u) (us : List ℕ) (hn : us.Nodup) (hl : ∀ v ∈ us, v < 59) :
    ev σ (anyOf us) = B (u ∈ us) := by
  induction us with
  | nil => simp [anyOf, B]
  | cons v us ih =>
    have e : anyOf (v :: us) = uf v ++ anyOf us := rfl
    rw [e, ev_append, ih (List.nodup_cons.mp hn).2 fun w hw => hl w (List.mem_cons_of_mem _ hw), h v (hl v List.mem_cons_self)]
    by_cases hu : v = u
    · subst hu
      rw [B_true rfl, B_false (List.nodup_cons.mp hn).1, B_true List.mem_cons_self]; norm_num
    · rw [B_false hu, zero_add]
      apply B_congr; simp [Ne.symm hu]

theorem Mark.bool {σ : Val} {u v : ℕ} (h : Mark σ u) (hv : v < 59) : Bool01 σ (uf v) := by
  unfold Bool01
  rw [h v hv]; by_cases hh : v = u
  · right; exact B_true hh
  · left; exact B_false hh

theorem anyOf_bool {σ : Val} {u : ℕ} (h : Mark σ u) (us : List ℕ) (hn : us.Nodup) (hl : ∀ v ∈ us, v < 59) : Bool01 σ (anyOf us) := by
  unfold Bool01
  rw [ev_anyOf h us hn hl]; by_cases hh : u ∈ us
  · right; exact B_true hh
  · left; exact B_false hh

end Chip
