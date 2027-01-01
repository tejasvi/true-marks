/-
Chip.Form: linear forms, gated units and feed-forward nodes over named values, in exact arithmetic.

A *value* is a number that the circuit keeps in one column of the residual stream; values are numbered, and value 0 is the
constant one.  A *form* is a linear combination of values with integer coefficients.  A *unit* `⟨c, a, b⟩` contributes
`c * a * max b 0`.  A *node* is a list of units; its value is the sum of their contributions, divided by `2 ^ s`.
-/
import Mathlib

open scoped BigOperators

namespace Chip

/-- a linear form: a list of (value number, coefficient) -/
abbrev Form := List (ℕ × ℤ)

/-- an assignment of exact numbers to the values -/
abbrev Val := ℕ → ℚ

/-- the exact value of a form -/
def ev (σ : Val) : Form → ℚ
  | [] => 0
  | (d, c) :: f => (c : ℚ) * σ d + ev σ f

/-- the constant form -/
def cst (c : ℤ) : Form := [(0, c)]
/-- one value as a form -/
def dim (d : ℕ) : Form := [(d, 1)]
/-- a multiple of a form -/
def smul (c : ℤ) (f : Form) : Form := f.map fun p => (p.1, c * p.2)
/-- the sum of a list of forms -/
def sum (l : List Form) : Form := l.flatten
/-- the complement `1 - f` of a literal -/
def neg (f : Form) : Form := cst 1 ++ smul (-1) f

/-- one gated unit: it contributes `c * a * max b 0` -/
structure U where
  c : ℤ
  a : Form
  b : Form

/-- the exact contribution of a unit -/
def evU (σ : Val) (u : U) : ℚ := (u.c : ℚ) * ev σ u.a * max (ev σ u.b) 0

/-- the exact sum of the contributions of a list of units -/
def evS (σ : Val) : List U → ℚ
  | [] => 0
  | u :: us => evU σ u + evS σ us

/-- the value of a node whose unit coefficients are written in halves -/
def evN (σ : Val) (us : List U) : ℚ := evS σ us / 2

@[simp] theorem ev_nil (σ : Val) : ev σ [] = 0 := rfl
@[simp] theorem ev_cons (σ : Val) (d : ℕ) (c : ℤ) (f : Form) : ev σ ((d, c) :: f) = (c : ℚ) * σ d + ev σ f := rfl

theorem ev_append (σ : Val) (f g : Form) : ev σ (f ++ g) = ev σ f + ev σ g := by
  induction f with
  | nil => simp
  | cons p f ih => obtain ⟨d, c⟩ := p; simp [ih, add_assoc]

theorem ev_smul (σ : Val) (c : ℤ) (f : Form) : ev σ (smul c f) = (c : ℚ) * ev σ f := by
  induction f with
  | nil => simp [smul]
  | cons p f ih =>
    obtain ⟨d, k⟩ := p
    have : smul c ((d, k) :: f) = (d, c * k) :: smul c f := rfl
    rw [this, ev_cons, ev_cons, ih]; push_cast; ring

theorem ev_sum (σ : Val) (l : List Form) : ev σ (sum l) = (l.map (ev σ)).sum := by
  induction l with
  | nil => simp [sum]
  | cons f l ih =>
    have : sum (f :: l) = f ++ sum l := rfl
    rw [this, ev_append, ih]; simp

theorem ev_cst (σ : Val) (h : σ 0 = 1) (c : ℤ) : ev σ (cst c) = c := by simp [cst, h]
theorem ev_dim (σ : Val) (d : ℕ) : ev σ (dim d) = σ d := by simp [dim]
theorem ev_neg (σ : Val) (h : σ 0 = 1) (f : Form) : ev σ (neg f) = 1 - ev σ f := by
  simp [neg, ev_append, ev_cst σ h, ev_smul]; ring

@[simp] theorem evS_nil (σ : Val) : evS σ [] = 0 := rfl
@[simp] theorem evS_cons (σ : Val) (u : U) (us : List U) : evS σ (u :: us) = evU σ u + evS σ us := rfl
theorem evS_append (σ : Val) (f g : List U) : evS σ (f ++ g) = evS σ f + evS σ g := by
  induction f with
  | nil => simp
  | cons u f ih => simp [ih, add_assoc]
theorem evS_flatten (σ : Val) (l : List (List U)) : evS σ l.flatten = (l.map (evS σ)).sum := by
  induction l with
  | nil => simp
  | cons f l ih => simp [evS_append, ih]

/-! ### truth values as numbers -/

/-- 1 if `p` holds, else 0 -/
def B (p : Prop) [Decidable p] : ℚ := if p then 1 else 0

theorem B_true {p : Prop} [Decidable p] (h : p) : B p = 1 := by simp [B, h]
theorem B_false {p : Prop} [Decidable p] (h : ¬p) : B p = 0 := by simp [B, h]
theorem B_congr {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) : B p = B q := by simp [B, h]
theorem B_not (p : Prop) [Decidable p] : B (¬p) = 1 - B p := by by_cases h : p <;> simp [B, h]
theorem B_and (p q : Prop) [Decidable p] [Decidable q] : B (p ∧ q) = B p * B q := by
  by_cases h : p <;> by_cases h' : q <;> simp [B, h, h']
theorem B_eq_one {p : Prop} [Decidable p] : B p = 1 ↔ p := by by_cases h : p <;> simp [B, h]
theorem B_eq_zero {p : Prop} [Decidable p] : B p = 0 ↔ ¬p := by by_cases h : p <;> simp [B, h]
theorem B_nonneg (p : Prop) [Decidable p] : 0 ≤ B p := by by_cases h : p <;> simp [B, h]
theorem B_le_one (p : Prop) [Decidable p] : B p ≤ 1 := by by_cases h : p <;> simp [B, h]

/-- the number is an integer that is at most one: what a literal must be for a gate to work -/
def Lit (q : ℚ) : Prop := ∃ z : ℤ, q = z ∧ z ≤ 1

theorem Lit.b (p : Prop) [Decidable p] : Lit (B p) := by
  by_cases h : p
  · exact ⟨1, by simp [B, h], le_refl _⟩
  · exact ⟨0, by simp [B, h], by norm_num⟩
theorem Lit.zero : Lit 0 := ⟨0, by simp, by norm_num⟩
theorem Lit.one : Lit 1 := ⟨1, by simp, by norm_num⟩
theorem Lit.compl {p : Prop} [Decidable p] : Lit (1 - B p) := by rw [← B_not]; exact Lit.b _

/-- the sum of literals is at most their number, and it is the number only when all are 1 -/
theorem lits_sum (l : List ℚ) (h : ∀ q ∈ l, Lit q) :
    ∃ z : ℤ, l.sum = z ∧ z ≤ l.length ∧ (z = l.length ↔ ∀ q ∈ l, q = 1) := by
  induction l with
  | nil => exact ⟨0, by simp, by simp, by simp⟩
  | cons q l ih =>
    obtain ⟨z, h1, h2, h3⟩ := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    obtain ⟨y, hy1, hy2⟩ := h q List.mem_cons_self
    refine ⟨y + z, by simp [h1, hy1], by simp; omega, ?_⟩
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.mem_cons, forall_eq_or_imp]
    constructor
    · intro h; have : y = 1 := by omega
      exact ⟨by rw [hy1, this]; simp, h3.mp (by omega)⟩
    · rintro ⟨a, b⟩
      have : y = 1 := by rw [hy1] at a; exact_mod_cast a
      have := h3.mpr b; omega

/-! ### the two gates -/

/-- `coef * a * AND(lits)`: the gate is 2 when all literals are 1 and at most -2 otherwise -/
def tAnd (lits : List Form) (c : ℤ := 1) (a : Form := cst 1) : List U :=
  [⟨c, a, smul 4 (sum lits) ++ cst (-(4 * lits.length - 2))⟩]

/-- all literals are 1 -/
def All (σ : Val) (lits : List Form) : Prop := ∀ l ∈ lits, ev σ l = 1
instance (σ : Val) (lits : List Form) : Decidable (All σ lits) := by unfold All; infer_instance

theorem evS_tAnd (σ : Val) (h0 : σ 0 = 1) (lits : List Form) (c : ℤ) (a : Form) (h : ∀ l ∈ lits, Lit (ev σ l)) :
    evS σ (tAnd lits c a) = 2 * (c * ev σ a * B (All σ lits)) := by
  obtain ⟨z, h1, h2, h3⟩ := lits_sum (lits.map (ev σ)) (by simpa using h)
  have hg : ev σ (smul 4 (sum lits) ++ cst (-(4 * (lits.length : ℤ) - 2))) = ((4 * z - 4 * lits.length + 2 : ℤ) : ℚ) := by
    rw [ev_append, ev_smul, ev_sum, h1, ev_cst σ h0]; push_cast; ring
  simp only [List.length_map] at h2 h3
  have hall : All σ lits ↔ z = lits.length := by rw [h3]; simp [All]
  unfold tAnd
  simp only [evS_cons, evS_nil, evU, hg, add_zero]
  by_cases hz : z = lits.length
  · rw [B_true (hall.mpr hz), hz]
    have : (4 * (lits.length : ℤ) - 4 * lits.length + 2) = 2 := by ring
    rw [this]; norm_num; ring
  · rw [B_false (fun hh => hz (hall.mp hh))]
    have : ((4 * z - 4 * lits.length + 2 : ℤ) : ℚ) ≤ 0 := by
      have : z ≤ lits.length - 1 := by omega
      exact_mod_cast (by omega : 4 * z - 4 * lits.length + 2 ≤ 0)
    rw [max_eq_right this]; ring

end Chip
