/-
Chip.Raw: the stored numbers of a feed-forward part, their exact meaning, and a finite check that they are the units of a circuit
over named values.

The residual stream of one position has 1,408 machine columns, numbered here from 0; the first 62 hold the constant 2^40.  In exact
arithmetic the norm in front of a feed-forward part divides by 2^37, SiLU is `max x 0`, and every sum and product is exact.
-/
import Chip.Form

open scoped BigOperators

namespace Chip

/-- the exact value of a 16-bit pattern (sign, 8 exponent bits, 7 fraction bits), in units of 2^-133 -/
def ival (b : ℕ) : ℤ :=
  let m : ℕ := bif Nat.beq (b / 128 % 256) 0 then b % 128 else (128 + b % 128) * 2 ^ (b / 128 % 256 - 1)
  bif Nat.ble 32768 b then -(m : ℤ) else (m : ℤ)

/-- the exact value of a 16-bit pattern -/
def val16 (b : ℕ) : ℚ := (ival b : ℚ) / 2 ^ 133

/-- one stored unit: the column it writes, its output weight, and the non-zero input weights of its two input rows (column, pattern) -/
structure Raw where
  out : ℕ
  c : ℕ
  up : List (ℕ × ℕ)
  gate : List (ℕ × ℕ)

/-- a residual stream at one position: column to exact number -/
abbrev Col := ℕ → ℚ

/-- the product of a stored row with the normalised stream -/
def rdot (x : Col) : List (ℕ × ℕ) → ℚ
  | [] => 0
  | (s, b) :: es => val16 b * (x s / 2 ^ 37) + rdot x es

/-- what one stored unit adds to its column -/
def rawU (x : Col) (r : Raw) : ℚ := val16 r.c * (max (rdot x r.gate) 0 * rdot x r.up)

/-- what a list of stored units adds to column `s` -/
def rawMlp (rs : List Raw) (x : Col) (s : ℕ) : ℚ :=
  match rs with
  | [] => 0
  | r :: rs => (bif Nat.beq r.out s then rawU x r else 0) + rawMlp rs x s

theorem rawMlp_append (a b : List Raw) (x : Col) (s : ℕ) : rawMlp (a ++ b) x s = rawMlp a x s + rawMlp b x s := by
  induction a with
  | nil => simp [rawMlp]
  | cons r a ih => simp [rawMlp, ih, add_assoc]

/-! ### comparing forms -/

/-- add one term to a sorted form -/
def ins (d : ℕ) (c : ℤ) : Form → Form
  | [] => [(d, c)]
  | (e, k) :: f => bif Nat.blt d e then (d, c) :: (e, k) :: f else bif Nat.beq d e then (e, c + k) :: f else (e, k) :: ins d c f

/-- drop the terms with coefficient zero -/
def dropZero : Form → Form
  | [] => []
  | (d, c) :: f => bif c == 0 then dropZero f else (d, c) :: dropZero f

/-- sort a form, collect equal values and drop zeros -/
def norm (f : Form) : Form := dropZero (f.foldr (fun p acc => ins p.1 p.2 acc) [])

/-- the two lists of terms are equal -/
def beqForm : Form → Form → Bool
  | [], [] => true
  | (d, c) :: f, (e, k) :: g => Nat.beq d e && c == k && beqForm f g
  | _, _ => false

/-- the two forms are equal as linear combinations -/
def same (f g : Form) : Bool := beqForm (norm f) (norm g)

theorem ev_ins (σ : Val) (d : ℕ) (c : ℤ) (f : Form) : ev σ (ins d c f) = (c : ℚ) * σ d + ev σ f := by
  induction f with
  | nil => simp [ins]
  | cons p f ih =>
    obtain ⟨e, k⟩ := p
    unfold ins
    cases h1 : Nat.blt d e
    · cases h2 : Nat.beq d e
      · simp only [Bool.cond_false, ev_cons, ih]; ring
      · have : d = e := Nat.eq_of_beq_eq_true h2
        subst this
        simp only [Bool.cond_false, Bool.cond_true, ev_cons]; push_cast; ring
    · simp only [Bool.cond_true, ev_cons]

theorem ev_dropZero (σ : Val) (f : Form) : ev σ (dropZero f) = ev σ f := by
  induction f with
  | nil => rfl
  | cons p f ih =>
    obtain ⟨d, c⟩ := p
    unfold dropZero
    cases h : (c == 0)
    · simp only [Bool.cond_false, ev_cons, ih]
    · have : c = 0 := by simpa using h
      simp only [Bool.cond_true, ev_cons, ih, this]; simp

theorem ev_norm (σ : Val) (f : Form) : ev σ (norm f) = ev σ f := by
  unfold norm
  rw [ev_dropZero]
  induction f with
  | nil => rfl
  | cons p f ih => obtain ⟨d, c⟩ := p; rw [List.foldr_cons, ev_ins, ih, ev_cons]

theorem beqForm_eq (f g : Form) (h : beqForm f g = true) : f = g := by
  induction f generalizing g with
  | nil => cases g with
    | nil => rfl
    | cons q g => simp [beqForm] at h
  | cons p f ih =>
    obtain ⟨d, c⟩ := p
    cases g with
    | nil => simp [beqForm] at h
    | cons q g =>
      obtain ⟨e, k⟩ := q
      simp only [beqForm, Bool.and_eq_true, beq_iff_eq] at h
      rw [Nat.eq_of_beq_eq_true h.1.1, h.1.2, ih g h.2]

theorem ev_same (σ : Val) (f g : Form) (h : same f g = true) : ev σ f = ev σ g := by
  have := congrArg (ev σ) (beqForm_eq _ _ h)
  rwa [ev_norm, ev_norm] at this

/-! ### from stored rows to forms -/

/-- a stored row as a form over the values that the columns hold; the 62 constant columns stand for the constant value -/
def conv (own : ℕ → ℕ) (es : List (ℕ × ℕ)) : Form :=
  es.map fun e => bif Nat.blt e.1 62 then (0, ival e.2 * 2 ^ 40) else (own e.1, ival e.2)

/-- the stream `x` holds the values `σ` in the columns that `own` names -/
structure Holds (own : ℕ → ℕ) (x : Col) (σ : Val) : Prop where
  one : σ 0 = 1
  cst : ∀ s, s < 62 → x s = 2 ^ 40
  col : ∀ s, 62 ≤ s → x s = σ (own s)

theorem rdot_conv {own : ℕ → ℕ} {x : Col} {σ : Val} (H : Holds own x σ) (es : List (ℕ × ℕ)) :
    rdot x es = ev σ (conv own es) / 2 ^ 170 := by
  induction es with
  | nil => simp [rdot, conv]
  | cons e es ih =>
    obtain ⟨s, b⟩ := e
    have hc : conv own ((s, b) :: es) = (bif Nat.blt s 62 then (0, ival b * 2 ^ 40) else (own s, ival b)) :: conv own es := rfl
    rw [hc]
    unfold rdot
    rw [ih]
    cases h : Nat.blt s 62
    · have hs : 62 ≤ s := by
        by_contra hh
        have : Nat.blt s 62 = true := by simpa [Nat.blt_eq] using hh
        rw [this] at h; exact absurd h (by simp)
      simp only [Bool.cond_false, ev_cons]
      rw [H.col s hs, val16]
      field_simp
    · have hs : s < 62 := by simpa [Nat.blt_eq] using h
      simp only [Bool.cond_true, ev_cons, H.one, H.cst s hs, val16]
      push_cast
      ring

/-- the stored unit `r` is the unit `u`, written into column `s` -/
def chkU (own : ℕ → ℕ) (s : ℕ) (u : U) (r : Raw) : Bool :=
  Nat.beq r.out s && (2 * ival r.c == u.c * 2 ^ 133) && same (conv own r.up) (smul (2 ^ 163) u.a) &&
    same (conv own r.gate) (smul (2 ^ 177) u.b)

theorem chkU_sound {own : ℕ → ℕ} {x : Col} {σ : Val} (H : Holds own x σ) {s : ℕ} {u : U} {r : Raw} (h : chkU own s u r = true) :
    r.out = s ∧ rawU x r = evU σ u / 2 := by
  simp only [chkU, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨Nat.eq_of_beq_eq_true h1, ?_⟩
  have e1 := ev_same σ _ _ h3
  have e2 := ev_same σ _ _ h4
  rw [ev_smul] at e1 e2
  have ec : (ival r.c : ℚ) = (u.c : ℚ) * 2 ^ 133 / 2 := by
    have : ((2 * ival r.c : ℤ) : ℚ) = ((u.c * 2 ^ 133 : ℤ) : ℚ) := by rw [h2]
    push_cast at this; linarith
  unfold rawU evU
  rw [rdot_conv H, rdot_conv H, e1, e2, val16, ec]
  have hm : max (((2 ^ 177 : ℤ) : ℚ) * ev σ u.b / 2 ^ 170) 0 = 2 ^ 7 * max (ev σ u.b) 0 := by
    have : ((2 ^ 177 : ℤ) : ℚ) * ev σ u.b / 2 ^ 170 = 2 ^ 7 * ev σ u.b := by push_cast; ring
    rw [this, mul_max_of_nonneg _ _ (by positivity)]; simp
  rw [hm]; push_cast; ring

/-! ### a whole feed-forward part -/

/-- a node: the value it defines and its units; a coefficient `c` stands for `c / 2 ^ (sc + 1)` -/
structure Node where
  d : ℕ
  us : List U
  sc : ℕ := 0

/-- the units that a node stores: its own ones, and one that removes the old value `o` of the shared column (`o = 0`: none) -/
def want (o : ℕ) (us : List U) : List U := bif Nat.beq o 0 then us else us ++ [⟨-2, dim o, cst 1⟩]

/-- compare a list of units with the front of a list of stored units; the rest is returned -/
def eat (own : ℕ → ℕ) (s : ℕ) : List U → List Raw → Option (List Raw)
  | [], rs => some rs
  | _ :: _, [] => none
  | u :: us, r :: rs => bif chkU own s u r then eat own s us rs else none

/-- compare a list of nodes with a list of stored units.  `own`: value in each column before; `slot`: column of a value; a node's
column must hold either the value that is removed or nothing (value 1, which is always 0). -/
def chkNodes (own slot old : ℕ → ℕ) : List Node → List Raw → Bool
  | [], rs => rs.isEmpty
  | n :: ns, rs =>
    Nat.ble 62 (slot n.d) && Nat.beq (own (slot n.d)) (bif Nat.beq (old n.d) 0 then nothing else old n.d) &&
    match eat own (slot n.d) (want (old n.d) n.us) rs with
    | none => false
    | some rs' => chkNodes own slot old ns rs'
where
  /-- the number that stands for "this column holds nothing" -/
  nothing : ℕ := 4095

end Chip
