/-
Chip.Gates: threshold gates of small integers, as pairs of units, and what they compute.
-/
import Chip.Form

open scoped BigOperators

namespace Chip

/-- the constant `c` as a unit -/
def tConst (c : ℤ) : List U := [⟨2 * c, cst 1, cst 1⟩]

/-- a power of two above `n` -/
def pw (n : ℕ) : ℤ := 2 ^ (if n = 0 then 0 else Nat.log2 n + 1)

theorem lt_pw (n : ℕ) : (n : ℤ) < pw n := by
  unfold pw
  by_cases h : n = 0
  · simp [h]
  · rw [ite_eq_right h]
    have : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
    exact_mod_cast this

/-- `z + m * (sum of the literals - their number)`, or `z` if there are none -/
def shiftUp (z : Form) (m : ℤ) (lits : List Form) : Form :=
  match lits with
  | [] => z
  | _ => z ++ smul m (sum lits) ++ cst (-(m * lits.length))

/-- the pair of units of `c * [z ≥ θ]` near the top of the range -/
def geNear (z : Form) (θ : ℤ) (m : ℤ) (c : ℤ) (lits : List Form) : List U :=
  [⟨2 * c, cst 1, shiftUp z m lits ++ cst (1 - θ)⟩, ⟨-(2 * c), cst 1, shiftUp z m lits ++ cst (-θ)⟩]

/-- the pair of units of `c * [z < θ]` near the bottom of the range -/
def ltNear (z : Form) (θ : ℤ) (m : ℤ) (c : ℤ) (lits : List Form) : List U :=
  [⟨2 * c, cst 1, smul (-1) (shiftUp z (-m) lits) ++ cst θ⟩, ⟨-(2 * c), cst 1, smul (-1) (shiftUp z (-m) lits) ++ cst (θ - 1)⟩]

/-- `c` if all literals are 1 -/
def tBase (lits : List Form) (c : ℤ) : List U :=
  match lits with
  | [] => tConst c
  | _ => tAnd lits c

/-- `c * [z ≥ θ]` and all literals, for an integer `z` in `[lo, hi]` -/
def tGe (z : Form) (θ lo hi : ℤ) (c : ℤ := 1) (lits : List Form := []) : List U :=
  if hi < θ then []
  else if θ ≤ lo ∧ lits.isEmpty then tConst c
  else if hi - θ + 1 ≤ 256 then geNear z θ (pw (hi - lo).toNat) c lits
  else tBase lits c ++ ltNear z θ (pw (hi - lo).toNat) (-c) lits

/-- `c * [z < θ]` and all literals, for an integer `z` in `[lo, hi]` -/
def tLt (z : Form) (θ lo hi : ℤ) (c : ℤ := 1) (lits : List Form := []) : List U :=
  if θ ≤ lo then []
  else if hi < θ ∧ lits.isEmpty then tConst c
  else if θ - lo ≤ 256 then ltNear z θ (pw (hi - lo).toNat) c lits
  else tBase lits c ++ geNear z θ (pw (hi - lo).toNat) (-c) lits

/-- `c * [a ≤ z < b]` and all literals, for an integer `z` in `[lo, hi]` -/
def tIn (z : Form) (a b lo hi : ℤ) (c : ℤ := 1) (lits : List Form := []) : List U :=
  let a := max a lo
  let b := min b (hi + 1)
  if b ≤ a then []
  else if a = lo then tLt z b lo hi c lits
  else if b = hi + 1 then tGe z a lo hi c lits
  else if !lits.isEmpty then tGe z a lo hi c lits ++ tGe z b lo hi (-c) lits
  else if max (b - lo) (a - lo) ≤ 256 then tLt z b lo hi c ++ tLt z a lo hi (-c)
  else tGe z a lo hi c ++ tGe z b lo hi (-c)

/-- `c * [z = v]` and all literals, for an integer `z` in `[lo, hi]` -/
def tEq (z : Form) (v lo hi : ℤ) (c : ℤ := 1) (lits : List Form := []) : List U := tIn z v (v + 1) lo hi c lits

/-! ### what they compute -/

theorem evS_tConst (σ : Val) (h0 : σ 0 = 1) (c : ℤ) : evS σ (tConst c) = 2 * c := by
  simp [tConst, evU, cst, h0]

theorem all_nil (σ : Val) : All σ [] := by simp [All]

theorem evS_tBase (σ : Val) (h0 : σ 0 = 1) (lits : List Form) (c : ℤ) (h : ∀ l ∈ lits, Lit (ev σ l)) :
    evS σ (tBase lits c) = 2 * (c * B (All σ lits)) := by
  unfold tBase
  cases lits with
  | nil => rw [evS_tConst σ h0, B_true (all_nil σ)]; ring
  | cons l ls => rw [evS_tAnd σ h0 _ _ _ h, ev_cst σ h0]; push_cast; ring

/-- the shifted form is the integer itself when all literals are 1, and at least `m` lower otherwise -/
theorem ev_shiftUp (σ : Val) (h0 : σ 0 = 1) (z : Form) (m : ℤ) (lits : List Form) (h : ∀ l ∈ lits, Lit (ev σ l))
    (y : ℤ) (hy : ev σ z = y) :
    ∃ k : ℤ, ev σ (shiftUp z m lits) = ((y - m * k : ℤ) : ℚ) ∧ 0 ≤ k ∧ (k = 0 ↔ All σ lits) := by
  cases lits with
  | nil => exact ⟨0, by simp [shiftUp, hy], le_refl _, by simp [All]⟩
  | cons l ls =>
    obtain ⟨s, h1, h2, h3⟩ := lits_sum ((l :: ls).map (ev σ)) (by simpa using h)
    simp only [List.length_map] at h2 h3
    refine ⟨((l :: ls).length : ℤ) - s, ?_, by omega, ?_⟩
    · simp only [shiftUp]
      rw [ev_append, ev_append, ev_smul, ev_sum, h1, ev_cst σ h0, hy]; push_cast; ring
    · constructor
      · intro hh; have := h3.mp (by omega); simpa [All] using this
      · intro hh; have := h3.mpr (by simpa [All] using hh); omega

theorem max_pair (x : ℤ) : max (((x + 1 : ℤ)) : ℚ) 0 - max ((x : ℤ) : ℚ) 0 = B (0 ≤ x) := by
  by_cases h : 0 ≤ x
  · rw [B_true h, max_eq_left (by exact_mod_cast (by omega : (0 : ℤ) ≤ x + 1)), max_eq_left (by exact_mod_cast h)]
    push_cast; ring
  · rw [B_false h, max_eq_right (by exact_mod_cast (by omega : x + 1 ≤ (0 : ℤ))), max_eq_right (by exact_mod_cast (by omega : x ≤ (0 : ℤ)))]
    ring

theorem evS_geNear (σ : Val) (h0 : σ 0 = 1) (z : Form) (θ lo hi c : ℤ) (lits : List Form) (h : ∀ l ∈ lits, Lit (ev σ l))
    (y : ℤ) (hy : ev σ z = y) (h1 : lo ≤ y) (h2 : y ≤ hi) (hθ : lo ≤ θ) :
    evS σ (geNear z θ (pw (hi - lo).toNat) c lits) = 2 * (c * B (θ ≤ y ∧ All σ lits)) := by
  set m := pw (hi - lo).toNat with hm
  have hmm : hi - lo < m := by have := lt_pw (hi - lo).toNat; rw [← hm] at this; omega
  obtain ⟨k, e, k0, k1⟩ := ev_shiftUp σ h0 z m lits h y hy
  have ha : ev σ (shiftUp z m lits ++ cst (1 - θ)) = ((y - m * k - θ + 1 : ℤ) : ℚ) := by
    rw [ev_append, e, ev_cst σ h0]; push_cast; ring
  have hb : ev σ (shiftUp z m lits ++ cst (-θ)) = ((y - m * k - θ : ℤ) : ℚ) := by
    rw [ev_append, e, ev_cst σ h0]; push_cast; ring
  have hp := max_pair (y - m * k - θ)
  have key : B (0 ≤ y - m * k - θ) = B (θ ≤ y ∧ All σ lits) := by
    apply B_congr
    constructor
    · intro hh
      have hk : k = 0 := by
        by_contra hne
        have : 1 ≤ k := by omega
        have : m ≤ m * k := by nlinarith
        omega
      exact ⟨by rw [hk] at hh; omega, k1.mp hk⟩
    · rintro ⟨a, b⟩; rw [k1.mpr b]; omega
  unfold geNear
  simp only [evS_cons, evS_nil, evU, ha, hb, ev_cst σ h0]
  rw [← key, ← hp]; push_cast; ring

theorem evS_ltNear (σ : Val) (h0 : σ 0 = 1) (z : Form) (θ lo hi c : ℤ) (lits : List Form) (h : ∀ l ∈ lits, Lit (ev σ l))
    (y : ℤ) (hy : ev σ z = y) (h1 : lo ≤ y) (h2 : y ≤ hi) (hθ : θ ≤ hi + 1) :
    evS σ (ltNear z θ (pw (hi - lo).toNat) c lits) = 2 * (c * B (y < θ ∧ All σ lits)) := by
  set m := pw (hi - lo).toNat with hm
  have hmm : hi - lo < m := by have := lt_pw (hi - lo).toNat; rw [← hm] at this; omega
  obtain ⟨k, e, k0, k1⟩ := ev_shiftUp σ h0 z (-m) lits h y hy
  have ha : ev σ (smul (-1) (shiftUp z (-m) lits) ++ cst θ) = ((θ - y - m * k - 1 + 1 : ℤ) : ℚ) := by
    rw [ev_append, ev_smul, e, ev_cst σ h0]; push_cast; ring
  have hb : ev σ (smul (-1) (shiftUp z (-m) lits) ++ cst (θ - 1)) = ((θ - y - m * k - 1 : ℤ) : ℚ) := by
    rw [ev_append, ev_smul, e, ev_cst σ h0]; push_cast; ring
  have hp := max_pair (θ - y - m * k - 1)
  have key : B (0 ≤ θ - y - m * k - 1) = B (y < θ ∧ All σ lits) := by
    apply B_congr
    constructor
    · intro hh
      have hk : k = 0 := by
        by_contra hne
        have : 1 ≤ k := by omega
        have : m ≤ m * k := by nlinarith
        omega
      exact ⟨by rw [hk] at hh; omega, k1.mp hk⟩
    · rintro ⟨a, b⟩; rw [k1.mpr b]; omega
  unfold ltNear
  simp only [evS_cons, evS_nil, evU, ha, hb, ev_cst σ h0]
  rw [← key, ← hp]; push_cast; ring

/-- the threshold gate: `c` if the integer is at least `θ` and all literals are 1, else 0 -/
theorem evS_tGe (σ : Val) (h0 : σ 0 = 1) (z : Form) (θ lo hi c : ℤ) (lits : List Form) (h : ∀ l ∈ lits, Lit (ev σ l))
    (y : ℤ) (hy : ev σ z = y) (h1 : lo ≤ y) (h2 : y ≤ hi) (hθ : lo ≤ θ) :
    evS σ (tGe z θ lo hi c lits) = 2 * (c * B (θ ≤ y ∧ All σ lits)) := by
  unfold tGe
  split_ifs with a b d
  · rw [B_false (by rintro ⟨x, _⟩; omega)]; simp
  · have : lits = [] := by simpa using b.2
    subst this
    rw [evS_tConst σ h0, B_true ⟨by omega, all_nil σ⟩]; ring
  · exact evS_geNear σ h0 z θ lo hi c lits h y hy h1 h2 hθ
  · rw [evS_append, evS_tBase σ h0 lits c h, evS_ltNear σ h0 z θ lo hi (-c) lits h y hy h1 h2 (by omega)]
    by_cases hA : All σ lits
    · by_cases hy' : θ ≤ y
      · rw [B_true hA, B_false (by rintro ⟨x, _⟩; omega), B_true ⟨hy', hA⟩]; push_cast; ring
      · rw [B_true hA, B_true ⟨by omega, hA⟩, B_false (by rintro ⟨x, _⟩; omega)]; push_cast; ring
    · rw [B_false hA, B_false (by rintro ⟨_, x⟩; exact hA x), B_false (by rintro ⟨_, x⟩; exact hA x)]; ring

/-- the lower threshold gate: `c` if the integer is below `θ` and all literals are 1, else 0 -/
theorem evS_tLt (σ : Val) (h0 : σ 0 = 1) (z : Form) (θ lo hi c : ℤ) (lits : List Form) (h : ∀ l ∈ lits, Lit (ev σ l))
    (y : ℤ) (hy : ev σ z = y) (h1 : lo ≤ y) (h2 : y ≤ hi) (hθ : θ ≤ hi + 1) :
    evS σ (tLt z θ lo hi c lits) = 2 * (c * B (y < θ ∧ All σ lits)) := by
  unfold tLt
  split_ifs with a b d
  · rw [B_false (by rintro ⟨x, _⟩; omega)]; simp
  · have : lits = [] := by simpa using b.2
    subst this
    rw [evS_tConst σ h0, B_true ⟨by omega, all_nil σ⟩]; ring
  · exact evS_ltNear σ h0 z θ lo hi c lits h y hy h1 h2 hθ
  · rw [evS_append, evS_tBase σ h0 lits c h, evS_geNear σ h0 z θ lo hi (-c) lits h y hy h1 h2 (by omega)]
    by_cases hA : All σ lits
    · by_cases hy' : θ ≤ y
      · rw [B_true hA, B_true ⟨hy', hA⟩, B_false (by rintro ⟨x, _⟩; omega)]; push_cast; ring
      · rw [B_true hA, B_false (by rintro ⟨x, _⟩; omega), B_true ⟨by omega, hA⟩]; push_cast; ring
    · rw [B_false hA, B_false (by rintro ⟨_, x⟩; exact hA x), B_false (by rintro ⟨_, x⟩; exact hA x)]; ring

/-- the window gate: `c` if the integer lies in `[a, b)` and all literals are 1, else 0 -/
theorem evS_tIn (σ : Val) (h0 : σ 0 = 1) (z : Form) (a b lo hi c : ℤ) (lits : List Form) (h : ∀ l ∈ lits, Lit (ev σ l))
    (y : ℤ) (hy : ev σ z = y) (h1 : lo ≤ y) (h2 : y ≤ hi) :
    evS σ (tIn z a b lo hi c lits) = 2 * (c * B (a ≤ y ∧ y < b ∧ All σ lits)) := by
  have hn : ∀ l ∈ ([] : List Form), Lit (ev σ l) := by simp
  unfold tIn
  simp only
  split_ifs with p q r s t
  · rw [B_false (by rintro ⟨x, x', _⟩; omega)]; simp
  · rw [evS_tLt σ h0 z _ lo hi c lits h y hy h1 h2 (by omega)]
    congr 2; apply B_congr
    constructor
    · rintro ⟨x, x'⟩; exact ⟨by omega, by omega, x'⟩
    · rintro ⟨x, x', x''⟩; exact ⟨by omega, x''⟩
  · rw [evS_tGe σ h0 z _ lo hi c lits h y hy h1 h2 (by omega)]
    congr 2; apply B_congr
    constructor
    · rintro ⟨x, x'⟩; exact ⟨by omega, by omega, x'⟩
    · rintro ⟨x, x', x''⟩; exact ⟨by omega, x''⟩
  · rw [evS_append, evS_tGe σ h0 z _ lo hi c lits h y hy h1 h2 (by omega),
      evS_tGe σ h0 z _ lo hi (-c) lits h y hy h1 h2 (by omega)]
    by_cases hA : All σ lits
    · by_cases ha : a ≤ y <;> by_cases hb : y < b
      · rw [B_true ⟨by omega, hA⟩, B_false (by rintro ⟨x, _⟩; omega), B_true ⟨ha, hb, hA⟩]; push_cast; ring
      · rw [B_true ⟨by omega, hA⟩, B_true ⟨by omega, hA⟩, B_false (by rintro ⟨_, x, _⟩; omega)]; push_cast; ring
      · rw [B_false (by rintro ⟨x, _⟩; omega), B_false (by rintro ⟨x, _⟩; omega), B_false (by rintro ⟨x, _⟩; omega)]; push_cast; ring
      · exfalso; omega
    · rw [B_false (by rintro ⟨_, x⟩; exact hA x), B_false (by rintro ⟨_, x⟩; exact hA x), B_false (by rintro ⟨_, _, x⟩; exact hA x)]
      push_cast; ring
  · have : lits = [] := by simpa using s
    subst this
    rw [evS_append, evS_tLt σ h0 z _ lo hi c [] hn y hy h1 h2 (by omega), evS_tLt σ h0 z _ lo hi (-c) [] hn y hy h1 h2 (by omega)]
    have hA := all_nil σ
    by_cases ha : a ≤ y <;> by_cases hb : y < b
    · rw [B_true ⟨by omega, hA⟩, B_false (by rintro ⟨x, _⟩; omega), B_true ⟨ha, hb, hA⟩]; push_cast; ring
    · rw [B_false (by rintro ⟨x, _⟩; omega), B_false (by rintro ⟨x, _⟩; omega), B_false (by rintro ⟨_, x, _⟩; omega)]; push_cast; ring
    · rw [B_true ⟨by omega, hA⟩, B_true ⟨by omega, hA⟩, B_false (by rintro ⟨x, _⟩; omega)]; push_cast; ring
    · exfalso; omega
  · have : lits = [] := by simpa using s
    subst this
    rw [evS_append, evS_tGe σ h0 z _ lo hi c [] hn y hy h1 h2 (by omega), evS_tGe σ h0 z _ lo hi (-c) [] hn y hy h1 h2 (by omega)]
    have hA := all_nil σ
    by_cases ha : a ≤ y <;> by_cases hb : y < b
    · rw [B_true ⟨by omega, hA⟩, B_false (by rintro ⟨x, _⟩; omega), B_true ⟨ha, hb, hA⟩]; push_cast; ring
    · rw [B_true ⟨by omega, hA⟩, B_true ⟨by omega, hA⟩, B_false (by rintro ⟨_, x, _⟩; omega)]; push_cast; ring
    · rw [B_false (by rintro ⟨x, _⟩; omega), B_false (by rintro ⟨x, _⟩; omega), B_false (by rintro ⟨x, _⟩; omega)]; push_cast; ring
    · exfalso; omega

/-- the equality gate: `c` if the integer is `v` and all literals are 1, else 0 -/
theorem evS_tEq (σ : Val) (h0 : σ 0 = 1) (z : Form) (v lo hi c : ℤ) (lits : List Form) (h : ∀ l ∈ lits, Lit (ev σ l))
    (y : ℤ) (hy : ev σ z = y) (h1 : lo ≤ y) (h2 : y ≤ hi) :
    evS σ (tEq z v lo hi c lits) = 2 * (c * B (y = v ∧ All σ lits)) := by
  unfold tEq
  rw [evS_tIn σ h0 z v (v + 1) lo hi c lits h y hy h1 h2]
  congr 2; apply B_congr
  constructor
  · rintro ⟨x, x', x''⟩; exact ⟨by omega, x''⟩
  · rintro ⟨x, x'⟩; exact ⟨by omega, by omega, x'⟩

end Chip
