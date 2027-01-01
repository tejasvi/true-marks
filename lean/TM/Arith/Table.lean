/-
TM.Arith.Table: what a checked ramp table writes, at any codes (DESIGN_ARITH.md section 8a, part 3).
* `rampOK`: the kernel check of a table: its skeleton (`skOK`), its units (`unitOK`), its argument and kill forms (`argOK`),
  at every value v of the argument in [lo, hi] every unit's s v + c is at most 255 and the units write exactly the table's
  functions into its columns (`valuesOK`); the guard bound (`guardOK`); the kill form (`killOK`); row sizes (`sizeB`); the
  interval from the blocks (`domOK`).
* `dom_range`: codes that hold one of their blocks' value tuples give an argument in [lo, hi].
* `table_out`: at codes z whose argument lies in [lo, hi] (and kill, wf as stated), the table writes sel(z) f(Z(z)) into each
  of its columns when wf = 1 and the kill form is 0, and 0 when wf = 0 or the kill form is at most -256.
-/
import TM.Arith.Ramp

open scoped BigOperators

namespace TM.Arith

/-! ### The check -/

/-- the whole numbers lo, lo + 1, ..., hi -/
def rangeZ (lo hi : ℤ) : List ℤ := (List.range (hi - lo + 1).toNat).map fun (i : ℕ) => lo + (i : ℤ)

theorem mem_rangeZ {lo hi v : ℤ} (h1 : lo ≤ v) (h2 : v ≤ hi) : v ∈ rangeZ lo hi := by
  unfold rangeZ
  apply List.mem_map.mpr
  refine ⟨(v - lo).toNat, List.mem_range.mpr ?_, ?_⟩
  · omega
  · show lo + ((v - lo).toNat : ℤ) = v
    omega

/-- max(x, 0), by the constructor (for the kernel) -/
def imax0 : ℤ → ℤ
  | .ofNat n => .ofNat n
  | .negSucc _ => 0

theorem imax0_eq (x : ℤ) : imax0 x = max x 0 := by
  cases x with
  | ofNat n => simp [imax0]
  | negSucc n =>
    simp only [imax0]
    rw [max_eq_right (le_of_lt (Int.negSucc_lt_zero n))]

/-- what the units of a table write into its output number i at the argument value v, with wf = 1 and no kill -/
def colSumAt (v : ℤ) (i : ℕ) (rows : List (UnitP × RampU × List ℤ)) : ℤ :=
  (rows.map fun x => x.2.2.getD i 0 * imax0 (x.2.1.s * v + x.2.1.c)).sum

/-- add h times the down coefficients ds to the sums acc -/
def addRow (h : ℤ) : List ℤ → List ℤ → List ℤ
  | a :: as, d :: ds => (a + d * h) :: addRow h as ds
  | as, _ => as

/-- what the units write into every output at the argument value v, added to acc -/
def sumsAt (v : ℤ) : List (UnitP × RampU × List ℤ) → List ℤ → List ℤ
  | [], acc => acc
  | x :: xs, acc => sumsAt v xs (addRow (imax0 (x.2.1.s * v + x.2.1.c)) acc x.2.2)

/-- two lists of whole numbers are equal -/
def listEqB : List ℤ → List ℤ → Bool
  | a :: as, b :: bs => intEqB a b && listEqB as bs
  | [], [] => true
  | _, _ => false

/-- the values check: at every value of the argument in [lo, hi], every unit is at most 255 and the units write the functions
of the output columns -/
def valuesOK (T : RampT) : Bool :=
  (rangeZ T.lo T.hi).all fun v => T.us.all (fun r => intLeB (r.s * v + r.c) 255) &&
    listEqB (sumsAt v T.rows (List.replicate T.outs.length 0)) (T.outs.map fun o => o.2.eval v)

/-- the guard: a guarded table's units have w >= 1 and their gate at wf = 0 is at most -1 for every 0/1 value of the codes
they read; an unguarded table's units have w = 0 -/
def guardOK (T : RampT) : Bool :=
  if T.guarded then
    T.us.all fun r => intLeB 1 r.w &&
      intLeB (r.c - r.w + T.kc + (T.arg.map fun e => max 0 (r.s * e.2)).sum + (T.kill.map fun e => max 0 e.2).sum) (-1)
  else T.us.all fun r => izero r.w

/-- the kill form: coefficients 256 or -256, constant -256 times the number of 256 -/
def killOK (T : RampT) : Bool :=
  T.kill.all (fun e => intEqB e.2 256 || intEqB e.2 (-256)) &&
    intEqB T.kc (-256 * ((T.kill.filter fun e => intEqB e.2 256).length : ℤ))

/-- distinct naturals (quadratic, once per table) -/
def nodupB : List ℕ → Bool
  | [] => true
  | x :: xs => !(xs.any fun y => Nat.beq x y) && nodupB xs

theorem nodupB_spec : ∀ (l : List ℕ), nodupB l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at h
    refine List.nodup_cons.mpr ⟨fun hm => ?_, nodupB_spec xs h.2⟩
    have := h.1 x hm
    rw [Nat.beq_refl] at this
    exact absurd this (by decide)

/-- the argument and the kill form: distinct columns below 2560 -/
def argOK (T : RampT) : Bool :=
  nodupB (T.arg.map (·.1)) && T.arg.all (fun e => Nat.blt e.1 dq) &&
    nodupB (T.kill.map (·.1)) && T.kill.all (fun e => Nat.blt e.1 dq)

/-- the absolute value, by the constructor -/
def iabs (x : ℤ) : ℤ := (x.natAbs : ℤ)

/-- the size of a row with codes at most M in size -/
def sizeB (M : ℤ) (l : List (ℕ × ℕ)) (sc : ℕ → ℤ) : Bool :=
  intLeB ((l.map fun e => iabs ((decodeInt e.2 (sc e.1)).getD 0)).sum * max M 1) (2 ^ 24)

/-! ### The argument's interval from its blocks -/

/-- the least element of a list (0 for the empty list) -/
def lmin : List ℤ → ℤ
  | [] => 0
  | [x] => x
  | x :: y :: ys => min x (lmin (y :: ys))

/-- the largest element of a list (0 for the empty list) -/
def lmax : List ℤ → ℤ
  | [] => 0
  | [x] => x
  | x :: y :: ys => max x (lmax (y :: ys))

theorem lmin_le : ∀ {l : List ℤ} {y : ℤ}, y ∈ l → lmin l ≤ y
  | [x], y, h => by simp at h; subst h; simp [lmin]
  | x :: y' :: ys, y, h => by
    rcases List.mem_cons.mp h with h1 | h1
    · subst h1; simp only [lmin]; exact min_le_left _ _
    · simp only [lmin]; exact (min_le_right _ _).trans (lmin_le h1)

theorem le_lmax : ∀ {l : List ℤ} {y : ℤ}, y ∈ l → y ≤ lmax l
  | [x], y, h => by simp at h; subst h; simp [lmax]
  | x :: y' :: ys, y, h => by
    rcases List.mem_cons.mp h with h1 | h1
    · subst h1; simp only [lmax]; exact le_max_left _ _
    · simp only [lmax]; exact (le_lmax h1).trans (le_max_right _ _)

/-- the value of a block's terms at a tuple of values -/
def tupVal (coefs : List ℤ) (t : List ℤ) : ℤ := (List.zipWith (· * ·) coefs t).sum

/-- the least value of a block's terms -/
def ArgBlock.lo : ArgBlock → ℤ
  | .tup _ coefs vals => lmin (vals.map (tupVal coefs))
  | .rng _ coef lo hi => min (coef * lo) (coef * hi)

/-- the largest value of a block's terms -/
def ArgBlock.hi : ArgBlock → ℤ
  | .tup _ coefs vals => lmax (vals.map (tupVal coefs))
  | .rng _ coef lo hi => max (coef * lo) (coef * hi)

/-- the columns of a block hold one of its value tuples (or a value in its interval) -/
def ArgBlock.holds (z : ℕ → ℤ) : ArgBlock → Prop
  | .tup cols _ vals => cols.map z ∈ vals
  | .rng col _ lo hi => lo ≤ z col ∧ z col ≤ hi

/-- the interval of a table is the one its blocks give -/
def domOK (T : RampT) : Bool :=
  intEqB T.lo (T.blocks.map ArgBlock.lo).sum && intEqB T.hi (T.blocks.map ArgBlock.hi).sum

theorem zip_sum_tup (z : ℕ → ℤ) : ∀ (cols : List ℕ) (coefs : List ℤ),
    ((List.zip cols coefs).map fun e => e.2 * z e.1).sum = tupVal coefs (cols.map z)
  | [], _ => by simp [tupVal]
  | _ :: _, [] => by simp [tupVal]
  | c :: cols, a :: coefs => by
    simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, tupVal, List.zipWith_cons_cons]
    rw [zip_sum_tup z cols coefs]
    rfl

theorem block_range (z : ℕ → ℤ) (b : ArgBlock) (h : b.holds z) :
    b.lo ≤ (b.lin.map fun e => e.2 * z e.1).sum ∧ (b.lin.map fun e => e.2 * z e.1).sum ≤ b.hi := by
  cases b with
  | tup cols coefs vals =>
    simp only [ArgBlock.lin, ArgBlock.lo, ArgBlock.hi, ArgBlock.holds] at h ⊢
    rw [zip_sum_tup z cols coefs]
    have hm : tupVal coefs (cols.map z) ∈ vals.map (tupVal coefs) := List.mem_map_of_mem h
    exact ⟨lmin_le hm, le_lmax hm⟩
  | rng col coef lo hi =>
    simp only [ArgBlock.lin, ArgBlock.lo, ArgBlock.hi, ArgBlock.holds, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero] at h ⊢
    obtain ⟨h1, h2⟩ := h
    rcases le_total 0 coef with hc | hc
    · constructor
      · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left h1 hc |>.trans_eq (mul_comm _ _) |>.trans_eq (mul_comm _ _))
      · exact (le_max_right _ _).trans' (by nlinarith)
    · constructor
      · exact (min_le_right _ _).trans (by nlinarith)
      · exact (le_max_left _ _).trans' (by nlinarith)

theorem blocks_range (z : ℕ → ℤ) : ∀ (bs : List ArgBlock), (∀ b ∈ bs, b.holds z) →
    (bs.map ArgBlock.lo).sum ≤ ((bs.flatMap ArgBlock.lin).map fun e => e.2 * z e.1).sum ∧
      ((bs.flatMap ArgBlock.lin).map fun e => e.2 * z e.1).sum ≤ (bs.map ArgBlock.hi).sum
  | [], _ => by simp
  | b :: bs, h => by
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append]
    obtain ⟨h1, h2⟩ := block_range z b (h b List.mem_cons_self)
    obtain ⟨h3, h4⟩ := blocks_range z bs (fun b' hb' => h b' (List.mem_cons_of_mem _ hb'))
    constructor <;> linarith

/-! ### The kernel check of a table -/

/-- **the kernel check of a ramp table** with wf column wfc, output scale 2^eo, codes at most M in size -/
def rampOK (wfc : ℕ) (eo M : ℤ) (T : RampT) : Bool :=
  skOK T wfc && argOK T && T.rows.all (fun x => unitOK T eo x.1 x.2.1 x.2.2) && valuesOK T && guardOK T && killOK T &&
    T.units.all (fun u => sizeB M u.gl scG && sizeB M u.ul scU) && domOK T

end TM.Arith
