/-
TM.Arith.Ramp: ramp tables, the unit of the arithmetic layers' certificate (cert_arith.py), and the forms of their units.
A ramp table is a block of consecutive units of a layer that share one argument Z (a whole-number linear form of the codes) and
one selector (the up form); unit i has the gate s_i Z + c_i + w_i (wf - 1) + kill, where kill is a form shared by the table
(the product tests' mismatch of the x_B code, 0 elsewhere) and w_i the guard weight on wf.
* `unitFormOK`: the kernel check that a stored unit has exactly these forms (gate, up) and writes only the table's columns.
* `gN_form`, `uN_form`: then its gate and up forms at any codes are s Z + c + w (z wf - 1) + kill and the selector.
-/
import TM.Arith.Sums

open scoped BigOperators

namespace TM.Arith

/-! ### Sums over the columns, for any width -/

theorem sumFin_congr {d : ℕ} {f g : ℕ → ℤ} (h : ∀ c, c < d → f c = g c) :
    ∑ c : Fin d, f c.val = ∑ c : Fin d, g c.val := Finset.sum_congr rfl fun c _ => h c.val c.isLt

theorem sumFin_add {d : ℕ} (f g : ℕ → ℤ) : ∑ c : Fin d, (f c.val + g c.val) = ∑ c : Fin d, f c.val + ∑ c : Fin d, g c.val :=
  Finset.sum_add_distrib

theorem sumFin_mul {d : ℕ} (a : ℤ) (f : ℕ → ℤ) : ∑ c : Fin d, a * f c.val = a * ∑ c : Fin d, f c.val :=
  (Finset.mul_sum _ _ _).symm

theorem sumFin_single {d : ℕ} (k : ℕ) (hk : k < d) (x : ℤ) :
    ∑ c : Fin d, (if c.val = k then x else 0) = x := by
  rw [Finset.sum_eq_single ⟨k, hk⟩]
  · simp
  · intro c _ hne
    rw [if_neg]
    intro h'
    exact hne (Fin.ext h')
  · intro h'
    exact absurd (Finset.mem_univ _) h'

theorem sumFin_split {d : ℕ} (F A B : ℕ → ℤ) (h : ∀ c, c < d → F c = A c + B c) :
    ∑ c : Fin d, F c.val = ∑ c : Fin d, A c.val + ∑ c : Fin d, B c.val := by
  rw [sumFin_congr h]; exact Finset.sum_add_distrib

theorem sumFin_lin3 {d : ℕ} (a y : ℤ) (k : ℕ) (hk : k < d) (X Y : ℕ → ℤ) :
    ∑ c : Fin d, (a * X c.val + (if c.val = k then y else 0) + Y c.val) =
      a * ∑ c : Fin d, X c.val + y + ∑ c : Fin d, Y c.val := by
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, sumFin_single k hk]

/-- the value of a linear form at the codes, as a sum over the columns -/
noncomputable def colSum (l : LinZ) (z : ℕ → ℤ) : ℤ := ∑ c : Fin dq, LinZ.coef l c.val * z c.val

/-! ### Ramp tables -/

/-- a unit of a ramp table: gate s Z + c + w (wf - 1) + kill -/
structure RampU where
  s : ℤ
  c : ℤ
  w : ℤ

/-- the balanced residue of v modulo m: in [-(m-1)/2, (m-1)/2] -/
def balZ (m : ℕ) (v : ℤ) : ℤ := if v % (m : ℤ) > ((m : ℤ) - 1) / 2 then v % (m : ℤ) - m else v % (m : ℤ)

/-- what a table writes into one of its columns, as a function of its argument -/
inductive Fn
  | bal (m : ℕ)
  | bit (m b : ℕ)
  | min1
  | zero
  | neg
  | comb (m : ℕ)
  | geK (k : ℤ)

def Fn.eval : Fn → ℤ → ℤ
  | .bal m, v => balZ m v
  | .bit m b, v => if (balZ m v + ((m : ℤ) - 1) / 2).toNat.testBit b then 1 else 0
  | .min1, v => min v 1
  | .zero, v => if v = 0 then 1 else 0
  | .neg, v => if v < 0 then 1 else 0
  | .comb m, v => if v % (m : ℤ) = 0 then 1 else 0
  | .geK k, v => if k ≤ v then 1 else 0

/-- a block of the argument of a table: columns with their coefficients and the value tuples the columns can hold (`tup`),
or one column with its coefficient and the interval of its values (`rng`) -/
inductive ArgBlock
  | tup (cols : List ℕ) (coefs : List ℤ) (vals : List (List ℤ))
  | rng (col : ℕ) (coef : ℤ) (lo hi : ℤ)

/-- the terms of a block, as a linear form -/
def ArgBlock.lin : ArgBlock → LinZ
  | .tup cols coefs _ => List.zip cols coefs
  | .rng col coef _ _ => [(col, coef)]

/-- an entry of a table's column skeleton: column, argument coefficient, whether it is the wf column, kill coefficient -/
structure SkE where
  col : ℕ
  a : ℤ
  w : Bool
  k : ℤ

/-- **a ramp table**: its units (consecutive units of the layer), their certificate entries (s, c, w) and down coefficients
(aligned with the output columns), its column skeleton, its argument in blocks, kill form and constant, selector form and
constant, the interval of the argument, its output columns (increasing) with their functions, and whether it is guarded by wf -/
structure RampT where
  units : List UnitP
  us : List RampU
  dd : List (List ℤ)
  sk : List SkE
  blocks : List ArgBlock
  kill : LinZ
  kc : ℤ
  sel : LinZ
  sc : ℤ
  lo : ℤ
  hi : ℤ
  outs : List (ℕ × Fn)
  guarded : Bool

/-- the argument of a table: the terms of its blocks -/
def RampT.arg (T : RampT) : LinZ := T.blocks.flatMap ArgBlock.lin

/-- the units of a table with their certificate entries and down coefficients -/
def RampT.rows (T : RampT) : List (UnitP × RampU × List ℤ) := List.zip T.units (List.zip T.us T.dd)

/-- the expected gate coefficient of unit r at column c (wf column wfc) -/
def expG (T : RampT) (wfc : ℕ) (r : RampU) (c : ℕ) : ℤ :=
  r.s * LinZ.coef T.arg c + (if c = wfc then r.w else 0) + LinZ.coef T.kill c

/-! #### Tests for the kernel (Bool only) -/

def intEqB : ℤ → ℤ → Bool
  | .ofNat m, .ofNat n => Nat.beq m n
  | .negSucc m, .negSucc n => Nat.beq m n
  | _, _ => false

theorem intEqB_iff {a b : ℤ} : intEqB a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [intEqB]

/-- a whole number is 0 -/
def izero (x : ℤ) : Bool := intEqB x 0

theorem izero_iff {x : ℤ} : izero x = true ↔ x = 0 := intEqB_iff

/-- a ≤ b -/
def intLeB (a b : ℤ) : Bool := match b - a with
  | .ofNat _ => true
  | .negSucc _ => false

theorem intLeB_iff {a b : ℤ} : intLeB a b = true ↔ a ≤ b := by
  unfold intLeB
  constructor
  · intro h
    split at h
    · rename_i n hn; rw [Int.ofNat_eq_coe] at hn; omega
    · exact absurd h (by decide)
  · intro h
    split
    · rfl
    · rename_i n hn; rw [Int.negSucc_eq] at hn; omega

/-- decoded bits equal x -/
def decIs (bits : ℕ) (s : ℤ) (x : ℤ) : Bool := match decodeInt bits s with
  | some y => intEqB y x
  | none => false

theorem decIs_spec {bits : ℕ} {s x : ℤ} (h : decIs bits s x = true) : decodeInt bits s = some x := by
  unfold decIs at h
  split at h
  · rename_i y hy; rw [hy, intEqB_iff.mp h]
  · exact absurd h (by decide)

theorem nbeq_iff {a b : ℕ} : Nat.beq a b = true ↔ a = b := ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl a⟩

theorem nblt_iff {a b : ℕ} : Nat.blt a b = true ↔ a < b := by simp [Nat.blt_eq]

/-- strictly increasing naturals below 2560 -/
def incN : List ℕ → Bool
  | [] => true
  | [x] => Nat.blt x dq
  | x :: y :: rest => Nat.blt x y && incN (y :: rest)

theorem incN_cons : ∀ (x : ℕ) (l : List ℕ), incN (x :: l) = true → (∀ y ∈ l, x < y) ∧ x < dq ∧ incN l = true
  | x, [], h => by
    simp only [incN] at h
    exact ⟨by simp, nblt_iff.mp h, rfl⟩
  | x, y :: rest, h => by
    simp only [incN, Bool.and_eq_true] at h
    have hxy : x < y := nblt_iff.mp h.1
    obtain ⟨h1, h2, _⟩ := incN_cons y rest h.2
    refine ⟨fun z hz => ?_, by omega, h.2⟩
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hxy
    · exact lt_trans hxy (h1 z hz)

theorem incN_spec : ∀ (l : List ℕ), incN l = true → l.Nodup ∧ ∀ x ∈ l, x < dq
  | [], _ => by simp
  | x :: l, h => by
    obtain ⟨h1, h2, h3⟩ := incN_cons x l h
    obtain ⟨ih1, ih2⟩ := incN_spec l h3
    refine ⟨List.nodup_cons.mpr ⟨fun hm => absurd (h1 x hm) (lt_irrefl x), ih1⟩, fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact h2
    · exact ih2 y hy

/-- a row's columns are strictly increasing and below 2560 -/
def incB (l : List (ℕ × ℕ)) : Bool := incN (l.map (·.1))

theorem incB_spec {l : List (ℕ × ℕ)} (h : incB l = true) : (l.map (·.1)).Nodup ∧ ∀ e ∈ l, e.1 < dq := by
  obtain ⟨h1, h2⟩ := incN_spec _ h
  exact ⟨h1, fun e he => h2 e.1 (List.mem_map_of_mem he)⟩

/-- **the walk**: the entries of a row are exactly the nonzero expected (column, value) pairs xs, in order, each decoding
at the scale s to its value -/
def walkE (s : ℤ) : LinZ → List (ℕ × ℕ) → Bool
  | [], es => es.isEmpty
  | x :: xs, [] => izero x.2 && walkE s xs []
  | x :: xs, e :: es =>
    if izero x.2 then !(Nat.beq e.1 x.1) && walkE s xs (e :: es)
    else Nat.beq e.1 x.1 && decIs e.2 s x.2 && walkE s xs es

theorem decodeInt_zero' (s : ℤ) : decodeInt 0 s = some 0 := by unfold decodeInt; simp

theorem walkE_spec (s : ℤ) : ∀ (xs : LinZ) (es : List (ℕ × ℕ)), (xs.map (·.1)).Nodup → walkE s xs es = true →
    (∀ c, (decodeInt (bitsAt es c) s).getD 0 = LinZ.coef xs c) ∧ (∀ e ∈ es, (decodeInt e.2 s).isSome = true)
  | [], es, _, h => by
    simp only [walkE, List.isEmpty_iff] at h
    subst h
    refine ⟨fun c => ?_, by simp⟩
    simp [bitsAt, LinZ.coef, decodeInt_zero']
  | x :: xs, [], hnd, h => by
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [walkE, Bool.and_eq_true] at h
    have hx0 := izero_iff.mp h.1
    obtain ⟨ih, _⟩ := walkE_spec s xs [] hnd.2 h.2
    refine ⟨fun c => ?_, by simp⟩
    simp only [LinZ.coef]
    split_ifs with hc
    · simp [bitsAt, decodeInt_zero', hx0]
    · exact ih c
  | x :: xs, e :: es, hnd, h => by
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [walkE] at h
    split_ifs at h with hz
    · simp only [Bool.and_eq_true] at h
      obtain ⟨ih, ihd⟩ := walkE_spec s xs (e :: es) hnd.2 h.2
      refine ⟨fun c => ?_, ihd⟩
      simp only [LinZ.coef]
      split_ifs with hc
      · rw [← hc, ih x.1, coef_not_mem hnd.1, izero_iff.mp hz]
      · exact ih c
    · simp only [Bool.and_eq_true] at h
      obtain ⟨⟨he1', he2⟩, hw⟩ := h
      have he1 := nbeq_iff.mp he1'
      have hdec := decIs_spec he2
      obtain ⟨ih, ihd⟩ := walkE_spec s xs es hnd.2 hw
      refine ⟨fun c => ?_, ?_⟩
      · simp only [LinZ.coef, bitsAt]
        by_cases hc : x.1 = c
        · rw [if_pos (he1.trans hc), if_pos hc, hdec]; rfl
        · rw [if_neg (fun h' => hc (he1.symm.trans h')), if_neg hc]
          exact ih c
      · intro e' he'
        rcases List.mem_cons.mp he' with rfl | he'
        · rw [hdec]; rfl
        · exact ihd e' he'

/-- the non-anchor entries of a row -/
def nonAnc (l : List (ℕ × ℕ)) : List (ℕ × ℕ) := l.filter fun e => !anc e.1

theorem bitsAt_nonAnc (l : List (ℕ × ℕ)) {c : ℕ} (hc : anc c = false) : bitsAt (nonAnc l) c = bitsAt l c := by
  induction l with
  | nil => rfl
  | cons e es ih =>
    unfold nonAnc at ih ⊢
    rw [List.filter_cons]
    by_cases he : anc e.1 = true
    · have hne : e.1 ≠ c := by intro h'; rw [h'] at he; rw [he] at hc; exact absurd hc (by decide)
      simp only [he, Bool.not_true, Bool.false_eq_true, if_false, bitsAt, hne]
      exact ih
    · have he' : anc e.1 = false := by simpa using he
      simp only [he', Bool.not_false, if_true, bitsAt]
      split_ifs <;> [rfl; exact ih]

theorem nonAnc_sub {l : List (ℕ × ℕ)} {e : ℕ × ℕ} (h : e ∈ nonAnc l) : e ∈ l ∧ anc e.1 = false := by
  unfold nonAnc at h
  rw [List.mem_filter] at h
  exact ⟨h.1, by simpa using h.2⟩

/-- the anchor entries of a row decode at the scale s -/
def ancDec (l : List (ℕ × ℕ)) (s : ℤ) : Bool := (l.filter fun e => anc e.1).all fun e => (decodeInt e.2 s).isSome

/-- the sum of the anchor entries of a row, decoded at the scale s -/
def ancSum (l : List (ℕ × ℕ)) (s : ℤ) : ℤ := ((l.filter fun e => anc e.1).map fun e => (decodeInt e.2 s).getD 0).sum

/-- the expected gate entries of unit r: along the skeleton, s a + [wf] w + k -/
def skX (r : RampU) (t : SkE) : ℤ := r.s * t.a + (if t.w then r.w else 0) + t.k

def gExp (T : RampT) (r : RampU) : LinZ := T.sk.map fun t => (t.col, skX r t)

/-- the expected down entries of a unit: its down coefficients at the output columns -/
def dExp (T : RampT) (dd : List ℤ) : LinZ := List.zip (T.outs.map (·.1)) dd

/-- **the kernel check of one unit of a table** -/
def unitOK (T : RampT) (eo : ℤ) (u : UnitP) (r : RampU) (dd : List ℤ) : Bool :=
  incB u.gl && incB u.ul && incB u.dl &&
  walkE 17 (gExp T r) (nonAnc u.gl) && ancDec u.gl 3 && intEqB (ancSum u.gl 3) (r.c - r.w + T.kc) &&
  walkE 10 T.sel (nonAnc u.ul) && ancDec u.ul (-4) && intEqB (ancSum u.ul (-4)) T.sc &&
  walkE (eo - 7) (dExp T dd) u.dl

/-- **the kernel check of a table's skeleton**: strictly increasing columns below 2560, no anchor; it lists the argument,
the wf column and the kill form with their coefficients; the selector and output columns strictly increasing, no anchor in
the selector; as many certificate entries as units -/
def skOK (T : RampT) (wfc : ℕ) : Bool :=
  incN (T.sk.map (·.col)) && T.sk.all (fun t => !anc t.col) &&
  T.sk.all (fun t => intEqB t.a (LinZ.coef T.arg t.col) && (t.w == Nat.beq t.col wfc) &&
    intEqB t.k (LinZ.coef T.kill t.col)) &&
  T.arg.all (fun e => izero e.2 || T.sk.any fun t => Nat.beq t.col e.1) &&
  T.kill.all (fun e => izero e.2 || T.sk.any fun t => Nat.beq t.col e.1) &&
  (T.us.all (fun r => izero r.w) || T.sk.any fun t => Nat.beq t.col wfc) &&
  incN (T.sel.map (·.1)) && T.sel.all (fun e => !anc e.1) && incN (T.outs.map (·.1)) &&
  Nat.beq T.units.length T.us.length && Nat.beq T.units.length T.dd.length

/-! #### What the checks give -/

theorem coef_mem {l : LinZ} {c : ℕ} (h : LinZ.coef l c ≠ 0) : ∃ e ∈ l, e.1 = c ∧ e.2 = LinZ.coef l c := by
  induction l with
  | nil => simp [LinZ.coef] at h
  | cons e es ih =>
    simp only [LinZ.coef] at h ⊢
    split_ifs at h ⊢ with he
    · exact ⟨e, List.mem_cons_self, he, rfl⟩
    · obtain ⟨e', he', h1, h2⟩ := ih h
      exact ⟨e', List.mem_cons_of_mem _ he', h1, h2⟩

theorem coef_map_mem (f : SkE → ℤ) : ∀ {sk : List SkE}, (sk.map (·.col)).Nodup → ∀ {t : SkE}, t ∈ sk →
    LinZ.coef (sk.map fun t => (t.col, f t)) t.col = f t
  | [], _, _, ht => by simp at ht
  | t' :: rest, hnd, t, ht => by
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [List.map_cons, LinZ.coef]
    by_cases hc : t'.col = t.col
    · rcases List.mem_cons.mp ht with rfl | ht'
      · rw [if_pos rfl]
      · exact absurd (hc ▸ List.mem_map_of_mem (f := (·.col)) ht') hnd.1
    · rw [if_neg hc]
      rcases List.mem_cons.mp ht with rfl | ht'
      · exact absurd rfl hc
      · exact coef_map_mem f hnd.2 ht'

theorem walkE_sub (s : ℤ) : ∀ (xs : LinZ) (es : List (ℕ × ℕ)), walkE s xs es = true → ∀ e ∈ es, e.1 ∈ xs.map (·.1)
  | [], es, h => by simp only [walkE, List.isEmpty_iff] at h; subst h; simp
  | x :: xs, [], _ => by simp
  | x :: xs, e :: es, h => by
    simp only [walkE] at h
    split_ifs at h with hz
    · simp only [Bool.and_eq_true] at h
      intro e' he'
      exact List.mem_cons_of_mem _ (walkE_sub s xs (e :: es) h.2 e' he')
    · simp only [Bool.and_eq_true] at h
      obtain ⟨⟨he1', _⟩, hw⟩ := h
      have he1 := nbeq_iff.mp he1'
      intro e' he'
      rcases List.mem_cons.mp he' with rfl | he'
      · simp [he1]
      · exact List.mem_cons_of_mem _ (walkE_sub s xs es hw e' he')

theorem unitOK_parts {T : RampT} {eo : ℤ} {u : UnitP} {r : RampU} {dd : List ℤ} (h : unitOK T eo u r dd = true) :
    incB u.gl = true ∧ incB u.ul = true ∧ incB u.dl = true ∧ walkE 17 (gExp T r) (nonAnc u.gl) = true ∧
    ancDec u.gl 3 = true ∧ ancSum u.gl 3 = r.c - r.w + T.kc ∧ walkE 10 T.sel (nonAnc u.ul) = true ∧
    ancDec u.ul (-4) = true ∧ ancSum u.ul (-4) = T.sc ∧ walkE (eo - 7) (dExp T dd) u.dl = true := by
  unfold unitOK at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h
  exact ⟨h1, h2, h3, h4, h5, intEqB_iff.mp h6, h7, h8, intEqB_iff.mp h9, h10⟩

theorem skOK_parts {T : RampT} {wfc : ℕ} (h : skOK T wfc = true) :
    (T.sk.map (·.col)).Nodup ∧ (∀ t ∈ T.sk, t.col < dq ∧ anc t.col = false) ∧
    (∀ t ∈ T.sk, t.a = LinZ.coef T.arg t.col ∧ t.w = Nat.beq t.col wfc ∧ t.k = LinZ.coef T.kill t.col) ∧
    (∀ e ∈ T.arg, e.2 = 0 ∨ ∃ t ∈ T.sk, t.col = e.1) ∧ (∀ e ∈ T.kill, e.2 = 0 ∨ ∃ t ∈ T.sk, t.col = e.1) ∧
    ((∀ r ∈ T.us, r.w = 0) ∨ ∃ t ∈ T.sk, t.col = wfc) ∧
    (T.sel.map (·.1)).Nodup ∧ (∀ e ∈ T.sel, e.1 < dq ∧ anc e.1 = false) ∧ (T.outs.map (·.1)).Nodup ∧
    T.units.length = T.us.length ∧ T.units.length = T.dd.length := by
  unfold skOK at h
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', Bool.or_eq_true, List.any_eq_true,
    beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := h
  obtain ⟨hnd, hlt⟩ := incN_spec _ h1
  obtain ⟨hnd2, hlt2⟩ := incN_spec _ h7
  obtain ⟨hnd3, _⟩ := incN_spec _ h9
  refine ⟨hnd, fun t ht => ⟨hlt t.col (List.mem_map_of_mem ht), h2 t ht⟩, fun t ht => ?_, fun e he => ?_,
    fun e he => ?_, ?_, hnd2, fun e he => ⟨hlt2 e.1 (List.mem_map_of_mem he), h8 e he⟩, hnd3, nbeq_iff.mp h10,
    nbeq_iff.mp h11⟩
  · obtain ⟨⟨a1, a2⟩, a3⟩ := h3 t ht
    exact ⟨intEqB_iff.mp a1, a2, intEqB_iff.mp a3⟩
  · rcases h4 e he with a | ⟨t, ht, a⟩
    · exact Or.inl (izero_iff.mp a)
    · exact Or.inr ⟨t, ht, nbeq_iff.mp a⟩
  · rcases h5 e he with a | ⟨t, ht, a⟩
    · exact Or.inl (izero_iff.mp a)
    · exact Or.inr ⟨t, ht, nbeq_iff.mp a⟩
  · rcases h6 with a | ⟨t, ht, a⟩
    · exact Or.inl fun r hr => izero_iff.mp (a r hr)
    · exact Or.inr ⟨t, ht, nbeq_iff.mp a⟩

/-- **the skeleton gives the expected gate coefficients** -/
theorem coef_gExp {T : RampT} {wfc : ℕ} (hT : skOK T wfc = true) {r : RampU} (hr : r ∈ T.us) (c : ℕ) :
    LinZ.coef (gExp T r) c = expG T wfc r c := by
  obtain ⟨hnd, hsk, hval, harg, hkill, hwf, _⟩ := skOK_parts hT
  by_cases hc : ∃ t ∈ T.sk, t.col = c
  · obtain ⟨t, ht, rfl⟩ := hc
    unfold gExp
    rw [coef_map_mem (skX r) hnd ht]
    obtain ⟨h1, h2, h3⟩ := hval t ht
    unfold skX expG
    rw [h1, h2, h3]
    congr 2
    by_cases hw : t.col = wfc
    · rw [if_pos hw, hw, Nat.beq_refl]; rfl
    · have hb : Nat.beq t.col wfc = false := by
        cases hb' : Nat.beq t.col wfc
        · rfl
        · exact absurd (nbeq_iff.mp hb') hw
      rw [if_neg hw, hb]; rfl
  · simp only [not_exists, not_and] at hc
    have h0 : LinZ.coef (gExp T r) c = 0 := by
      apply coef_not_mem
      intro hm
      unfold gExp at hm
      simp only [List.map_map, List.mem_map, Function.comp] at hm
      obtain ⟨t, ht, htc⟩ := hm
      exact hc t ht htc
    rw [h0]
    unfold expG
    have ha : LinZ.coef T.arg c = 0 := by
      by_contra hne
      obtain ⟨e, he, he1, he2⟩ := coef_mem hne
      rcases harg e he with h' | ⟨t, ht, htc⟩
      · exact hne (he2 ▸ h')
      · exact hc t ht (htc.trans he1)
    have hk : LinZ.coef T.kill c = 0 := by
      by_contra hne
      obtain ⟨e, he, he1, he2⟩ := coef_mem hne
      rcases hkill e he with h' | ⟨t, ht, htc⟩
      · exact hne (he2 ▸ h')
      · exact hc t ht (htc.trans he1)
    have hw : (if c = wfc then r.w else 0) = 0 := by
      split_ifs with hcw
      · rcases hwf with h' | ⟨t, ht, htc⟩
        · exact h' r hr
        · exact absurd (htc.trans hcw.symm) (hc t ht)
      · rfl
    rw [ha, hk, hw]; ring

/-- the anchors' part of a row, as a sum over the columns -/
theorem sum_anchors' (l : List (ℕ × ℕ)) (s : ℤ) (hl : incB l = true) :
    ∑ c : Fin dq, (if anc c.val then (decodeInt (bitsAt l c.val) s).getD 0 else 0) = ancSum l s := by
  obtain ⟨hnd, hlt⟩ := incB_spec hl
  have := sum_bitsAt (d := dq) (fun c b => if anc c then (decodeInt b s).getD 0 else 0)
    (fun c => by simp [decodeInt_zero']) l hnd hlt
  rw [this]
  unfold ancSum
  clear this hnd hlt hl
  induction l with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    split_ifs with h <;> simp [h, ih]

theorem anc_not_sk {T : RampT} {wfc : ℕ} (hT : skOK T wfc = true) {c : ℕ} (hc : anc c = true) {r : RampU} :
    LinZ.coef (gExp T r) c = 0 := by
  obtain ⟨_, hsk, _⟩ := skOK_parts hT
  apply coef_not_mem
  intro hm
  unfold gExp at hm
  simp only [List.map_map, List.mem_map, Function.comp] at hm
  obtain ⟨t, ht, htc⟩ := hm
  have := (hsk t ht).2
  rw [htc, hc] at this
  exact absurd this (by decide)

/-- **the gate form of a unit of a table** at any codes -/
theorem gN_form {T : RampT} {wfc : ℕ} {eo : ℤ} {u : UnitP} {r : RampU} {dd : List ℤ}
    (h : unitOK T eo u r dd = true) (hT : skOK T wfc = true) (hr : r ∈ T.us) (z : ℕ → ℤ) :
    gN u z = (r.c - r.w + T.kc) + r.s * colSum T.arg z + r.w * z wfc + colSum T.kill z := by
  obtain ⟨hcg, _, _, hwg, _, hanc, _⟩ := unitOK_parts h
  obtain ⟨hnd, _, _, _, _, _, _⟩ := skOK_parts hT
  have hndG : ((gExp T r).map (·.1)).Nodup := by
    unfold gExp; simp only [List.map_map, Function.comp]; exact hnd
  obtain ⟨hwalk, _⟩ := walkE_spec 17 (gExp T r) (nonAnc u.gl) hndG hwg
  obtain ⟨_, _, _, _, _, _, _⟩ := skOK_parts hT
  have hwlt : wfc < dq ∨ ∀ r' ∈ T.us, r'.w = 0 := by
    obtain ⟨_, hsk, _, _, _, hwf, _⟩ := skOK_parts hT
    rcases hwf with h' | ⟨t, ht, htc⟩
    · exact Or.inr h'
    · exact Or.inl (htc ▸ (hsk t ht).1)
  have hpt : ∀ c : ℕ, c < dq → coefAt u.gl scG c * zz z c =
      (if anc c then (decodeInt (bitsAt u.gl c) 3).getD 0 else 0) + expG T wfc r c * z c := by
    intro c hc
    rw [← coef_gExp hT hr c]
    by_cases ha : anc c = true
    · rw [anc_not_sk hT ha]
      simp only [ha, if_true, zz, coefAt, scG, mul_one, zero_mul, add_zero]
    · have ha' : anc c = false := by simpa using ha
      have hzz : zz z c = z c := by simp [zz, ha']
      have hsc : scG c = 17 := by simp [scG, ha']
      rw [hzz, if_neg ha, zero_add]
      congr 1
      unfold coefAt
      rw [hsc, ← bitsAt_nonAnc u.gl ha', hwalk c]
  have h1 : gN u z = ∑ c : Fin dq, (if anc c.val then (decodeInt (bitsAt u.gl c.val) 3).getD 0 else 0) +
      ∑ c : Fin dq, expG T wfc r c.val * z c.val :=
    sumFin_split (d := dq) (fun c => coefAt u.gl scG c * zz z c)
      (fun c => if anc c then (decodeInt (bitsAt u.gl c) 3).getD 0 else 0) (fun c => expG T wfc r c * z c) hpt
  rw [h1, sum_anchors' u.gl 3 hcg, hanc]
  rcases hwlt with hwlt | hw0
  · have hexp : ∀ c : ℕ, c < dq → expG T wfc r c * z c =
        r.s * (LinZ.coef T.arg c * z c) + (if c = wfc then r.w * z wfc else 0) + LinZ.coef T.kill c * z c := by
      intro c _
      unfold expG
      split_ifs with hcw
      · rw [hcw]; ring
      · ring
    have h2 : ∑ c : Fin dq, expG T wfc r c.val * z c.val = r.s * colSum T.arg z + r.w * z wfc + colSum T.kill z :=
      (sumFin_congr (d := dq) hexp).trans (sumFin_lin3 (d := dq) r.s (r.w * z wfc) wfc hwlt
        (fun c => LinZ.coef T.arg c * z c) (fun c => LinZ.coef T.kill c * z c))
    rw [h2]; ring
  · have hw : r.w = 0 := hw0 r hr
    have hexp : ∀ c : ℕ, c < dq → expG T wfc r c * z c =
        r.s * (LinZ.coef T.arg c * z c) + LinZ.coef T.kill c * z c := by
      intro c _
      unfold expG
      rw [hw]; split_ifs <;> ring
    have h2 : ∑ c : Fin dq, expG T wfc r c.val * z c.val = r.s * colSum T.arg z + colSum T.kill z := by
      rw [sumFin_congr (d := dq) hexp]
      rw [show (∑ c : Fin dq, (r.s * (LinZ.coef T.arg c.val * z c.val) + LinZ.coef T.kill c.val * z c.val)) =
          ∑ c : Fin dq, (r.s * (LinZ.coef T.arg c.val * z c.val)) + ∑ c : Fin dq, LinZ.coef T.kill c.val * z c.val from
          Finset.sum_add_distrib]
      rw [← Finset.mul_sum]
      rfl
    rw [h2, hw]; ring

/-- **the up form of a unit of a table** at any codes: the selector -/
theorem uN_form {T : RampT} {wfc : ℕ} {eo : ℤ} {u : UnitP} {r : RampU} {dd : List ℤ}
    (h : unitOK T eo u r dd = true) (hT : skOK T wfc = true) (z : ℕ → ℤ) :
    uN u z = T.sc + colSum T.sel z := by
  obtain ⟨_, hcu, _, _, _, _, hwu, _, huanc, _⟩ := unitOK_parts h
  obtain ⟨_, _, _, _, _, _, hnds, hsel, _⟩ := skOK_parts hT
  obtain ⟨hwalk, _⟩ := walkE_spec 10 T.sel (nonAnc u.ul) hnds hwu
  have hpt : ∀ c : ℕ, c < dq → coefAt u.ul scU c * zz z c =
      (if anc c then (decodeInt (bitsAt u.ul c) (-4)).getD 0 else 0) + LinZ.coef T.sel c * z c := by
    intro c hc
    by_cases ha : anc c = true
    · have h1 : LinZ.coef T.sel c = 0 := by
        apply coef_not_mem
        intro hm
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
        rw [(hsel e he).2] at ha
        exact absurd ha (by decide)
      simp only [h1, zero_mul, add_zero, ha, if_true, zz, coefAt, scU, mul_one]
    · have ha' : anc c = false := by simpa using ha
      have hzz : zz z c = z c := by simp [zz, ha']
      have hsc : scU c = 10 := by simp [scU, ha']
      rw [hzz, if_neg ha, zero_add]
      congr 1
      unfold coefAt
      rw [hsc, ← bitsAt_nonAnc u.ul ha', hwalk c]
  have h1 : uN u z = ∑ c : Fin dq, (if anc c.val then (decodeInt (bitsAt u.ul c.val) (-4)).getD 0 else 0) +
      ∑ c : Fin dq, LinZ.coef T.sel c.val * z c.val :=
    sumFin_split (d := dq) (fun c => coefAt u.ul scU c * zz z c)
      (fun c => if anc c then (decodeInt (bitsAt u.ul c) (-4)).getD 0 else 0) (fun c => LinZ.coef T.sel c * z c) hpt
  rw [h1, sum_anchors' u.ul (-4) hcu, huanc]
  rfl

theorem zip_fst_sublist : ∀ (a : List ℕ) (b : List ℤ), ((List.zip a b).map (·.1)).Sublist a
  | [], _ => by simp
  | x :: a, [] => by simp
  | x :: a, y :: b => by
    simp only [List.zip_cons_cons, List.map_cons]
    exact (zip_fst_sublist a b).cons₂ x

/-- **the down coefficients of a unit of a table**: its certificate's -/
theorem dco_eq {T : RampT} {wfc : ℕ} {eo : ℤ} {u : UnitP} {r : RampU} {dd : List ℤ}
    (h : unitOK T eo u r dd = true) (hT : skOK T wfc = true) (o : ℕ) :
    coefAt u.dl (fun _ => eo - 7) o = LinZ.coef (dExp T dd) o := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hwd⟩ := unitOK_parts h
  obtain ⟨_, _, _, _, _, _, _, _, hndo, _⟩ := skOK_parts hT
  have hnd : ((dExp T dd).map (·.1)).Nodup := by
    unfold dExp
    exact hndo.sublist (zip_fst_sublist _ _)
  exact (walkE_spec (eo - 7) (dExp T dd) u.dl hnd hwd).1 o

end TM.Arith
