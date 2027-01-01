/-
TM.Parse.Sem.DM2: the data side of the data match, and the step lemma for the layers without heads (lemma P, part P5 (b)).
* `NF.canon`: linear forms sorted by role and merged, erasures with an empty gate made leaves, equal atoms merged, zero terms
  dropped; `permB`: equal as multisets; `NF.canon_eval`, `permB_eval`.
* `decodeCol L d c`: the normal form of column c after a layer without heads, read off its down row d and the gate and up rows
  of its units, with the roles of the layer before (the look-ups `L`): the carried value, each AND unit (up row 2^-11 at
  anchor 1) as andQ of its gate's linear form, each unit whose up row reads another column as cerA.
* `step_eval`: the integer model's step (TM.Parse.IntModel.stepI) at the model's row of the layer before is the value of the
  decoded normal form.
* `roleU`, `rsNF`: the model's own units (the payload DF, DB, DV in units of 2^-6) and the rescaling to the columns' units.
* `BT`, `mkT`, `get_mkT`: binary trees for the look-ups (rows by index, roles by column), equal to the lists' look-ups.
* `dataStep_of_tries`: the trees, the model's expression of each role after the layer (`mrole`, with its lemma `hmod`) and
  the check of the 2560 columns give DataStep.
-/
import TM.Parse.Sem.DM

open scoped BigOperators

namespace TM.Parse.Sem

open TM.Parse Cert

/-! ### Canonical forms -/

/-- a number for each role, to sort linear forms -/
def Role.key : Role → ℕ
  | .cls p i => p * 1000 + i
  | .br p => 1 * 10 ^ 8 + p
  | .op p => 2 * 10 ^ 8 + p
  | .sp p => 3 * 10 ^ 8 + p
  | .sg p => 4 * 10 ^ 8 + p
  | .bk k => 5 * 10 ^ 8 + k
  | .run r => 6 * 10 ^ 8 + r
  | .divr c => 7 * 10 ^ 8 + c
  | .opm q => 8 * 10 ^ 8 + q
  | .d0 => 9 * 10 ^ 8
  | .scr k => 10 * 10 ^ 8 + k
  | .vend e => 11 * 10 ^ 8 + e
  | .t p c => 12 * 10 ^ 8 + p * 1000 + c
  | .dist f p => 13 * 10 ^ 8 + f * 1000 + p
  | .form k => 14 * 10 ^ 8 + k
  | .wf => 15 * 10 ^ 8
  | .name s => 16 * 10 ^ 8 + s
  | .number s => 17 * 10 ^ 8 + s
  | .minus s => 18 * 10 ^ 8 + s
  | .value s i => 19 * 10 ^ 8 + s * 1000 + i
  | .v1 i => 20 * 10 ^ 8 + i
  | .v2 i => 21 * 10 ^ 8 + i
  | .sc s b => 22 * 10 ^ 8 + s * 1000 + b
  | .df => 23 * 10 ^ 8
  | .db b => 24 * 10 ^ 8 + b
  | .dv i => 25 * 10 ^ 8 + i
  | .has s => 26 * 10 ^ 8 + s

/-- insert a term into a linear form sorted by key, merging it with the term of the same role -/
def LF.ins (e : Role × ℚ) : LF → LF
  | [] => [e]
  | x :: xs => if x.1 = e.1 then (x.1, x.2 + e.2) :: xs
    else if e.1.key ≤ x.1.key then e :: x :: xs else x :: LF.ins e xs

theorem LF.ins_eval (v : Role → ℚ) (e : Role × ℚ) : ∀ s : LF, LF.eval v (LF.ins e s) = e.2 * v e.1 + LF.eval v s
  | [] => by simp [LF.ins, LF.eval]
  | x :: xs => by
    simp only [LF.ins]
    split_ifs with h1 h2
    · rw [LF.eval_cons, LF.eval_cons]; simp only; rw [h1]; ring
    · simp only [LF.eval_cons]
    · rw [LF.eval_cons, LF.ins_eval v e xs, LF.eval_cons]; ring

/-- the canonical linear form: sorted, merged, no zero term -/
def LF.canon (s : LF) : LF := (s.foldr LF.ins []).filter fun e => e.2 ≠ 0

theorem LF.filter_eval (v : Role → ℚ) : ∀ s : LF, LF.eval v (s.filter fun e => e.2 ≠ 0) = LF.eval v s
  | [] => rfl
  | x :: xs => by
    by_cases h : x.2 ≠ 0
    · rw [List.filter_cons_of_pos (by simpa using h), LF.eval_cons, LF.eval_cons, LF.filter_eval v xs]
    · rw [List.filter_cons_of_neg (by simpa using h), LF.eval_cons, LF.filter_eval v xs]
      push Not at h; rw [h]; ring

theorem LF.canon_eval (v : Role → ℚ) (s : LF) : LF.eval v (LF.canon s) = LF.eval v s := by
  unfold LF.canon
  rw [LF.filter_eval]
  induction s with
  | nil => rfl
  | cons e s ih => rw [List.foldr_cons, LF.ins_eval, ih, LF.eval_cons]

/-- an atom with its linear form canonical; an erasure with an empty gate as a scaled leaf -/
def At.canonT (e : ℚ × At) : ℚ × At :=
  match e.2 with
  | .leaf r => (e.1, .leaf r)
  | .andA S N => (e.1, .andA (LF.canon S) N)
  | .cerA S N r => if LF.canon S = [] then (e.1 * andQ 0 N, .leaf r) else (e.1, .cerA (LF.canon S) N r)

theorem At.canonT_eval (v : Role → ℚ) (e : ℚ × At) :
    (At.canonT e).1 * At.eval v (At.canonT e).2 = e.1 * At.eval v e.2 := by
  obtain ⟨k, a⟩ := e
  cases a with
  | leaf r => rfl
  | andA S N => simp only [At.canonT, At.eval, LF.canon_eval]
  | cerA S N r =>
    simp only [At.canonT]
    split_ifs with h
    · simp only [At.eval]
      rw [← LF.canon_eval v S, h]
      simp [LF.eval]; ring
    · simp only [At.eval, LF.canon_eval]

/-- insert a term into a normal form, merging it with the term of the same atom -/
def NF.ins (e : ℚ × At) : NF → NF
  | [] => [e]
  | x :: xs => if x.2 = e.2 then (x.1 + e.1, x.2) :: xs else x :: NF.ins e xs

theorem NF.ins_eval (v : Role → ℚ) (e : ℚ × At) : ∀ n : NF, NF.eval v (NF.ins e n) = e.1 * At.eval v e.2 + NF.eval v n
  | [] => by simp [NF.ins, NF.eval]
  | x :: xs => by
    simp only [NF.ins]
    split_ifs with h
    · rw [NF.eval_cons, NF.eval_cons]; simp only; rw [h]; ring
    · rw [NF.eval_cons, NF.ins_eval v e xs, NF.eval_cons]; ring

/-- the canonical normal form -/
def NF.canon (n : NF) : NF := ((n.map At.canonT).foldr NF.ins []).filter fun e => e.1 ≠ 0

theorem NF.canon_eval (v : Role → ℚ) (n : NF) : NF.eval v (NF.canon n) = NF.eval v n := by
  unfold NF.canon
  have hf : ∀ m : NF, NF.eval v (m.filter fun e => e.1 ≠ 0) = NF.eval v m := by
    intro m
    induction m with
    | nil => rfl
    | cons x xs ih =>
      by_cases h : x.1 ≠ 0
      · rw [List.filter_cons_of_pos (by simpa using h), NF.eval_cons, NF.eval_cons, ih]
      · rw [List.filter_cons_of_neg (by simpa using h), NF.eval_cons, ih]
        push Not at h; rw [h]; ring
  rw [hf]
  induction n with
  | nil => rfl
  | cons e n ih => rw [List.map_cons, List.foldr_cons, NF.ins_eval, ih, NF.eval_cons, At.canonT_eval]

/-- equal as multisets -/
def permB (a b : NF) : Bool := (a ++ b).all fun x => a.count x == b.count x

theorem permB_eval (v : Role → ℚ) {a b : NF} (h : permB a b = true) : NF.eval v a = NF.eval v b := by
  have hp : a.Perm b := by
    rw [List.perm_iff_count]
    intro x
    by_cases hx : x ∈ a ++ b
    · unfold permB at h
      rw [List.all_eq_true] at h
      exact beq_iff_eq.mp (h x hx)
    · rw [List.mem_append, not_or] at hx
      rw [List.count_eq_zero_of_not_mem hx.1, List.count_eq_zero_of_not_mem hx.2]
  unfold NF.eval
  exact (hp.map _).sum_eq

/-! ### The data side -/

theorem valQ_upAnc : valQ 14848 = 1 / 2048 := by unfold valQ; rw [show ivb 14848 = 2 ^ 122 by decide]; norm_num

/-- the look-ups of the decoder: the up and the gate row of a unit, the role of a column -/
structure Look where
  u : ℕ → Option (List (ℕ × ℕ))
  g : ℕ → Option (List (ℕ × ℕ))
  ro : ℕ → Option Role

/-- the constant of a gate row: the anchors' coefficients -/
def gK (rest : List (ℕ × ℕ)) : ℚ := ((rest.filter fun x => decide (x.1 ∈ anc)).map fun x => ((coefAt x.1 x.2 : ℤ) : ℚ)).sum

/-- the linear form of a gate row over the roles (columns without a role hold 0) -/
def gS (L : Look) (rest : List (ℕ × ℕ)) : LF :=
  (rest.filter fun x => !decide (x.1 ∈ anc)).filterMap fun x => (L.ro x.1).map fun r => (r, ((coefAt x.1 x.2 : ℤ) : ℚ) / 256)

/-- one unit of a down entry (unit, bits), in normal form -/
def decodeUnit (L : Look) (e : ℕ × ℕ) : Option NF :=
  match L.u e.1, L.g e.1 with
  | some [(c0, 14848)], some rest =>
    if c0 = 1 then some [(2 ^ 14 * valQ e.2, .andA (gS L rest) ((128 - gK rest) / 256))]
    else if c0 ∈ anc then none
    else match L.ro c0 with
      | some r0 => some [(valQ e.2, .cerA (gS L rest) ((128 - gK rest) / 256) r0)]
      | none => some []
  | _, _ => none

def decodeList (L : Look) : List (ℕ × ℕ) → Option NF
  | [] => some []
  | e :: es => match decodeUnit L e, decodeList L es with
    | some a, some b => some (a ++ b)
    | _, _ => none

/-- the carried value of column c: the leaf of its role, or nothing -/
def carry (L : Look) (c : ℕ) : NF := match L.ro c with | some r => [(1, .leaf r)] | none => []

/-- column c after the layer, in normal form, from its down row d -/
def decodeCol (L : Look) (d : Option (List (ℕ × ℕ))) (c : ℕ) : Option NF :=
  match d with
  | none => some (carry L c)
  | some rest => (decodeList L rest).map fun n => carry L c ++ n

/-- the look-ups are those of the block B, and the roles those of the model's row after layer l -/
structure LookOK (B : BlockData) (w : ℕ → Sym) (l : ℕ) (L : Look) : Prop where
  ro : ∀ c, Mrow w l c = match L.ro c with | some r => roleVal w l r | none => 0
  u : ∀ j x, L.u j = some x → restOf B.u j = some x
  g : ∀ j x, L.g j = some x → restOf B.g j = some x

/-- the model's row after layer l at column c is the value of c's role, or 0 -/
theorem mrow_role (w : ℕ → Sym) (l c : ℕ) : Mrow w l c = match role l c with | some r => roleVal w l r | none => 0 := rfl

theorem gateZ_eval {B : BlockData} {w : ℕ → Sym} {l : ℕ} {L : Look} (hL : LookOK B w l L) (rest : List (ℕ × ℕ)) :
    ((gateZ rest (Mrow w l) : ℤ) : ℚ) = gK rest + 256 * LF.eval (vQ (roleVal w l)) (gS L rest) := by
  induction rest with
  | nil => simp [gateZ, gK, gS, LF.eval]
  | cons x xs ih =>
    have hg : gateZ (x :: xs) (Mrow w l) = coefAt x.1 x.2 * (if x.1 ∈ anc then 1 else Mrow w l x.1) + gateZ xs (Mrow w l) := by
      simp [gateZ]
    rw [hg]; push_cast; rw [ih]
    by_cases ha : x.1 ∈ anc
    · have h1 : gK (x :: xs) = ((coefAt x.1 x.2 : ℤ) : ℚ) + gK xs := by
        simp [gK, List.filter_cons, ha]
      have h2 : gS L (x :: xs) = gS L xs := by simp [gS, List.filter_cons, ha]
      rw [if_pos ha, h1, h2]; push_cast; ring
    · have h1 : gK (x :: xs) = gK xs := by simp [gK, List.filter_cons, ha]
      rw [if_neg ha, h1, hL.ro x.1]
      cases hr : L.ro x.1 with
      | none =>
        have h2 : gS L (x :: xs) = gS L xs := by simp [gS, List.filter_cons, ha, hr]
        rw [h2]; push_cast; ring
      | some r =>
        have h2 : gS L (x :: xs) = (r, ((coefAt x.1 x.2 : ℤ) : ℚ) / 256) :: gS L xs := by
          simp [gS, List.filter_cons, ha, hr]
        rw [h2, LF.eval_cons]; simp only [vQ]; push_cast; ring

theorem hcols_nil {B : BlockData} (hB : B.o = []) : hcols B = [] := by simp [hcols, hB]

theorem readsHead_nil {B : BlockData} (hB : B.o = []) (j : ℕ) : readsHead B j = false := by
  unfold readsHead
  rw [hcols_nil hB]
  cases restOf B.g j with
  | none => rfl
  | some rest => simp

theorem gate_andQ (G : ℤ) (K S : ℚ) (hG : (G : ℚ) = K + 256 * S) :
    (if 128 ≤ G then (G : ℚ) / 128 else 0) = andQ S ((128 - K) / 256) := by
  unfold andQ
  by_cases h : 128 ≤ G
  · have h' : (128 : ℚ) ≤ G := by exact_mod_cast h
    rw [if_pos h, if_pos (by rw [hG] at h'; linarith), hG]; ring
  · have h' : (G : ℚ) < 128 := by exact_mod_cast (not_le.mp h)
    rw [if_neg h, if_neg (by rw [hG] at h'; intro h2; linarith)]

theorem decodeUnit_eval {B : BlockData} {w : ℕ → Sym} {l : ℕ} {L : Look} (hL : LookOK B w l L) (hB : B.o = [])
    (fired : ℕ → Bool) (e : ℕ × ℕ) (n : NF) (h : decodeUnit L e = some n) :
    2 ^ 14 * (valQ e.2 * hidI B (Mrow w l) fired e.1) = NF.eval (vQ (roleVal w l)) n := by
  unfold decodeUnit at h
  split at h
  · rename_i c0 rest hu hg
    have hu' := hL.u _ _ hu
    have hg' := hL.g _ _ hg
    have hgate : gateI B (Mrow w l) e.1 = gateZ rest (Mrow w l) := by unfold gateI; rw [hg']
    have hG := gateZ_eval hL rest
    have hhid : hidI B (Mrow w l) fired e.1 =
        if 128 ≤ gateZ rest (Mrow w l) then (gateZ rest (Mrow w l) : ℚ) * (valQ 14848 * xhatQ (Mrow w l) c0) else 0 := by
      unfold hidI
      rw [hu']
      simp only [readsHead_nil hB, hcols_nil hB, Bool.false_eq_true, if_false, List.contains_nil, hgate]
    rw [hhid, valQ_upAnc]
    split_ifs at h with h1 h2
    · simp only [Option.some.injEq] at h; subst h; subst h1
      rw [NF.eval_cons, NF.eval_nil, add_zero]
      simp only [At.eval]
      rw [← gate_andQ _ _ _ hG]
      have hx : xhatQ (Mrow w l) 1 = 16 := by simp [xhatQ, anc]
      rw [hx]
      split_ifs <;> ring
    · cases hr : L.ro c0 with
      | none =>
        rw [hr] at h; simp only [Option.some.injEq] at h; subst h
        have hx : xhatQ (Mrow w l) c0 = 0 := by simp [xhatQ, h2, hL.ro c0, hr]
        rw [hx]; simp [NF.eval]
      | some r0 =>
        rw [hr] at h; simp only [Option.some.injEq] at h; subst h
        rw [NF.eval_cons, NF.eval_nil, add_zero]
        simp only [At.eval]
        rw [← gate_andQ _ _ _ hG]
        have hx : xhatQ (Mrow w l) c0 = (roleVal w l r0 : ℚ) / 1024 := by simp [xhatQ, h2, hL.ro c0, hr]
        rw [hx]
        simp only [vQ]
        split_ifs <;> ring
  · simp at h

theorem decodeList_eval {B : BlockData} {w : ℕ → Sym} {l : ℕ} {L : Look} (hL : LookOK B w l L) (hB : B.o = [])
    (fired : ℕ → Bool) : ∀ (rest : List (ℕ × ℕ)) (n : NF), decodeList L rest = some n →
      2 ^ 14 * (rest.map fun e => valQ e.2 * hidI B (Mrow w l) fired e.1).sum = NF.eval (vQ (roleVal w l)) n
  | [], n, h => by simp [decodeList] at h; subst h; simp [NF.eval]
  | e :: es, n, h => by
    simp only [decodeList] at h
    cases ha : decodeUnit L e with
    | none => rw [ha] at h; simp at h
    | some a =>
      cases hb : decodeList L es with
      | none => rw [ha, hb] at h; simp at h
      | some b =>
        rw [ha, hb] at h; simp only [Option.some.injEq] at h; subst h
        rw [List.map_cons, List.sum_cons, mul_add, decodeUnit_eval hL hB fired e a ha,
          decodeList_eval hL hB fired es b hb, NF.eval_append]

theorem carried_eval {B : BlockData} {w : ℕ → Sym} {l : ℕ} {L : Look} (hL : LookOK B w l L) (c : ℕ) :
    ((Mrow w l c : ℤ) : ℚ) = NF.eval (vQ (roleVal w l)) (carry L c) := by
  rw [hL.ro c]; unfold carry
  cases L.ro c with
  | none => simp [NF.eval]
  | some r => simp [NF.eval, At.eval, vQ]

/-- **the integer model's step at a column of a layer without heads is the value of its decoded normal form** -/
theorem step_eval {B : BlockData} {w : ℕ → Sym} {l : ℕ} {L : Look} (hL : LookOK B w l L) (hB : B.o = [])
    (fired : ℕ → Bool) (c : ℕ) (n : NF) (h : decodeCol L (restOf B.dn c) c = some n) :
    stepI B (Mrow w l) fired c = NF.eval (vQ (roleVal w l)) n := by
  unfold decodeCol at h
  cases hd : restOf B.dn c with
  | none =>
    simp only [hd, Option.some.injEq] at h
    subst h
    simp only [stepI, outI, hd, mul_zero, add_zero]
    exact carried_eval hL c
  | some rest =>
    cases hl : decodeList L rest with
    | none => simp [hd, hl] at h
    | some m =>
      simp only [hd, hl, Option.map_some, Option.some.injEq] at h
      subst h
      simp only [stepI, outI, hd]
      rw [NF.eval_append, ← carried_eval hL c, ← decodeList_eval hL hB fired rest m hl]

/-! ### The payload's scale -/

/-- the scale of a role's column: 256 for the payload DF, DB, DV (held in units of 2^-14 of their values in units of 2^-6) -/
def scaleZ : Role → ℤ
  | .df => 256
  | .db _ => 256
  | .dv _ => 256
  | _ => 1

/-- the value of a role in the model's own units (the payload in units of 2^-6) -/
def roleU (w : ℕ → Sym) (l : ℕ) : Role → ℤ
  | .df => df w
  | .db b => dbM w b
  | .dv i => dvL4 w (i / 4) (i % 4)
  | r => roleVal w l r

theorem roleVal_scale (w : ℕ → Sym) (l : ℕ) (r : Role) : roleVal w l r = scaleZ r * roleU w l r := by
  cases r <;> simp [roleVal, roleU, scaleZ]

theorem scaleZ_ne (r : Role) : (scaleZ r : ℚ) ≠ 0 := by cases r <;> simp [scaleZ]

def rsLF (s : LF) : LF := s.map fun e => (e.1, e.2 / (scaleZ e.1 : ℚ))

def rsAt : ℚ × At → ℚ × At
  | (k, .leaf r) => (k / (scaleZ r : ℚ), .leaf r)
  | (k, .andA S N) => (k, .andA (rsLF S) N)
  | (k, .cerA S N r) => (k / (scaleZ r : ℚ), .cerA (rsLF S) N r)

/-- a normal form over the model's units, rescaled to the columns' units -/
def rsNF (n : NF) : NF := n.map rsAt

theorem rs_mul (k s u : ℚ) (hs : s ≠ 0) : k / s * (s * u) = k * u := by field_simp

theorem rsLF_eval (w : ℕ → Sym) (l : ℕ) : ∀ s : LF, LF.eval (vQ (roleVal w l)) (rsLF s) = LF.eval (vQ (roleU w l)) s
  | [] => rfl
  | e :: s => by
    have h1 : rsLF (e :: s) = (e.1, e.2 / (scaleZ e.1 : ℚ)) :: rsLF s := rfl
    rw [h1, LF.eval_cons, LF.eval_cons, rsLF_eval w l s]
    simp only [vQ, roleVal_scale]
    push_cast
    rw [rs_mul _ _ _ (scaleZ_ne e.1)]

theorem rsAt_eval (w : ℕ → Sym) (l : ℕ) (e : ℚ × At) :
    (rsAt e).1 * At.eval (vQ (roleVal w l)) (rsAt e).2 = e.1 * At.eval (vQ (roleU w l)) e.2 := by
  obtain ⟨k, a⟩ := e
  cases a with
  | leaf r =>
    simp only [rsAt, At.eval, vQ, roleVal_scale]; push_cast
    rw [rs_mul _ _ _ (scaleZ_ne r)]
  | andA S N => simp only [rsAt, At.eval, rsLF_eval]
  | cerA S N r =>
    simp only [rsAt, At.eval, rsLF_eval, vQ, roleVal_scale]; push_cast
    rw [mul_left_comm (andQ _ _), rs_mul _ _ _ (scaleZ_ne r), mul_left_comm]

theorem rsNF_eval (w : ℕ → Sym) (l : ℕ) (n : NF) : NF.eval (vQ (roleVal w l)) (rsNF n) = NF.eval (vQ (roleU w l)) n := by
  induction n with
  | nil => rfl
  | cons e n ih =>
    rw [show rsNF (e :: n) = rsAt e :: rsNF n from rfl, NF.eval_cons, NF.eval_cons, ih, rsAt_eval]

/-! ### The data step of a layer without heads -/

/-- the check of one column: the decoded data and the model's expression have the same canonical normal form -/
def colOK (L : Look) (d : Option (List (ℕ × ℕ))) (mc : CE) (c : ℕ) : Bool :=
  match decodeCol L d c, CE.norm mc with
  | some a, some b => permB (NF.canon a) (NF.canon (rsNF b))
  | _, _ => false

theorem roleTable_lt : ∀ e ∈ roleTable, e.1 < 2560 := by decide +kernel

theorem role_none_of_ge {l c : ℕ} (hc : 2560 ≤ c) : role l c = none := by
  unfold role
  rw [Option.map_eq_none_iff, List.find?_eq_none]
  intro e he
  have := roleTable_lt e he
  simp only [Bool.and_eq_true, beq_iff_eq, not_and]
  intro h; omega

theorem mrow_ge (w : ℕ → Sym) (l : ℕ) {c : ℕ} (hc : 2560 ≤ c) : Mrow w l c = 0 := by
  rw [mrow_role, role_none_of_ge hc]

theorem zAt_ge (win : ℕ → ℕ) : ∀ l, ∀ {c : ℕ}, 2560 ≤ c → zAt BsQ win l c = 0
  | 0, _, _ => rfl
  | l + 1, c, hc => by simp only [zAt]; rw [if_neg (by omega)]

/-- **the data step of a layer without heads**, from the check of its columns and the model lemma of the layer -/
theorem dataStep_of_check (l : ℕ) (hB : (BsQ l).o = []) (L : Look) (hL : ∀ w, LookOK (BsQ l) w l L)
    (Dn : ℕ → Option (List (ℕ × ℕ))) (hDn : ∀ c, c < 2560 → Dn c = restOf (BsQ l).dn c)
    (m : ℕ → CE) (hchk : ∀ c, c < 2560 → colOK L (Dn c) (m c) c = true)
    (hmod : ∀ w c, c < 2560 → CE.eval (roleU w l) (m c) = Mrow w (l + 1) c) : DataStep l := by
  intro win hz c hc
  have hrow : zAt BsQ win l = Mrow (symWin win) l := by
    funext c'
    by_cases h : c' < 2560
    · exact hz c' h
    · rw [zAt_ge win l (by omega), mrow_ge _ _ (by omega)]
  have hc' := hchk c hc
  rw [hDn c hc] at hc'
  unfold colOK at hc'
  cases hd : decodeCol L (restOf (BsQ l).dn c) c with
  | none => rw [hd] at hc'; simp at hc'
  | some a =>
    cases hn : CE.norm (m c) with
    | none => rw [hd, hn] at hc'; simp at hc'
    | some b =>
      rw [hd, hn] at hc'
      simp only [zAt]
      rw [if_pos hc, hrow]
      have h1 := step_eval (hL (symWin win)) hB (firedAt win l (Mrow (symWin win) l)) c a hd
      rw [h1, ← NF.canon_eval _ a, permB_eval _ hc', NF.canon_eval, rsNF_eval, CE.norm_eval _ (m c) b hn,
        hmod (symWin win) c hc, Int.floor_intCast]

/-! ### Fast look-ups: binary trees -/

/-- a binary tree for look-ups by a natural number (its bits, lowest first) -/
inductive BT (α : Type) where
  | nil
  | leaf (x : α)
  | node (a b : BT α)
  deriving DecidableEq

def BT.get {α : Type} : BT α → ℕ → Option α
  | .nil, _ => none
  | .leaf x, j => if j = 0 then some x else none
  | .node a b, j => if j % 2 = 0 then a.get (j / 2) else b.get (j / 2)

/-- the tree of depth d of a list of (key, value) -/
def mkT {α : Type} : ℕ → List (ℕ × α) → BT α
  | _, [] => .nil
  | 0, e :: L => match (e :: L).find? (fun x => x.1 == 0) with
    | some x => .leaf x.2
    | none => .nil
  | d + 1, e :: L => .node (mkT d (((e :: L).filter fun x => x.1 % 2 == 0).map fun x => (x.1 / 2, x.2)))
      (mkT d (((e :: L).filter fun x => x.1 % 2 == 1).map fun x => (x.1 / 2, x.2)))

theorem find?_cons_t {α : Type} (p : α → Bool) (a : α) (l : List α) (h : p a = true) : (a :: l).find? p = some a := by
  simp [List.find?, h]

theorem find?_cons_f {α : Type} (p : α → Bool) (a : α) (l : List α) (h : p a = false) : (a :: l).find? p = l.find? p := by
  simp [List.find?, h]

theorem find_half {α : Type} (j b : ℕ) (hb : j % 2 = b) : ∀ L : List (ℕ × α),
    (((L.filter fun x => x.1 % 2 == b).map fun x => (x.1 / 2, x.2)).find? fun x => x.1 == j / 2).map (·.2) =
    (L.find? fun x => x.1 == j).map (·.2)
  | [] => rfl
  | x :: L => by
    have ih := find_half j b hb L
    by_cases h1 : x.1 % 2 = b
    · rw [List.filter_cons_of_pos (by simpa using h1), List.map_cons]
      by_cases h2 : x.1 = j
      · rw [find?_cons_t _ _ _ (by simp [h2]), find?_cons_t _ _ _ (by simp [h2])]
        rfl
      · have h3 : ¬ x.1 / 2 = j / 2 := by omega
        rw [find?_cons_f _ _ _ (by simp [h3]), find?_cons_f _ _ _ (by simp [h2])]
        exact ih
    · have h2 : ¬ x.1 = j := by omega
      rw [List.filter_cons_of_neg (by simpa using h1), find?_cons_f _ _ _ (by simp [h2])]
      exact ih

theorem get_mkT {α : Type} : ∀ (d : ℕ) (L : List (ℕ × α)) (j : ℕ), j < 2 ^ d →
    (mkT d L).get j = (L.find? fun x => x.1 == j).map (·.2)
  | 0, [], _, _ => rfl
  | _ + 1, [], _, _ => rfl
  | 0, e :: L, j, hj => by
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp only [mkT]
    cases List.find? (fun x => x.1 == 0) (e :: L) with
    | none => rfl
    | some x => simp [BT.get]
  | d + 1, e :: L, j, hj => by
    have hj2 : j / 2 < 2 ^ d := by rw [pow_succ] at hj; omega
    simp only [mkT, BT.get]
    split_ifs with h
    · rw [get_mkT d _ (j / 2) hj2]; exact find_half j 0 h (e :: L)
    · rw [get_mkT d _ (j / 2) hj2]; exact find_half j 1 (by omega) (e :: L)

theorem find?_filter_and {α : Type} (p q : α → Bool) : ∀ L : List α, (L.filter p).find? q = L.find? (fun x => p x && q x)
  | [] => rfl
  | x :: L => by
    have ih := find?_filter_and p q L
    cases hp : p x <;> cases hq : q x <;> simp [List.filter_cons, List.find?_cons, hp, hq, ih]

/-- the rows of a matrix as (index, entries) -/
def rowsKV (rows : List RowSpec) : List (ℕ × List (ℕ × ℕ)) := rows.map fun r => (r.i, r.rest)

/-- the columns with a role alive after layer l -/
def roleL (l : ℕ) : List (ℕ × Role) := roleTable.filter fun e => e.2.alive l

theorem restOf_kv (rows : List RowSpec) (j : ℕ) : restOf rows j = ((rowsKV rows).find? fun x => x.1 == j).map (·.2) := by
  simp only [restOf, rowsKV, List.find?_map, Option.map_map]
  rfl

theorem role_kv (l c : ℕ) : role l c = ((roleL l).find? fun x => x.1 == c).map (·.2) := by
  unfold role roleL
  rw [find?_filter_and]
  congr 2
  funext e
  rw [Bool.and_comm]

theorem role_alive {l c : ℕ} {r : Role} (h : role l c = some r) : r.alive l = true := by
  rw [role_kv, Option.map_eq_some_iff] at h
  obtain ⟨a, ha, rfl⟩ := h
  have := List.mem_of_find?_eq_some ha
  unfold roleL at this
  exact (List.mem_filter.mp this).2

/-- the look-ups by trees -/
def lookT (R : BT Role) (U G : BT (List (ℕ × ℕ))) : Look :=
  ⟨fun j => if j < 2 ^ 14 then U.get j else none, fun j => if j < 2 ^ 14 then G.get j else none,
   fun c => if c < 2 ^ 12 then R.get c else none⟩

theorem lookT_ok {B : BlockData} {l : ℕ} {R : BT Role} {U G : BT (List (ℕ × ℕ))}
    (hR : mkT 12 (roleL l) = R) (hU : mkT 14 (rowsKV B.u) = U) (hG : mkT 14 (rowsKV B.g) = G) (w : ℕ → Sym) :
    LookOK B w l (lookT R U G) where
  ro c := by
    show Mrow w l c = match (if c < 2 ^ 12 then R.get c else none) with | some r => roleVal w l r | none => 0
    by_cases hc : c < 2 ^ 12
    · rw [if_pos hc, ← hR, get_mkT 12 _ c hc, ← role_kv]; rfl
    · rw [if_neg hc, mrow_ge w l (by omega)]
  u j x h := by
    simp only [lookT] at h
    split_ifs at h with hj
    rw [← hU, get_mkT 14 _ j hj] at h
    rw [restOf_kv]; exact h
  g j x h := by
    simp only [lookT] at h
    split_ifs at h with hj
    rw [← hG, get_mkT 14 _ j hj] at h
    rw [restOf_kv]; exact h

/-- the model's expression of column c after the layer, by the tree of the roles after it -/
def mcolT (R' : BT Role) (mrole : Role → CE) (c : ℕ) : CE :=
  match R'.get c with
  | some r => .mulc (scaleZ r) (mrole r)
  | none => .zero

/-- **the data step of a layer without heads**, from trees of its rows and roles, the model's expressions of the roles
after the layer, and the check of the 2560 columns -/
theorem dataStep_of_tries (l : ℕ) (hB : (BsQ l).o = []) {R R' : BT Role} {U G DN : BT (List (ℕ × ℕ))}
    (hR : mkT 12 (roleL l) = R) (hR' : mkT 12 (roleL (l + 1)) = R')
    (hU : mkT 14 (rowsKV (BsQ l).u) = U) (hG : mkT 14 (rowsKV (BsQ l).g) = G) (hDN : mkT 12 (rowsKV (BsQ l).dn) = DN)
    (mrole : Role → CE) (hmod : ∀ w r, r.alive (l + 1) = true → CE.eval (roleU w l) (mrole r) = roleU w (l + 1) r)
    (hchk : ∀ c, c < 2560 → colOK (lookT R U G) (DN.get c) (mcolT R' mrole c) c = true) : DataStep l := by
  apply dataStep_of_check l hB (lookT R U G) (lookT_ok hR hU hG) (fun c => DN.get c)
  · intro c hc; rw [← hDN, get_mkT 12 _ c (lt_of_lt_of_le hc (by norm_num)), restOf_kv]
  · exact hchk
  · intro w c hc
    unfold mcolT
    rw [← hR', get_mkT 12 _ c (lt_of_lt_of_le hc (by norm_num)), ← role_kv, mrow_role]
    cases h : role (l + 1) c with
    | none => rfl
    | some r => simp only [CE.eval]; rw [hmod w r (role_alive h), roleVal_scale]

theorem all_range' (f : ℕ → Bool) (a n : ℕ) (h : (List.range' a n).all f = true) :
    ∀ c, a ≤ c → c < a + n → f c = true := by
  intro c h1 h2
  exact List.all_eq_true.mp h c (List.mem_range'_1.mpr ⟨h1, h2⟩)

end TM.Parse.Sem
