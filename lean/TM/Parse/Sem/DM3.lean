/-
TM.Parse.Sem.DM3: the data match of the layers with heads (layers 1, 8, 9; lemma P, part P5 (b)).
A feature unit (its gate row reads a head output column) has the hidden value 1 when it fires, else 0 (TM.Parse.IntModel.hidI);
its down entries are kept as (coefficient, unit) (`FL`) and, through the tree of the feature table, as token terms
(coefficient, place or slot, token) (`TF`): the unit fires when `F a t` holds (F a t = the token at place a is t in layer 1;
slot a selects a place holding t in layers 8, 9).  A unit whose up row reads a head output column has the hidden value 0.
Every other unit is decoded as in TM.Parse.Sem.DM2.  `dataStepH_of_tries`: DataStep from the check of the 2560 columns.
-/
import TM.Parse.Sem.DM2

open scoped BigOperators

namespace TM.Parse.Sem

open TM.Parse Cert

/-! ### Token forms -/

/-- a token form: the sum of k [F a t] over its terms (k, a, t) -/
abbrev TF := List (ℚ × ℕ × ℕ)

def TF.eval (F : ℕ → ℕ → Bool) (s : TF) : ℚ := (s.map fun e => e.1 * (if F e.2.1 e.2.2 then 1 else 0)).sum

theorem TF.eval_cons (F : ℕ → ℕ → Bool) (e : ℚ × ℕ × ℕ) (s : TF) :
    TF.eval F (e :: s) = e.1 * (if F e.2.1 e.2.2 then 1 else 0) + TF.eval F s := by
  simp [TF.eval]

/-- the feature entries of a down row: (coefficient, unit) -/
abbrev FL := List (ℚ × ℕ)

def FL.eval (fired : ℕ → Bool) (s : FL) : ℚ := (s.map fun e => e.1 * (if fired e.2 then 1 else 0)).sum

theorem FL.eval_append (fired : ℕ → Bool) (s t : FL) : FL.eval fired (s ++ t) = FL.eval fired s + FL.eval fired t := by
  simp [FL.eval]

/-- the units of a feature table fire as `F` says -/
def firedOf (tbl : List (ℕ × ℕ × ℕ)) (F : ℕ → ℕ → Bool) (j : ℕ) : Bool :=
  match tbl.find? (fun e => e.1 == j) with
  | some (_, a, t) => F a t
  | none => false

/-- the features as token terms, through the tree of the feature table -/
def mapF (FT : BT (ℕ × ℕ)) : FL → Option TF
  | [] => some []
  | e :: es => match (if e.2 < 2 ^ 14 then FT.get e.2 else none), mapF FT es with
    | some x, some r => some ((e.1, x.1, x.2) :: r)
    | _, _ => none

theorem mapF_eval (tbl : List (ℕ × ℕ × ℕ)) (F : ℕ → ℕ → Bool) {FT : BT (ℕ × ℕ)}
    (hFT : mkT 14 (tbl.map fun e => (e.1, e.2)) = FT) :
    ∀ (f : FL) (tf : TF), mapF FT f = some tf → FL.eval (firedOf tbl F) f = TF.eval F tf
  | [], tf, h => by simp [mapF] at h; subst h; rfl
  | e :: es, tf, h => by
    simp only [mapF] at h
    split at h
    · rename_i x r hx hr
      simp only [Option.some.injEq] at h
      subst h
      split_ifs at hx with hj
      rw [← hFT, get_mkT 14 _ _ hj] at hx
      have ih := mapF_eval tbl F hFT es r hr
      have hf : firedOf tbl F e.2 = F x.1 x.2 := by
        unfold firedOf
        rw [List.find?_map] at hx
        cases hfd : tbl.find? (fun e' => e'.1 == e.2) with
        | none =>
          rw [show (fun x : ℕ × ℕ × ℕ => (x.1, x.2)) = id from rfl] at hx
          simp [Function.comp_def, hfd] at hx
        | some y =>
          obtain ⟨y1, y2, y3⟩ := y
          simp [Function.comp_def, hfd] at hx
          subst hx
          rfl
      simp only [FL.eval, List.map_cons, List.sum_cons] at ih ⊢
      rw [TF.eval_cons, hf, ← ih]
    · simp at h

/-- the check of two token forms: equal, or equal as multisets, after dropping the zero terms -/
def tfOK (x y : TF) : Bool :=
  (x.filter fun e => e.1 ≠ 0) == (y.filter fun e => e.1 ≠ 0) ||
    ((x.filter fun e => e.1 ≠ 0) ++ (y.filter fun e => e.1 ≠ 0)).all fun e =>
      (x.filter fun e => e.1 ≠ 0).count e == (y.filter fun e => e.1 ≠ 0).count e

theorem TF.filter_eval (F : ℕ → ℕ → Bool) : ∀ s : TF, TF.eval F (s.filter fun e => e.1 ≠ 0) = TF.eval F s
  | [] => rfl
  | x :: xs => by
    by_cases h : x.1 ≠ 0
    · rw [List.filter_cons_of_pos (by simpa using h), TF.eval_cons, TF.eval_cons, TF.filter_eval F xs]
    · rw [List.filter_cons_of_neg (by simpa using h), TF.eval_cons, TF.filter_eval F xs]
      push Not at h; rw [h]; ring

theorem tfOK_eval (F : ℕ → ℕ → Bool) {x y : TF} (h : tfOK x y = true) : TF.eval F x = TF.eval F y := by
  rw [← TF.filter_eval F x, ← TF.filter_eval F y]
  unfold tfOK at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · rw [beq_iff_eq.mp h]
  · have hp : (x.filter fun e => e.1 ≠ 0).Perm (y.filter fun e => e.1 ≠ 0) := by
      rw [List.perm_iff_count]
      intro a
      by_cases ha : a ∈ (x.filter fun e => e.1 ≠ 0) ++ (y.filter fun e => e.1 ≠ 0)
      · rw [List.all_eq_true] at h
        exact beq_iff_eq.mp (h a ha)
      · rw [List.mem_append, not_or] at ha
        rw [List.count_eq_zero_of_not_mem ha.1, List.count_eq_zero_of_not_mem ha.2]
    unfold TF.eval
    exact (hp.map _).sum_eq

/-! ### The decoder of a layer with heads -/

/-- one unit of a down entry in a layer with heads: a feature unit as (coefficient, unit), a unit whose up row reads a head
output column as nothing, any other unit as in DM2 -/
def decodeUnitH (L : Look) (hm : ℕ → Bool) (e : ℕ × ℕ) : Option (NF × FL) :=
  match L.u e.1, L.g e.1 with
  | some [(c0, bu)], some rest =>
    if rest.any (fun x => hm x.1) then some ([], [(2 ^ 14 * valQ e.2, e.1)])
    else if hm c0 then some ([], [])
    else if bu = 14848 then (decodeUnit L e).map fun n => (n, [])
    else none
  | _, _ => none

def decodeListH (L : Look) (hm : ℕ → Bool) : List (ℕ × ℕ) → Option (NF × FL)
  | [] => some ([], [])
  | e :: es => match decodeUnitH L hm e, decodeListH L hm es with
    | some (a, f), some (b, g) => some (a ++ b, f ++ g)
    | _, _ => none

def decodeColH (L : Look) (hm : ℕ → Bool) (d : Option (List (ℕ × ℕ))) (c : ℕ) : Option (NF × FL) :=
  match d with
  | none => some (carry L c, [])
  | some rest => (decodeListH L hm rest).map fun x => (carry L c ++ x.1, x.2)

theorem readsHead_eq {B : BlockData} {j : ℕ} {rest : List (ℕ × ℕ)} (hg : restOf B.g j = some rest) (hm : ℕ → Bool)
    (hhm : ∀ c, hm c = (hcols B).contains c) : readsHead B j = rest.any (fun x => hm x.1) := by
  unfold readsHead
  rw [hg]
  simp only [hhm]

/-- DM2's unit lemma in a layer with heads: the unit reads no head output column -/
theorem decodeUnit_eval' {B : BlockData} {w : ℕ → Sym} {l : ℕ} {L : Look} (hL : LookOK B w l L)
    (fired : ℕ → Bool) (e : ℕ × ℕ) (hrh : readsHead B e.1 = false)
    (hc0 : ∀ c0 bu, restOf B.u e.1 = some [(c0, bu)] → (hcols B).contains c0 = false) (n : NF)
    (h : decodeUnit L e = some n) :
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
      simp only [hrh, hc0 c0 14848 hu', Bool.false_eq_true, if_false, hgate]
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

theorem decodeUnitH_eval {B : BlockData} {w : ℕ → Sym} {l : ℕ} {L : Look} (hL : LookOK B w l L) (hm : ℕ → Bool)
    (hhm : ∀ c, hm c = (hcols B).contains c) (fired : ℕ → Bool) (e : ℕ × ℕ) (a : NF) (f : FL)
    (h : decodeUnitH L hm e = some (a, f)) :
    2 ^ 14 * (valQ e.2 * hidI B (Mrow w l) fired e.1) = NF.eval (vQ (roleVal w l)) a + FL.eval fired f := by
  unfold decodeUnitH at h
  split at h
  · rename_i c0 bu rest hu hg
    have hu' := hL.u _ _ hu
    have hg' := hL.g _ _ hg
    have hrh := readsHead_eq hg' hm hhm
    split_ifs at h with h1 h2 h3
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hh : hidI B (Mrow w l) fired e.1 = if fired e.1 then 1 else 0 := by
        unfold hidI; rw [hu']; simp only [hrh, h1, if_true]
      rw [hh]
      simp [FL.eval, NF.eval]
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have h1' : rest.any (fun x => hm x.1) = false := by simpa using h1
      have hh : hidI B (Mrow w l) fired e.1 = 0 := by
        unfold hidI; rw [hu']; simp only [hrh, h1', ← hhm, h2, Bool.false_eq_true, if_false, if_true]
      rw [hh]
      simp [FL.eval, NF.eval]
    · subst h3
      cases hd : decodeUnit L e with
      | none => rw [hd] at h; simp at h
      | some n =>
        rw [hd] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have h1' : rest.any (fun x => hm x.1) = false := by simpa using h1
        have hc0 : ∀ c0' bu', restOf B.u e.1 = some [(c0', bu')] → (hcols B).contains c0' = false := by
          intro c0' bu' h'
          rw [hu'] at h'
          simp only [Option.some.injEq, List.cons.injEq, Prod.mk.injEq, and_true] at h'
          rw [← h'.1, ← hhm]
          simpa using h2
        rw [decodeUnit_eval' hL fired e (by rw [hrh, h1']) hc0 n hd]
        simp [FL.eval]
  · simp at h

theorem decodeListH_eval {B : BlockData} {w : ℕ → Sym} {l : ℕ} {L : Look} (hL : LookOK B w l L) (hm : ℕ → Bool)
    (hhm : ∀ c, hm c = (hcols B).contains c) (fired : ℕ → Bool) :
    ∀ (rest : List (ℕ × ℕ)) (a : NF) (f : FL), decodeListH L hm rest = some (a, f) →
      2 ^ 14 * (rest.map fun e => valQ e.2 * hidI B (Mrow w l) fired e.1).sum =
        NF.eval (vQ (roleVal w l)) a + FL.eval fired f
  | [], a, f, h => by
    simp only [decodeListH, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [NF.eval, FL.eval]
  | e :: es, a, f, h => by
    simp only [decodeListH] at h
    split at h
    · rename_i a1 f1 b1 g1 h1 h2
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [List.map_cons, List.sum_cons, mul_add, decodeUnitH_eval hL hm hhm fired e a1 f1 h1,
        decodeListH_eval hL hm hhm fired es b1 g1 h2, NF.eval_append, FL.eval_append]
      ring
    · simp at h

/-- **the integer model's step at a column of a layer with heads** -/
theorem stepH_eval {B : BlockData} {w : ℕ → Sym} {l : ℕ} {L : Look} (hL : LookOK B w l L) (hm : ℕ → Bool)
    (hhm : ∀ c, hm c = (hcols B).contains c) (fired : ℕ → Bool) (c : ℕ) (a : NF) (f : FL)
    (h : decodeColH L hm (restOf B.dn c) c = some (a, f)) :
    stepI B (Mrow w l) fired c = NF.eval (vQ (roleVal w l)) a + FL.eval fired f := by
  unfold decodeColH at h
  cases hd : restOf B.dn c with
  | none =>
    simp only [hd, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [stepI, outI, hd, mul_zero, add_zero]
    rw [carried_eval hL c]
    simp [FL.eval]
  | some rest =>
    cases hl : decodeListH L hm rest with
    | none => simp [hd, hl] at h
    | some m =>
      obtain ⟨m1, m2⟩ := m
      simp only [hd, hl, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [stepI, outI, hd]
      have key := decodeListH_eval hL hm hhm fired rest m1 m2 hl
      rw [NF.eval_append, ← carried_eval hL c, key]
      ring

/-! ### The data step of a layer with heads -/

/-- the check of one column of a layer with heads -/
def colOKH (L : Look) (hm : ℕ → Bool) (FT : BT (ℕ × ℕ)) (d : Option (List (ℕ × ℕ))) (mc : CE) (mt : TF) (c : ℕ) : Bool :=
  match decodeColH L hm d c, CE.norm mc with
  | some (a, f), some b =>
    match mapF FT f with
    | some tf => permB (NF.canon a) (NF.canon (rsNF b)) && tfOK tf mt
    | none => false
  | _, _ => false

/-- the model's token form of column c after the layer -/
def mtokT (R' : BT Role) (mtok : Role → TF) (c : ℕ) : TF :=
  match R'.get c with
  | some r => mtok r
  | none => []

/-- **the data step of a layer with heads**: the units fire as `F win` says through the feature table `tbl` -/
theorem dataStepH_of_tries (l : ℕ) (tbl : List (ℕ × ℕ × ℕ)) (F : (ℕ → ℕ) → ℕ → ℕ → Bool)
    (hfired : ∀ win, firedAt win l (Mrow (symWin win) l) = firedOf tbl (F win))
    {R R' : BT Role} {U G DN : BT (List (ℕ × ℕ))} {FT : BT (ℕ × ℕ)} (hm : ℕ → Bool)
    (hR : mkT 12 (roleL l) = R) (hR' : mkT 12 (roleL (l + 1)) = R')
    (hU : mkT 14 (rowsKV (BsQ l).u) = U) (hG : mkT 14 (rowsKV (BsQ l).g) = G) (hDN : mkT 12 (rowsKV (BsQ l).dn) = DN)
    (hFT : mkT 14 (tbl.map fun e => (e.1, e.2)) = FT) (hhm : ∀ c, hm c = (hcols (BsQ l)).contains c)
    (mrole : Role → CE) (mtok : Role → TF)
    (hmod : ∀ win c r, role (l + 1) c = some r →
      (scaleZ r : ℚ) * CE.eval (roleU (symWin win) l) (mrole r) + TF.eval (F win) (mtok r) = roleVal (symWin win) (l + 1) r)
    (hchk : ∀ c, c < 2560 → colOKH (lookT R U G) hm FT (DN.get c) (mcolT R' mrole c) (mtokT R' mtok c) c = true) :
    DataStep l := by
  intro win hz c hc
  have hrow : zAt BsQ win l = Mrow (symWin win) l := by
    funext c'
    by_cases h : c' < 2560
    · exact hz c' h
    · rw [zAt_ge win l (by omega), mrow_ge _ _ (by omega)]
  have hL := lookT_ok hR hU hG (symWin win)
  have hc' := hchk c hc
  rw [← hDN, get_mkT 12 _ c (lt_of_lt_of_le hc (by norm_num)), ← restOf_kv] at hc'
  unfold colOKH at hc'
  cases hd : decodeColH (lookT R U G) hm (restOf (BsQ l).dn c) c with
  | none => rw [hd] at hc'; simp at hc'
  | some af =>
    obtain ⟨a, f⟩ := af
    cases hn : CE.norm (mcolT R' mrole c) with
    | none => rw [hd, hn] at hc'; simp at hc'
    | some b =>
      rw [hd, hn] at hc'
      simp only at hc'
      cases hmf : mapF FT f with
      | none => rw [hmf] at hc'; simp at hc'
      | some tf =>
        rw [hmf, Bool.and_eq_true] at hc'
        obtain ⟨hc1, hc2⟩ := hc'
        simp only [zAt]
        rw [if_pos hc, hrow, hfired win]
        have h1 := stepH_eval hL hm hhm (firedOf tbl (F win)) c a f hd
        rw [h1, ← NF.canon_eval _ a, permB_eval _ hc1, NF.canon_eval, rsNF_eval, CE.norm_eval _ _ b hn,
          mapF_eval tbl (F win) hFT f tf hmf, tfOK_eval (F win) hc2]
        have hm2 : ((CE.eval (roleU (symWin win) l) (mcolT R' mrole c) : ℤ) : ℚ) + TF.eval (F win) (mtokT R' mtok c) =
            (Mrow (symWin win) (l + 1) c : ℚ) := by
          unfold mcolT mtokT
          rw [← hR', get_mkT 12 _ c (lt_of_lt_of_le hc (by norm_num)), ← role_kv, mrow_role]
          cases h : role (l + 1) c with
          | none => simp [CE.eval, TF.eval]
          | some r =>
            simp only [CE.eval]
            push_cast
            exact hmod win c r h
        rw [hm2, Int.floor_intCast]

end TM.Parse.Sem
