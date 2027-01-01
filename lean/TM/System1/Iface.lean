/-
TM.System1.Iface: System 1 as the interface between the layer groups needs it (TM.Interface, version 1.0).

`ifaceSystem parse` is System 1 for the interface's parse: the line being checked is parsed by `okParse parse` (the parse,
restricted to the lines the interface can hold), and the records' lines by `parse`.  For every parse:
* `iface_facts`: `System1Facts parse (ifaceSystem parse)`: its records and names are the parse's, its verdict is the
  arithmetic's table `verdict1` with the look-ups of the name slots, it defines a name once, and it reads the records by name;
* `iface_sound`, `iface_givens_can_hold`, `iface_check_ok`: it is sound, its givens can always hold, and it approves or
  accepts only lines that the interface holds;
* the form-by-form statements of TM.System1.Facts apply to it with `iface_compat`.
The heart is `check_eq_verdict1`: on every line that the interface holds, System 1's checker is the table `verdict1`, with
the look-up of each name slot.
-/
import TM.Interface
import TM.System1.Facts

namespace TM
namespace System1

/-! ## 1. Lists -/

theorem all_congr' {α : Type} {l : List α} {f g : α → Bool} (h : ∀ x ∈ l, f x = g x) : l.all f = l.all g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.all_cons, h x (by simp), ih fun y hy => h y (by simp [hy])]

theorem filterMap_congr' {α β : Type} {l : List α} {f g : α → Option β} (h : ∀ x ∈ l, f x = g x) :
    l.filterMap f = l.filterMap g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filterMap_cons, h x (by simp), ih fun y hy => h y (by simp [hy])]

theorem finRange_filterMap {β γ : Type} (H : Option β → Option γ) (hH : H none = none) :
    ∀ (n : ℕ) (xs : List β), xs.length ≤ n →
      (List.finRange n).filterMap (fun i => H xs[i.val]?) = xs.filterMap (fun x => H (some x)) := by
  intro n
  induction n with
  | zero =>
    intro xs hxs
    have : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rfl
  | succ n ih =>
    intro xs hxs
    rw [List.finRange_succ, List.filterMap_cons, List.filterMap_map]
    cases xs with
    | nil => simp [hH]
    | cons x xs =>
      have h0 := ih xs (by simp at hxs; omega)
      have e : (fun i : Fin n => H (x :: xs)[(Fin.succ i).val]?) = fun i => H xs[i.val]? := by
        funext i
        simp
      simp only [Function.comp_def, e, h0, Fin.val_zero, List.getElem?_cons_zero, List.filterMap_cons]

theorem finRange_foldl {β : Type} (G : Option β → ℤ → ℤ) (hG : ∀ z, G none z = z) :
    ∀ (n : ℕ) (xs : List β), xs.length ≤ n → ∀ z0 : ℤ,
      (List.finRange n).foldl (fun z i => G xs[i.val]? z) z0 = xs.foldl (fun z x => G (some x) z) z0 := by
  intro n
  induction n with
  | zero =>
    intro xs hxs z0
    have : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rfl
  | succ n ih =>
    intro xs hxs z0
    rw [List.finRange_succ, List.foldl_cons, List.foldl_map]
    cases xs with
    | nil => simp [hG]
    | cons x xs =>
      have h0 := ih xs (by simp at hxs; omega) (G (some x) z0)
      have e : (fun z (i : Fin n) => G (x :: xs)[(Fin.succ i).val]? z) = fun z i => G xs[i.val]? z := by
        funext z i
        simp
      simp only [e, h0, Fin.val_zero, List.getElem?_cons_zero, List.foldl_cons]

/-! ## 2. Slots -/

theorem Operand.mem_names {Name : Type} (o : Operand Name) (n : Name) : n ∈ o.names ↔ o = .name n := by
  cases o <;> simp [Operand.names, eq_comm]

theorem Operand.mem_nums {Name : Type} (o : Operand Name) (k : ℕ) : k ∈ o.nums ↔ o = .num k := by
  cases o <;> simp [Operand.nums, eq_comm]

theorem lineSlot_zero (L : Line Nm) : lineSlot L 0 = some (.name (lineX L)) := by
  simp [lineSlot]

theorem lineSlot_succ (L : Line Nm) (i : Fin 13) : lineSlot L i.succ = (lineOps L)[i.val]? := by
  simp [lineSlot]

/-- what `lineOk` asks of a line -/
theorem lineOk_parts {L : Line Nm} (hok : lineOk L = true) :
    (∀ o ∈ lineOps L, ∀ k, o = .num k → k < 10 ^ 9) ∧ lineV1 L < 10 ^ 9 ∧ lineV2 L < 10 ^ 9 ∧
      (lineForm L ≠ .sum ∨ 2 ≤ (lineOps L).length) ∧ (lineOps L).length ≤ 13 := by
  simp only [lineOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨⟨hn, h1⟩, h2⟩, h3⟩, h4⟩ := hok
  refine ⟨fun o ho k hk => ?_, h1, h2, h3, h4⟩
  have h5 := hn o ho
  subst hk
  simpa using h5

/-- the numbers written in a line are its number operands, V1 and V2 -/
theorem mem_nums (L : Line Nm) (k : ℕ) (hk : k ∈ L.nums) :
    (∃ o ∈ lineOps L, o = .num k) ∨ k = lineV1 L ∨ k = lineV2 L := by
  cases L <;> simp only [Line.nums, lineOps, lineV1, lineV2, List.mem_append, List.mem_cons,
    List.not_mem_nil, List.mem_flatMap, List.mem_map, Operand.mem_nums] at hk ⊢ <;> aesop

/-- a line that the interface holds is well formed -/
theorem wf_of_lineOk {L : Line Nm} (hok : lineOk L = true) : L.WF := by
  obtain ⟨hn, h1, h2, h3, _⟩ := lineOk_parts hok
  refine ⟨fun k hk => ?_, ?_⟩
  · rcases mem_nums L k hk with ⟨o, ho, hko⟩ | hk1 | hk2
    · exact hn o ho k hko
    · rw [hk1]; exact h1
    · rw [hk2]; exact h2
  · cases L with
    | sum x p more v =>
      cases more with
      | nil => simp [lineForm, lineOps] at h3
      | cons m ms => rfl
    | _ => rfl

/-- the names in the slots 1 to 13 are the names of the operands -/
theorem slots_names (L : Line Nm) (hlen : (lineOps L).length ≤ 13) (P : Nm → Prop) :
    (∀ s : Fin 14, s.val ≠ 0 → ∀ n, lineSlot L s = some (.name n) → P n) ↔
      ∀ o ∈ lineOps L, ∀ n, o = .name n → P n := by
  constructor
  · intro h o ho n hon
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ho
    obtain ⟨hil, _⟩ := List.getElem?_eq_some_iff.1 hi
    have hs : lineSlot L ⟨i + 1, by omega⟩ = some (.name n) := by
      simp [lineSlot, hi, hon]
    exact h ⟨i + 1, by omega⟩ (by simp) n hs
  · intro h s hs n hsn
    have h' : (lineOps L)[s.val - 1]? = some (.name n) := by simpa [lineSlot, hs] using hsn
    exact h _ (List.mem_of_getElem? h') n rfl

/-- the step of a sum, part by part (sign, operand); no part: no change -/
def sumStep (f : Nm → ℕ) : Option (Sign × Operand Nm) → ℤ → ℤ
  | some (.plus, q), z => z + (q.val f : ℤ)
  | some (.minus, q), z => z - (q.val f : ℤ)
  | none, z => z

theorem sumFrom_eq_foldl (f : Nm → ℕ) : ∀ (more : List (Sign × Operand Nm)) (acc : ℤ),
    sumFrom f acc more = more.foldl (fun z x => sumStep f (some x) z) acc := by
  intro more
  induction more with
  | nil => intro acc; rfl
  | cons sq rest ih =>
    intro acc
    obtain ⟨s, q⟩ := sq
    cases s <;> simp only [sumFrom, List.foldl_cons, sumStep, ih]

/-- the signed sum of the slots 1 to 13 of a sum line is the sum of System 1 -/
theorem sumZ_eq (x : Nm) (p : Operand Nm) (more : List (Sign × Operand Nm)) (v : ℕ) (hlen : more.length + 1 ≤ 13)
    (g : Fin 14 → ℕ) (f : Nm → ℕ)
    (hg : ∀ s o, lineSlot (.sum x p more v) s = some o → g s = o.val f)
    (hg0 : ∀ s, lineSlot (.sum x p more v) s = none → g s = 0) :
    List.foldl (fun z s => if lineMinus (.sum x p more v) s = true then z - (g s : ℤ) else z + (g s : ℤ)) 0
      (List.filter (fun s => decide (1 ≤ s.val)) (List.finRange 14)) = sumVal f p more := by
  have hfil : List.filter (fun s : Fin 14 => decide (1 ≤ s.val)) (List.finRange 14) = (List.finRange 13).map Fin.succ := by
    decide
  have hstep : (fun z (i : Fin 13) =>
      if lineMinus (.sum x p more v) i.succ = true then z - (g i.succ : ℤ) else z + (g i.succ : ℤ)) =
      fun z i => sumStep f (((Sign.plus, p) :: more)[i.val]?) z := by
    funext z i
    obtain ⟨j, hj⟩ := i
    have hsl : lineSlot (.sum x p more v) (Fin.succ ⟨j, hj⟩) = (p :: more.map Prod.snd)[j]? := by
      rw [lineSlot_succ]; rfl
    cases j with
    | zero =>
      have h1 : g (Fin.succ ⟨0, hj⟩) = p.val f := hg _ p (by rw [hsl]; rfl)
      rw [h1]
      simp [lineMinus, sumStep]
    | succ j =>
      have hm : lineMinus (.sum x p more v) (Fin.succ ⟨j + 1, hj⟩) =
          decide ((more[j]?).map Prod.fst = some Sign.minus) := by
        simp [lineMinus]
      cases hmj : more[j]? with
      | none =>
        have h0 : g (Fin.succ ⟨j + 1, hj⟩) = 0 := hg0 _ (by rw [hsl]; simp [hmj])
        rw [hm, h0]
        simp [hmj, sumStep]
      | some sq =>
        obtain ⟨s, q⟩ := sq
        have h1 : g (Fin.succ ⟨j + 1, hj⟩) = q.val f := hg _ q (by rw [hsl]; simp [hmj])
        rw [hm, h1]
        cases s <;> simp [hmj, sumStep]
  simp only [hfil, List.foldl_map]
  rw [hstep, finRange_foldl (sumStep f) (fun _ => rfl) 13 ((Sign.plus, p) :: more) (by simp; omega) 0]
  rw [List.foldl_cons, ← sumFrom_eq_foldl, sumVal]
  simp [sumStep]

/-! ## 3. System 1's checker is the arithmetic's table -/

set_option linter.unusedSimpArgs false in
/-- **On every line that the interface holds, System 1's checker is the table `verdict1`** of the arithmetic, with the look-up
of each name slot -/
theorem check_eq_verdict1 (L : Line Nm) (hok : lineOk L = true) (look : Nm → Option ℕ) (lk : Fin 14 → Option ℕ)
    (hlk : ∀ s n, lineSlot L s = some (.name n) → lk s = look n) :
    Line.check look L = verdict1 (some L) lk := by
  have hlen : (lineOps L).length ≤ 13 := (lineOk_parts hok).2.2.2.2
  have hwf : L.WF := wf_of_lineOk hok
  simp (config := { zeta := false }) only [verdict1]
  extract_lets val fresh names sumZ yesIf
  have hfresh : fresh = (look (lineX L)).isNone := by
    simp only [fresh, hlk 0 (lineX L) (lineSlot_zero L)]
  have hval : ∀ s o, lineSlot L s = some o → val s = o.val (Line.valOf look) := by
    intro s o hs
    cases o with
    | num k => simp only [val, hs, Operand.val]
    | name n => simp only [val, hs, hlk s n hs, Operand.val, Line.valOf]
  have hval0 : ∀ s, lineSlot L s = none → val s = 0 := by
    intro s hs
    simp only [val, hs]
  have hnames : names = true ↔ ∀ o ∈ lineOps L, ∀ n, o = .name n → look n ≠ none := by
    rw [← slots_names L hlen]
    simp only [names, List.all_eq_true, List.mem_finRange, true_implies]
    constructor
    · intro h s hs n hsn
      have h' := h s
      rw [hsn] at h'
      have h'' : (lk s).isSome = true := by simpa [hs] using h'
      rw [hlk s n hsn] at h''
      exact Option.isSome_iff_ne_none.1 h''
    · intro h s
      by_cases hs : s.val = 0
      · simp [hs]
      · cases hsl : lineSlot L s with
        | none => simp
        | some o =>
          cases o with
          | name n =>
            have h' := h s hs n hsl
            rw [← hlk s n hsl] at h'
            simpa [hs, Option.isSome_iff_ne_none] using h'
          | num k => simp
  cases L
  case given x v =>
    show Line.check look (.given x v) = (if fresh = true then Verdict.given else Verdict.no)
    unfold Line.check
    refine if_congr ?_ rfl rfl
    rw [hfresh]
    simp [hwf, Line.Fresh, Line.Known, Line.Holds, Line.defName, Line.opNames, lineX]
  case product x a b v =>
    show Line.check look (.product x a b v) =
      (if (fresh && names && decide (val 1 * val 2 = lineV1 (.product x a b v))) = true then Verdict.yes else Verdict.no)
    rw [hval 1 a rfl, hval 2 b rfl]
    unfold Line.check
    refine if_congr ?_ rfl rfl
    rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, hfresh, hnames]
    simp [hwf, Line.Fresh, Line.Known, Line.Holds, Line.defName, Line.opNames, lineX, lineOps, lineV1,
      Operand.mem_names, or_imp, forall_and, Option.isSome_iff_ne_none]
    tauto
  case exactDiv x a b v =>
    show Line.check look (.exactDiv x a b v) =
      (if (fresh && names && decide (val 2 ≠ 0) && decide (lineV1 (.exactDiv x a b v) * val 2 = val 1)) = true
        then Verdict.yes else Verdict.no)
    rw [hval 1 a rfl, hval 2 b rfl]
    unfold Line.check
    refine if_congr ?_ rfl rfl
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, hfresh, hnames]
    simp [hwf, Line.Fresh, Line.Known, Line.Holds, Line.defName, Line.opNames, lineX, lineOps, lineV1,
      Operand.mem_names, or_imp, forall_and, Option.isSome_iff_ne_none]
    tauto
  case divRem x a b q r =>
    show Line.check look (.divRem x a b q r) =
      (if (fresh && names && decide (lineV2 (.divRem x a b q r) < val 2) &&
          decide (val 1 = lineV1 (.divRem x a b q r) * val 2 + lineV2 (.divRem x a b q r))) = true
        then Verdict.yes else Verdict.no)
    rw [hval 1 a rfl, hval 2 b rfl]
    unfold Line.check
    refine if_congr ?_ rfl rfl
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, hfresh, hnames]
    simp [hwf, Line.Fresh, Line.Known, Line.Holds, Line.defName, Line.opNames, lineX, lineOps, lineV1, lineV2,
      Operand.mem_names, or_imp, forall_and, Option.isSome_iff_ne_none]
    tauto
  case remDiv x a b r q =>
    show Line.check look (.remDiv x a b r q) =
      (if (fresh && names && decide (lineV1 (.remDiv x a b r q) < val 2) &&
          decide (val 1 = lineV2 (.remDiv x a b r q) * val 2 + lineV1 (.remDiv x a b r q))) = true
        then Verdict.yes else Verdict.no)
    rw [hval 1 a rfl, hval 2 b rfl]
    unfold Line.check
    refine if_congr ?_ rfl rfl
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, hfresh, hnames]
    simp [hwf, Line.Fresh, Line.Known, Line.Holds, Line.defName, Line.opNames, lineX, lineOps, lineV1, lineV2,
      Operand.mem_names, or_imp, forall_and, Option.isSome_iff_ne_none]
    tauto
  case sum x p more v =>
    have hlen' : more.length + 1 ≤ 13 := by simpa [lineOps] using hlen
    have hsum : sumZ = sumVal (Line.valOf look) p more := sumZ_eq x p more v hlen' val _ hval hval0
    show Line.check look (.sum x p more v) =
      (if (fresh && names && decide (sumZ = (lineV1 (.sum x p more v) : ℤ))) = true then Verdict.yes else Verdict.no)
    rw [hsum]
    unfold Line.check
    refine if_congr ?_ rfl rfl
    rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, hfresh, hnames]
    simp [hwf, Line.Fresh, Line.Known, Line.Holds, Line.defName, Line.opNames, lineX, lineOps, lineV1,
      Operand.mem_names, List.forall_mem_cons, List.mem_flatMap, List.mem_map]
    aesop
  case less x a =>
    show Line.check look (.less x a) =
      (if (!fresh && names && decide (val 0 < val 1)) = true then Verdict.yes else Verdict.no)
    rw [hval 0 (.name x) rfl, hval 1 a rfl]
    unfold Line.check
    refine if_congr ?_ rfl rfl
    rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', hfresh, hnames]
    simp [hwf, Line.Fresh, Line.Known, Line.Holds, Line.defName, Line.opNames, lineX, lineOps,
      Operand.mem_names, Operand.val, or_imp, forall_and, Option.isSome_iff_ne_none]
  case greater x a =>
    show Line.check look (.greater x a) =
      (if (!fresh && names && decide (val 1 < val 0)) = true then Verdict.yes else Verdict.no)
    rw [hval 0 (.name x) rfl, hval 1 a rfl]
    unfold Line.check
    refine if_congr ?_ rfl rfl
    rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', hfresh, hnames]
    simp [hwf, Line.Fresh, Line.Known, Line.Holds, Line.defName, Line.opNames, lineX, lineOps,
      Operand.mem_names, Operand.val, or_imp, forall_and, Option.isSome_iff_ne_none]
  case equal x y =>
    show Line.check look (.equal x y) =
      (if (!fresh && names && decide (val 0 = val 1)) = true then Verdict.yes else Verdict.no)
    rw [hval 0 (.name x) rfl, hval 1 (.name y) rfl]
    unfold Line.check
    refine if_congr ?_ rfl rfl
    rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', hfresh, hnames]
    simp [hwf, Line.Fresh, Line.Known, Line.Holds, Line.defName, Line.opNames, lineX, lineOps,
      Operand.mem_names, Operand.val, or_imp, forall_and, Option.isSome_iff_ne_none]

/-! ## 4. System 1 for the interface's parse -/

/-- **System 1 for the interface's parse**: the line being checked is parsed by `okParse parse` (the lines the interface can
hold), the records' lines by `parse` -/
def ifaceSystem (parse : List (Fin Vq) → Option (Line Nm)) : RuleSystem Vq Nm ℕ (Nm → ℕ) :=
  system2 (okParse parse) parse

variable (parse : List (Fin Vq) → Option (Line Nm))

theorem okParse_some {l : List (Fin Vq)} {L : Line Nm} (h : okParse parse l = some L) :
    parse l = some L ∧ lineOk L = true :=
  Option.filter_eq_some_iff.1 h

/-- the interface's parse of a checked line gives only lines that the parse of the records gives -/
theorem iface_compat : Compat (okParse parse) parse := fun _ _ h => (okParse_some parse h).1

/-- the interface's defines is System 1's -/
theorem lineDefines_eq (L : Line Nm) : lineDefines L = L.defines := by
  cases L <;> rfl

theorem filterMap_names (xs : List (Operand Nm)) :
    xs.filterMap (fun o => (o.names).head?) = xs.flatMap Operand.names := by
  induction xs with
  | nil => rfl
  | cons o xs ih =>
    rw [List.filterMap_cons, List.flatMap_cons, ← ih]
    cases o <;> rfl

theorem Operand.names_name {Name : Type} (n : Name) : (Operand.name n : Operand Name).names = [n] := rfl

/-- the names of a line, slot by slot, are the names System 1's line uses -/
theorem lineUses_eq (L : Line Nm) (hlen : (lineOps L).length ≤ 13) : lineUses L = L.uses := by
  unfold lineUses
  rw [filterMap_congr' (g := fun s => (lineSlot L s).bind fun o' => (o'.names).head?) (fun s _ => by
    split
    · rename_i n h
      simp [h, Operand.names]
    · rename_i h
      cases hs : lineSlot L s with
      | none => rfl
      | some o =>
        cases o with
        | name n => exact absurd hs (h n)
        | num k => rfl)]
  rw [List.finRange_succ, List.filterMap_cons, List.filterMap_map]
  simp only [Function.comp_def, lineSlot_zero, lineSlot_succ, Option.bind_some, Operand.names_name, List.head?_cons]
  have hfm := finRange_filterMap (fun o : Option (Operand Nm) => o.bind fun o' => (o'.names).head?) rfl 13 (lineOps L)
    hlen
  simp only [Option.bind_some] at hfm
  rw [hfm, filterMap_names]
  cases L <;> simp [Line.uses, Line.defName, Line.opNames, lineOps, lineX, Operand.names, List.flatMap_map]

/-! ## 5. The facts of System 1 for the glue -/

/-- the interface's rule system approves or accepts only lines that the interface holds (a hypothesis of lemma L) -/
theorem iface_check_ok (rs : List (Record Vq)) (l : List (Fin Vq)) :
    (ifaceSystem parse).check rs l ≠ .no → (okParse parse l).isSome := by
  intro h
  change check (okParse parse) parse rs l ≠ .no at h
  cases hp : okParse parse l with
  | none => simp [check, hp] at h
  | some L => rfl

/-- **The facts of System 1 that the glue uses** (TM.Interface, `System1Facts`), for every parse -/
theorem iface_facts : System1Facts parse (ifaceSystem parse) where
  defines l := by
    change (parse l).bind Line.defines = (parse l).bind lineDefines
    congr 1
    funext L
    exact (lineDefines_eq L).symm
  uses l := by
    change ((okParse parse l).map Line.uses).getD [] = ((okParse parse l).map lineUses).getD []
    cases hp : okParse parse l with
    | none => rfl
    | some L =>
      have hok := (okParse_some parse hp).2
      simp only [Option.map_some, Option.getD_some]
      exact (lineUses_eq L (lineOk_parts hok).2.2.2.2).symm
  check rs l := by
    change check (okParse parse) parse rs l = _
    unfold check
    cases hp : okParse parse l with
    | none => rfl
    | some L =>
      have hok := (okParse_some parse hp).2
      refine check_eq_verdict1 L hok (look parse rs) (lookups (ifaceSystem parse) rs L) ?_
      intro s n hs
      simp only [lookups, hs]
      exact lookup_eq (okParse parse) parse rs n
  once := definesOnce2 (iface_compat parse)
  by_name := byName2 (okParse parse) parse

/-- the interface's rule system is sound -/
theorem iface_sound : (ifaceSystem parse).Sound := sound2 (iface_compat parse)

/-- the givens of the interface's rule system can always hold -/
theorem iface_givens_can_hold {rs : List (Record Vq)} (hm : (ifaceSystem parse).Made rs) :
    ∃ env, (ifaceSystem parse).GivensHold rs env :=
  givens_can_hold (iface_compat parse) hm

end System1
end TM

#print axioms TM.System1.check_eq_verdict1
#print axioms TM.System1.iface_facts
#print axioms TM.System1.iface_sound
#print axioms TM.System1.iface_givens_can_hold
#print axioms TM.System1.iface_check_ok
