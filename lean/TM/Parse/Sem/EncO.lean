/-
TM.Parse.Sem.EncO: `Sem w L` for the operation lines (lemma P, part P5): product, exact division, // (Q, R), % (R, Q) and sum,
for a window that shows the line.  The line as symbols is the operation line of TM.Parse.Sem.GLine (`symLine_op`), valid
(`opOK_of`), so the layer lemmas of OpForm*.lean apply.
-/
import TM.Parse.Sem.EncS
import TM.Parse.Sem.Lex5

namespace TM.Parse.Sem

open Finset TM TM.System1 TM.Parse

/-- an operand as an operand of a generalized line -/
def atomOf : Operand Nm → GAtom
  | .name n => .nm (.sn n)
  | .num k => .num k

theorem atomOf_syms (a : Operand Nm) : (atomOf a).syms = opSym a := by cases a <;> rfl

/-- the parts of an operation line -/
def opParts : Line Nm → List Part
  | .product _ a b _ => [(.eq, atomOf a), (.ti, atomOf b)]
  | .exactDiv _ a b _ => [(.eq, atomOf a), (.dv, atomOf b)]
  | .divRem _ a b _ _ => [(.eq, atomOf a), (.fd, atomOf b)]
  | .remDiv _ a b _ _ => [(.eq, atomOf a), (.mo, atomOf b)]
  | .sum _ p more _ => (.eq, atomOf p) :: more.map (fun sq => (signS sq.1, atomOf sq.2))
  | _ => []

/-- the tail of an operation line -/
def opTail : Line Nm → List Sym
  | .product _ _ _ v => .eq :: valS v
  | .exactDiv _ _ _ v => .eq :: valS v
  | .divRem _ _ _ q r => [.eq] ++ valS q ++ [.cm] ++ valS r
  | .remDiv _ _ _ r q => [.eq] ++ valS r ++ [.cm] ++ valS q
  | .sum _ _ _ v => .eq :: valS v
  | _ => []

/-- the operation lines -/
def IsOp : Line Nm → Prop
  | .product .. => True
  | .exactDiv .. => True
  | .divRem .. => True
  | .remDiv .. => True
  | .sum .. => True
  | _ => False

theorem partS_atom (s : Sym) (a : Operand Nm) : partS (s, atomOf a) = s :: opSym a := by
  simp [partS, atomOf_syms]

theorem symLine_op (L : Line Nm) (h : IsOp L) : symLine L = opLine (.pn (lineX L)) (opParts L) (opTail L) := by
  cases L <;> simp only [IsOp] at h <;>
    simp [symLine, opLine, opParts, opTail, lineX, partS_atom, List.flatMap_map, Function.comp_def]

theorem opParts_snd (L : Line Nm) (h : IsOp L) : (opParts L).map Prod.snd = (lineOps L).map atomOf := by
  cases L <;> simp only [IsOp] at h <;> simp [opParts, lineOps, Function.comp_def]

theorem opParts_length (L : Line Nm) (h : IsOp L) : (opParts L).length = (lineOps L).length := by
  have := congrArg List.length (opParts_snd L h)
  simpa using this

theorem opParts_get (L : Line Nm) (h : IsOp L) (i : ℕ) (hi : i < (opParts L).length) :
    (opParts L)[i].2 = atomOf ((lineOps L)[i]'(by rw [← opParts_length L h]; exact hi)) := by
  have e := congrArg (fun l => l[i]?) (opParts_snd L h)
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem (show i < (lineOps L).length by rw [← opParts_length L h]; exact hi)] at e
  simpa using e

theorem lineOk_ops {L : Line Nm} (hok : lineOk L = true) :
    (∀ o ∈ lineOps L, ∀ k, o = .num k → k < 10 ^ 9) ∧ lineV1 L < 10 ^ 9 ∧ lineV2 L < 10 ^ 9 ∧
      (lineForm L = .sum → 2 ≤ (lineOps L).length) := by
  unfold lineOk at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, List.all_eq_true] at hok
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, _⟩ := hok
  refine ⟨fun o ho k hk => ?_, h2, h3, fun hs => ?_⟩
  · have := h1 o ho
    rw [hk] at this
    simpa using this
  · rcases h4 with h4 | h4
    · simp at h4; exact absurd hs h4
    · exact h4

/-- **the operation line of a held line is valid** -/
theorem opOK_of (L : Line Nm) (h : IsOp L) (hok : lineOk L = true) (hlen : (symLine L).length ≤ 31) :
    OpOK (.pn (lineX L)) (opParts L) (opTail L) ∧ opKind (opParts L) (opTail L) := by
  obtain ⟨hnum, hv1, hv2, hsum⟩ := lineOk_ops hok
  have hatoms : ∀ i (hi : i < (opParts L).length), ((opParts L)[i]).2.ok := by
    intro i hi
    rw [opParts_get L h i hi]
    have hmem := List.getElem_mem (show i < (lineOps L).length by rw [← opParts_length L h]; exact hi)
    cases ho : (lineOps L)[i]'(by rw [← opParts_length L h]; exact hi) with
    | name n => rfl
    | num k => exact hnum _ (ho ▸ hmem) k rfl
  have hlen' : (opLine (.pn (lineX L)) (opParts L) (opTail L)).length ≤ 31 := by rw [← symLine_op L h]; exact hlen
  cases L <;> simp only [IsOp] at h
  · refine ⟨⟨by simp, by simp [opParts], rfl, fun i hi h1 => ?_, hatoms, Or.inl ⟨_, hv1, rfl⟩, hlen'⟩, ?_⟩
    · have : i = 1 := by simp [opParts] at hi; omega
      subst this; rfl
    · exact Or.inl ⟨by simp [opParts], Or.inl rfl, _, hv1, rfl⟩
  · refine ⟨⟨by simp, by simp [opParts], rfl, fun i hi h1 => ?_, hatoms, Or.inl ⟨_, hv1, rfl⟩, hlen'⟩, ?_⟩
    · have : i = 1 := by simp [opParts] at hi; omega
      subst this; rfl
    · exact Or.inl ⟨by simp [opParts], Or.inr rfl, _, hv1, rfl⟩
  · refine ⟨⟨by simp, by simp [opParts], rfl, fun i hi h1 => ?_, hatoms, Or.inr ⟨_, _, hv1, hv2, rfl⟩, hlen'⟩, ?_⟩
    · have : i = 1 := by simp [opParts] at hi; omega
      subst this; rfl
    · exact Or.inr (Or.inl ⟨by simp [opParts], Or.inl rfl, _, _, hv1, hv2, rfl⟩)
  · refine ⟨⟨by simp, by simp [opParts], rfl, fun i hi h1 => ?_, hatoms, Or.inr ⟨_, _, hv1, hv2, rfl⟩, hlen'⟩, ?_⟩
    · have : i = 1 := by simp [opParts] at hi; omega
      subst this; rfl
    · exact Or.inr (Or.inl ⟨by simp [opParts], Or.inr rfl, _, _, hv1, hv2, rfl⟩)
  · rename_i x p more v
    have h2 := hsum rfl
    simp only [lineOps, List.length_cons, List.length_map] at h2
    have hsg : ∀ i (hi : i < (opParts (.sum x p more v)).length), 1 ≤ i →
        (opParts (.sum x p more v))[i].1 = .pl ∨ (opParts (.sum x p more v))[i].1 = .mi := by
      intro i hi h1
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      simp only [opParts, List.getElem_cons_succ, List.getElem_map]
      cases (more[j]'(by simp [opParts] at hi; omega)).1 <;> simp [signS]
    refine ⟨⟨by simp, by simp [opParts]; omega, rfl, fun i hi h1 => ?_, hatoms, Or.inl ⟨_, hv1, rfl⟩, hlen'⟩, ?_⟩
    · rcases hsg i hi h1 with h | h <;> rw [h] <;> rfl
    · exact Or.inr (Or.inr ⟨hsg, _, hv1, rfl⟩)

variable {w : ℕ → Sym}

/-- the operand slots of an operation line in the window -/
theorem slotOK_op {L : Line Nm} (h : IsOp L) (ho : OpOK (.pn (lineX L)) (opParts L) (opTail L))
    (hs : Shows w (opLine (.pn (lineX L)) (opParts L) (opTail L))) (s : Fin 14) (hs1 : 1 ≤ s.val) : SlotOK w L s := by
  unfold SlotOK
  rw [lineOps_slot L s hs1]
  have hs13 : s.val ≤ 13 := by omega
  by_cases hi : s.val - 1 < (lineOps L).length
  · rw [List.getElem?_eq_getElem hi]
    have hi' : s.val - 1 < (opParts L).length := by rw [opParts_length L h]; exact hi
    have hpart := opParts_get L h (s.val - 1) hi'
    have hP := Pp_le ho (s.val - 1) hi'
    have hd : dist6P w s.val (Pp (opParts L) (opTail L) (s.val - 1)) :=
      (dist6P_iff ho hs s.val _ hs1 hs13 hP.1).2 ⟨hi', rfl⟩
    cases hoo : (lineOps L)[s.val - 1] with
    | name y =>
      rw [hoo] at hpart
      refine ⟨_, mem_Icc.2 hP, hd, ?_⟩
      have hat := atom_at hs (s.val - 1) hi' 0 (by rw [hpart]; simp [atomOf, GAtom.syms])
      rw [show Qp (opParts L) (opTail L) (s.val - 1) - 1 - 0 = Pp (opParts L) (opTail L) (s.val - 1) by
        rw [atom_len_nm (tl := opTail L) _ hi' (.sn y) hpart]; omega] at hat
      rw [hat]
      simp only [hpart, atomOf, GAtom.syms, List.getElem_cons_zero]
    | num v =>
      rw [hoo] at hpart
      refine ⟨_, mem_Icc.2 hP, hd, ?_, fun j b => ?_⟩
      · have := atom_dig' hs (s.val - 1) hi' v hpart 0 (by rw [decS_length]; exact decimal_length_pos v)
        simpa using this
      · rw [valP_iff ho hs s.val j b hs1 hs13]
        constructor
        · rintro ⟨_, v', hv', hb⟩
          rw [hpart] at hv'
          cases hv'
          exact hb
        · intro hb
          exact ⟨hi', v, hpart, hb⟩
  · rw [List.getElem?_eq_none (by omega)]
    intro hu
    have := (usedP_iff ho hs s.val hs1 hs13).1 hu
    rw [opParts_length L h] at this
    exact hi this

theorem lineDefines_op {L : Line Nm} (h : IsOp L) : lineDefines L = some (lineX L, lineV1 L) := by
  cases L <;> simp only [IsOp] at h <;> rfl

theorem sum_signs (x : Nm) (p : Operand Nm) (more : List (Sign × Operand Nm)) (v : ℕ) :
    ∀ i (hi : i < (opParts (.sum x p more v)).length), 1 ≤ i →
      (opParts (.sum x p more v))[i].1 = .pl ∨ (opParts (.sum x p more v))[i].1 = .mi := by
  intro i hi h1
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have hj : j < more.length := by simp [opParts] at hi; omega
  simp only [opParts, List.getElem_cons_succ, List.getElem_map]
  cases (more[j]'hj).1 <;> simp [signS]

/-- **a window that shows a held operation line** -/
theorem sem_op {L : Line Nm} (h : IsOp L) (hs : Shows w (symLine L)) (hok : lineOk L = true) : Sem w L := by
  have hs' : Shows w (opLine (.pn (lineX L)) (opParts L) (opTail L)) := symLine_op L h ▸ hs
  obtain ⟨ho, _⟩ := opOK_of L h hok hs.len
  obtain ⟨_, hv1, hv2, _⟩ := lineOk_ops hok
  have hdf := op_df ho hs'
  have hnlg : ¬ (fLtP w ∨ fGtP w) := by
    rintro (h1 | h1)
    · exact op_not_lt ho hs' h1
    · exact op_not_gt ho hs' h1
  have hstart : ∃ k ∈ Icc 1 31, isStart w k ∧ w k = .pn (lineX L) := start_of_shows hs' rfl
  have hD := lineDefines_op h
  have hslot := slotOK_op h ho hs'
  have hnoBP := op_noBP ho hs'
  have hdfS : dfP w ↔ (lineDefines L).isSome = true := by rw [hD]; simp [hdf]
  have hdvOf : (∀ j b, (v1L3P w j b ∧ ¬ (fLtP w ∨ fGtP w)) ↔ (lineV1 L / 10 ^ j % 10).testBit b = true) →
      ∀ j b, (v1L3P w j b ∧ dfP w) ↔ ((lineDefines L).isSome = true ∧ (lineV1 L / 10 ^ j % 10).testBit b = true) := by
    intro hv j b
    rw [hD]
    simp only [Option.isSome_some, true_and]
    rw [← hv j b]
    constructor
    · rintro ⟨h1, _⟩; exact ⟨h1, hnlg⟩
    · rintro ⟨h1, _⟩; exact ⟨h1, hdf⟩
  have hminusBin : ¬ fSumP w → (∀ s : Fin 14, lineMinus L s = false) →
      ∀ s : Fin 14, 2 ≤ s.val → (minusP w s.val ↔ lineMinus L s = true) := by
    intro hns hlm s hs2
    rw [minusP_iff ho hs' s.val hs2 (by omega), hlm s]
    simp only [Bool.false_eq_true, iff_false]
    rintro ⟨hsum, _⟩
    exact hns hsum
  have hv2zero : lineV2 L = 0 → opTail L = .eq :: valS (lineV1 L) → ∀ j b,
      ((digs w 1 (j + 1) ∧ (w (j + 1)).bitOf b = true ∧ divrEx w) ∧ (fQuotP w ∨ fRemP w)) ↔
        (lineV2 L / 10 ^ j % 10).testBit b = true := by
    intro hz ht j b
    rw [hz, bcd_zero]
    simp only [Bool.false_eq_true, iff_false]
    rw [ht] at hs'
    exact op_v2_one hs' j b
  cases L with
  | given _ _ => exact absurd h (by simp [IsOp])
  | less _ _ => exact absurd h (by simp [IsOp])
  | greater _ _ => exact absurd h (by simp [IsOp])
  | equal _ _ => exact absurd h (by simp [IsOp])
  | product x a b v =>
    have hf : fProductP w := op_product ho hs' rfl rfl v hv1 rfl
    have hv1' := fun j b => op_v1_one ho hs' v rfl j b
    exact ⟨⟨Or.inr (Or.inl (Or.inl hf)), hnoBP⟩, hf, hstart, hslot,
      hminusBin (not_formOf (f0 := .product) hf .sum (by decide)) (fun _ => rfl), hv1', hv2zero rfl rfl, hdfS,
      hdvOf hv1'⟩
  | exactDiv x a b v =>
    have hf : fExactP w := op_exact ho hs' rfl rfl v hv1 rfl
    have hv1' := fun j b => op_v1_one ho hs' v rfl j b
    exact ⟨⟨Or.inr (Or.inl (Or.inr (Or.inl hf))), hnoBP⟩, hf, hstart, hslot,
      hminusBin (not_formOf (f0 := .exact) hf .sum (by decide)) (fun _ => rfl), hv1', hv2zero rfl rfl, hdfS,
      hdvOf hv1'⟩
  | divRem x a b q r =>
    have hf : fQuotP w := op_quot ho hs' rfl rfl q r hv1 hv2 rfl
    have hv1' := fun j b => op_v1_two ho hs' q r hv1 hv2 rfl j b
    exact ⟨⟨Or.inr (Or.inl (Or.inr (Or.inr (Or.inl hf)))), hnoBP⟩, hf, hstart, hslot,
      hminusBin (not_formOf (f0 := .quot) hf .sum (by decide)) (fun _ => rfl), hv1',
      fun j b => op_v2_two ho hs' q r hv1 hv2 rfl (Or.inl hf) j b, hdfS, hdvOf hv1'⟩
  | remDiv x a b r q =>
    have hf : fRemP w := op_rem ho hs' rfl rfl r q hv1 hv2 rfl
    have hv1' := fun j b => op_v1_two ho hs' r q hv1 hv2 rfl j b
    exact ⟨⟨Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl hf))))), hnoBP⟩, hf, hstart, hslot,
      hminusBin (not_formOf (f0 := .rem) hf .sum (by decide)) (fun _ => rfl), hv1',
      fun j b => op_v2_two ho hs' r q hv1 hv2 rfl (Or.inr hf) j b, hdfS, hdvOf hv1'⟩
  | sum x p more v =>
    have hf : fSumP w := op_sum ho hs' (sum_signs x p more v) v hv1 rfl
    have hv1' := fun j b => op_v1_one ho hs' v rfl j b
    refine ⟨⟨Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr hf))))), hnoBP⟩, hf, hstart, hslot, fun s hs2 => ?_,
      hv1', hv2zero rfl rfl, hdfS, hdvOf hv1'⟩
    rw [minusP_iff ho hs' s.val hs2 (by omega)]
    simp only [lineMinus, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨_, hi, hm⟩
      have hj : s.val - 2 < more.length := by simp [opParts] at hi; omega
      simp only [show s.val - 1 = s.val - 2 + 1 from by omega, opParts, List.getElem_cons_succ, List.getElem_map] at hm
      refine ⟨hs2, ?_⟩
      rw [List.getElem?_eq_getElem hj]
      simp only [Option.map_some, Option.some.injEq]
      cases hq : (more[s.val - 2]'hj).1 with
      | plus => rw [hq] at hm; simp [signS] at hm
      | minus => rfl
    · rintro ⟨_, hm⟩
      have hj : s.val - 2 < more.length := by
        by_contra hc
        rw [List.getElem?_eq_none (by omega)] at hm
        simp at hm
      rw [List.getElem?_eq_getElem hj] at hm
      simp only [Option.map_some, Option.some.injEq] at hm
      refine ⟨hf, by simp [opParts]; omega, ?_⟩
      simp only [show s.val - 1 = s.val - 2 + 1 from by omega, opParts, List.getElem_cons_succ, List.getElem_map, hm]
      rfl

/-- **a window that shows a held line: the layer predicates of the line** -/
theorem sem_of_shows {L : Line Nm} (hs : Shows w (symLine L)) (hok : lineOk L = true) : Sem w L := by
  cases L with
  | given x v => exact sem_given hs hok
  | less x a =>
    cases a with
    | name y => exact sem_rel_name (Or.inl ⟨rfl, rfl⟩) (by simpa [symLine, opSym] using hs)
    | num v =>
      have hv : v < 10 ^ 9 := (lineOk_ops hok).1 (.num v) (by simp [lineOps]) v rfl
      exact sem_rel_num (Or.inl ⟨rfl, rfl⟩) (by simpa [symLine, opSym, valS] using hs) hv
  | greater x a =>
    cases a with
    | name y => exact sem_rel_name (Or.inr (Or.inl ⟨rfl, rfl⟩)) (by simpa [symLine, opSym] using hs)
    | num v =>
      have hv : v < 10 ^ 9 := (lineOk_ops hok).1 (.num v) (by simp [lineOps]) v rfl
      exact sem_rel_num (Or.inr ⟨rfl, rfl⟩) (by simpa [symLine, opSym, valS] using hs) hv
  | equal x y => exact sem_rel_name (Or.inr (Or.inr ⟨rfl, rfl⟩)) (by simpa [symLine] using hs)
  | product x a b v => exact sem_op trivial hs hok
  | exactDiv x a b v => exact sem_op trivial hs hok
  | divRem x a b q r => exact sem_op trivial hs hok
  | remDiv x a b r q => exact sem_op trivial hs hok
  | sum x p more v => exact sem_op trivial hs hok

end TM.Parse.Sem
