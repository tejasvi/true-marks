/-
TM.Parse.Sem.Sound: the soundness of the parse with its names (lemma P, part P5).  If the window's layer predicates give WS
(exactly one form, no bad neighbour), slot 0 reads a plain name and every operand slot whose place holds a token outside the
skeleton reads a spaced name, then the window shows a line the interface holds (`sound`).  So for a line the interface does not
hold, the WF clause of ParseMalformed holds (`wfClause`).
-/
import TM.Parse.Sem.Mal

namespace TM.Parse.Sem

open Finset TM TM.System1 TM.Parse

variable {w : ℕ → Sym}

/-- an operand of a generalized line as an operand of a parsed line (a spaced name or a number) -/
def opOfAtom : GAtom → Operand Nm
  | .nm (.sn y) => .name y
  | .num v => .num v
  | _ => .num 0

/-- the name operands of a generalized line are spaced names -/
def NameAtom (a : GAtom) : Prop := ∀ t, a = .nm t → ∃ y, t = .sn y

theorem atomOf_opOfAtom (a : GAtom) (h : NameAtom a) : atomOf (opOfAtom a) = a := by
  cases a with
  | nm t =>
    obtain ⟨y, rfl⟩ := h t rfl
    rfl
  | num v => rfl

theorem opOfAtom_num {a : GAtom} (hok : a.ok) (h : NameAtom a) (k : ℕ) (hk : opOfAtom a = .num k) : k < 10 ^ 9 := by
  cases a with
  | nm t =>
    obtain ⟨y, rfl⟩ := h t rfl
    simp [opOfAtom] at hk
  | num v =>
    simp only [opOfAtom, Operand.num.injEq] at hk
    subst hk
    exact hok

/-- the sign of a later part of a sum -/
def signOf : Sym → Sign
  | .mi => .minus
  | _ => .plus

theorem signS_signOf {s : Sym} (h : s = .pl ∨ s = .mi) : signS (signOf s) = s := by
  rcases h with rfl | rfl <;> rfl

/-- the head of a shown line is slot 0's plain name -/
theorem head_pn {ln : List Sym} {t0 : Sym} (hs : Shows w ln) (h0 : ln[0]? = some t0) {x : Nm}
    (hx : nameOfM w 0 = some x) : t0 = .pn x := by
  obtain ⟨k, _, hst, hw⟩ := nameOf_some_zero hx
  have hk := isStart_unique w hs.start hst
  have hl : 0 < ln.length := by
    cases ln with
    | nil => simp at h0
    | cons _ _ => simp
  have h1 := hs.at' 0 hl
  rw [Nat.sub_zero, hk, hw] at h1
  rw [List.getElem?_eq_getElem hl, ← h1] at h0
  exact (Option.some.inj h0).symm

theorem lineOk_of {L : Line Nm} (hnum : ∀ o ∈ lineOps L, ∀ k, o = .num k → k < 10 ^ 9) (h1 : lineV1 L < 10 ^ 9)
    (h2 : lineV2 L < 10 ^ 9) (hsum : lineForm L = .sum → 2 ≤ (lineOps L).length) (h13 : (lineOps L).length ≤ 13) :
    lineOk L = true := by
  unfold lineOk
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, List.all_eq_true]
  refine ⟨⟨⟨⟨fun o ho => ?_, h1⟩, h2⟩, ?_⟩, h13⟩
  · cases o with
    | name _ => rfl
    | num k => simpa using hnum _ ho k rfl
  · by_cases hs : lineForm L = .sum
    · right; exact hsum hs
    · left; simpa using hs

/-! ## The line a valid generalized line with names is -/

theorem held_given {t0 : Sym} {v : ℕ} {x : Nm} (ht : t0 = .pn x) (hv : v < 10 ^ 9) :
    symLine (.given x v) = (GenLine.given t0 v).syms ∧ lineOk (.given x v) = true := by
  subst ht
  refine ⟨by simp [symLine, GenLine.syms], lineOk_of (by simp [lineOps]) hv (by simp [lineV2]) (by simp [lineForm])
    (by simp [lineOps])⟩

theorem held_relN {t0 s : Sym} {v : ℕ} {x : Nm} (ht : t0 = .pn x) (hs : s = .lt ∨ s = .gt) (hv : v < 10 ^ 9) :
    ∃ L, symLine L = (GenLine.relN t0 s v).syms ∧ lineOk L = true := by
  subst ht
  have hnum : ∀ o ∈ [Operand.num (Name := Nm) v], ∀ k, o = .num k → k < 10 ^ 9 := by
    intro o ho k hk
    simp only [List.mem_singleton] at ho
    rw [ho] at hk
    cases hk
    exact hv
  rcases hs with rfl | rfl
  · exact ⟨.less x (.num v), by simp [symLine, GenLine.syms, opSym],
      lineOk_of hnum (by simp [lineV1]) (by simp [lineV2]) (by simp [lineForm]) (by simp [lineOps])⟩
  · exact ⟨.greater x (.num v), by simp [symLine, GenLine.syms, opSym],
      lineOk_of hnum (by simp [lineV1]) (by simp [lineV2]) (by simp [lineForm]) (by simp [lineOps])⟩

theorem held_relT {t0 s : Sym} {x y : Nm} (ht : t0 = .pn x) (hs : s = .eq ∨ s = .lt ∨ s = .gt) :
    ∃ L, symLine L = (GenLine.relT t0 s (.sn y)).syms ∧ lineOk L = true := by
  subst ht
  have hnum : ∀ o ∈ [Operand.name (Name := Nm) y], ∀ k, o = .num k → k < 10 ^ 9 := by
    intro o ho k hk
    simp only [List.mem_singleton] at ho
    rw [ho] at hk
    cases hk
  rcases hs with rfl | rfl | rfl
  · exact ⟨.equal x y, by simp [symLine, GenLine.syms],
      lineOk_of (by simp [lineOps]) (by simp [lineV1]) (by simp [lineV2]) (by simp [lineForm]) (by simp [lineOps])⟩
  · exact ⟨.less x (.name y), by simp [symLine, GenLine.syms, opSym],
      lineOk_of hnum (by simp [lineV1]) (by simp [lineV2]) (by simp [lineForm]) (by simp [lineOps])⟩
  · exact ⟨.greater x (.name y), by simp [symLine, GenLine.syms, opSym],
      lineOk_of hnum (by simp [lineV1]) (by simp [lineV2]) (by simp [lineForm]) (by simp [lineOps])⟩

theorem held_op {parts : List Part} {tl : List Sym} {x : Nm} (ho : OpOK (.pn x) parts tl) (hk : opKind parts tl)
    (hna : ∀ i (hi : i < parts.length), NameAtom parts[i].2) :
    ∃ L, symLine L = opLine (.pn x) parts tl ∧ lineOk L = true := by
  have h2 := ho.two
  have hm := m_le ho
  obtain ⟨p0, rest, rfl⟩ : ∃ p0 rest, parts = p0 :: rest := by
    cases parts with
    | nil => simp at h2
    | cons p0 rest => exact ⟨p0, rest, rfl⟩
  have hp0 : p0.1 = .eq := ho.first
  have ha0 := atomOf_opOfAtom p0.2 (hna 0 (by simp))
  have hok0 := ho.atoms 0 (by simp)
  have hnum0 : ∀ k, opOfAtom p0.2 = .num k → k < 10 ^ 9 := opOfAtom_num hok0 (hna 0 (by simp))
  obtain ⟨p0s, p0a⟩ := p0
  simp only at hp0 ha0 hnum0
  subst hp0
  rcases hk with ⟨hl, hsg, v, hv, htl⟩ | ⟨hl, hsg, q, r, hq, hr, htl⟩ | ⟨hsg, v, hv, htl⟩
  · -- product or exact division
    obtain ⟨p1, rfl⟩ : ∃ p1, rest = [p1] := by
      cases rest with
      | nil => simp at hl
      | cons p1 rest' => cases rest' with
        | nil => exact ⟨p1, rfl⟩
        | cons _ _ => simp at hl
    have ha1 := atomOf_opOfAtom p1.2 (hna 1 (by simp))
    have hnum1 : ∀ k, opOfAtom p1.2 = .num k → k < 10 ^ 9 := opOfAtom_num (ho.atoms 1 (by simp)) (hna 1 (by simp))
    obtain ⟨p1s, p1a⟩ := p1
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hsg ha1 hnum1
    subst htl
    have hnum : ∀ o ∈ [opOfAtom p0a, opOfAtom p1a], ∀ k, o = .num k → k < 10 ^ 9 := by
      intro o ho' k hk'
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at ho'
      rcases ho' with rfl | rfl
      · exact hnum0 k hk'
      · exact hnum1 k hk'
    rcases hsg with rfl | rfl
    · refine ⟨.product x (opOfAtom p0a) (opOfAtom p1a) v, ?_,
        lineOk_of hnum hv (by simp [lineV2]) (by simp [lineForm]) (by simp [lineOps])⟩
      rw [symLine_op (.product x (opOfAtom p0a) (opOfAtom p1a) v) trivial]
      simp [opParts, opTail, lineX, ha0, ha1]
    · refine ⟨.exactDiv x (opOfAtom p0a) (opOfAtom p1a) v, ?_,
        lineOk_of hnum hv (by simp [lineV2]) (by simp [lineForm]) (by simp [lineOps])⟩
      rw [symLine_op (.exactDiv x (opOfAtom p0a) (opOfAtom p1a) v) trivial]
      simp [opParts, opTail, lineX, ha0, ha1]
  · -- // or %
    obtain ⟨p1, rfl⟩ : ∃ p1, rest = [p1] := by
      cases rest with
      | nil => simp at hl
      | cons p1 rest' => cases rest' with
        | nil => exact ⟨p1, rfl⟩
        | cons _ _ => simp at hl
    have ha1 := atomOf_opOfAtom p1.2 (hna 1 (by simp))
    have hnum1 : ∀ k, opOfAtom p1.2 = .num k → k < 10 ^ 9 := opOfAtom_num (ho.atoms 1 (by simp)) (hna 1 (by simp))
    obtain ⟨p1s, p1a⟩ := p1
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hsg ha1 hnum1
    subst htl
    have hnum : ∀ o ∈ [opOfAtom p0a, opOfAtom p1a], ∀ k, o = .num k → k < 10 ^ 9 := by
      intro o ho' k hk'
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at ho'
      rcases ho' with rfl | rfl
      · exact hnum0 k hk'
      · exact hnum1 k hk'
    rcases hsg with rfl | rfl
    · refine ⟨.divRem x (opOfAtom p0a) (opOfAtom p1a) q r, ?_,
        lineOk_of hnum hq hr (by simp [lineForm]) (by simp [lineOps])⟩
      rw [symLine_op (.divRem x (opOfAtom p0a) (opOfAtom p1a) q r) trivial]
      simp [opParts, opTail, lineX, ha0, ha1]
    · refine ⟨.remDiv x (opOfAtom p0a) (opOfAtom p1a) q r, ?_,
        lineOk_of hnum hq hr (by simp [lineForm]) (by simp [lineOps])⟩
      rw [symLine_op (.remDiv x (opOfAtom p0a) (opOfAtom p1a) q r) trivial]
      simp [opParts, opTail, lineX, ha0, ha1]
  · -- sum
    subst htl
    let more : List (Sign × Operand Nm) := rest.map (fun pa => (signOf pa.1, opOfAtom pa.2))
    have hrest : more.map (fun sq => (signS sq.1, atomOf sq.2)) = rest := by
      apply List.ext_getElem
      · simp [more]
      · intro i h1 h2
        simp only [more, List.getElem_map]
        have hs := hsg (i + 1) (by simp; omega) (by omega)
        have hn := hna (i + 1) (by simp; omega)
        simp only [List.getElem_cons_succ] at hs hn
        rw [signS_signOf hs, atomOf_opOfAtom _ hn]
    have hnum : ∀ o ∈ lineOps (.sum x (opOfAtom p0a) more v), ∀ k, o = .num k → k < 10 ^ 9 := by
      intro o ho' k hk'
      simp only [lineOps, List.mem_cons, List.mem_map] at ho'
      rcases ho' with rfl | ⟨sq, hsq, rfl⟩
      · exact hnum0 k hk'
      · simp only [more, List.mem_map] at hsq
        obtain ⟨pa, hpa, rfl⟩ := hsq
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hpa
        exact opOfAtom_num (ho.atoms (i + 1) (by simp; omega)) (hna (i + 1) (by simp; omega)) k hk'
    refine ⟨.sum x (opOfAtom p0a) more v, ?_, lineOk_of hnum hv (by simp [lineV2]) (fun _ => ?_) ?_⟩
    · rw [symLine_op (.sum x (opOfAtom p0a) more v) trivial]
      simp only [opParts, opTail, lineX, ha0, hrest]
    · simp [lineOps, more]; simp at h2; omega
    · simp [lineOps, more]; simp at hm; omega

/-! ## Soundness -/

/-- **soundness with names**: WS, slot 0's plain name and a spaced name in every slot whose place holds a token outside the
skeleton give a line the interface holds, shown in the window -/
theorem sound (hf : formsP w) (hnb : noBP w) {x : Nm} (h0 : nameOfM w 0 = some x)
    (hn : ∀ s, 1 ≤ s → s ≤ 13 → hasP w s → ∃ y, nameOfM w s = some y) :
    ∃ L, lineOk L = true ∧ Shows w (symLine L) := by
  obtain ⟨k, hk, hk31, g, hg, hseg⟩ := lex hf hnb
  have hsh : Shows w g.syms := hseg ▸ shows_segE hk hk31
  cases g with
  | given t0 v =>
    have ht := head_pn hsh rfl h0
    obtain ⟨hL, hok⟩ := held_given ht hg.2
    exact ⟨_, hok, hL ▸ hsh⟩
  | relN t0 s v =>
    have ht := head_pn hsh rfl h0
    obtain ⟨L, hL, hok⟩ := held_relN ht hg.2.1 hg.2.2
    exact ⟨L, hok, hL ▸ hsh⟩
  | relT t0 s t =>
    have ht := head_pn hsh rfl h0
    have hsh' : Shows w [t0, s, t] := hsh
    have htk := hg.2.2
    have hz := st_opmN hsh' htk
    have ho := st_opnd hsh' htk
    obtain ⟨hw1, _, _⟩ := st_facts hsh'
    have hd1 : dist6P w 1 1 := (dist6P_one hz ho 1 1 le_rfl (by norm_num) le_rfl).2 ⟨rfl, rfl⟩
    have hhas : hasP w 1 := ⟨1, mem_Icc.2 ⟨le_rfl, by norm_num⟩, hd1, by rw [hw1]; exact htk⟩
    obtain ⟨y, hy⟩ := hn 1 le_rfl (by norm_num) hhas
    obtain ⟨p, hp, hdp, hwp⟩ := nameOf_some_pos le_rfl (by norm_num) hy
    have hp1 := dist6P_unique w (mem_Icc.1 hp).1 le_rfl hdp hd1
    subst hp1
    rw [hw1] at hwp
    subst hwp
    obtain ⟨L, hL, hok⟩ := held_relT (y := y) ht hg.2.1
    exact ⟨L, hok, hL ▸ hsh⟩
  | op t0 parts tl =>
    obtain ⟨ho, hkd⟩ := hg
    have hsh' : Shows w (opLine t0 parts tl) := hsh
    have ht := head_pn hsh rfl h0
    subst ht
    have hm := m_le ho
    have hna : ∀ i (hi : i < parts.length), NameAtom parts[i].2 := by
      intro i hi t hat
      have hhas : hasP w (i + 1) := (hasP_iff ho hsh' (i + 1) (by omega) (by omega)).2 ⟨by simpa using hi, t, by simpa using hat⟩
      obtain ⟨y, hy⟩ := hn (i + 1) (by omega) (by omega) hhas
      obtain ⟨p, hp, hdp, hwp⟩ := nameOf_some_pos (by omega) (by omega) hy
      obtain ⟨_, hpe⟩ := (dist6P_iff ho hsh' (i + 1) p (by omega) (by omega) (mem_Icc.1 hp).1).1 hdp
      simp only [Nat.add_sub_cancel] at hpe
      subst hpe
      have hat' := atom_at hsh' i hi 0 (by rw [hat]; simp [GAtom.syms])
      rw [show Qp parts tl i - 1 - 0 = Pp parts tl i by rw [atom_len_nm (tl := tl) _ hi t hat]; omega, hwp] at hat'
      simp only [hat, GAtom.syms, List.getElem_cons_zero] at hat'
      exact ⟨y, hat'.symm⟩
    obtain ⟨L, hL, hok⟩ := held_op ho hkd hna
    exact ⟨L, hok, hL ▸ hsh'⟩

/-- **the WF clause of a line the interface does not hold** -/
theorem wfClause (hno : ∀ L, lineOk L = true → ¬ Shows w (symLine L)) :
    Mrow w 9 cWF = 0 ∨ Mrow w 9 (cName 0) = 0 ∨
      ∃ s : Fin 14, 1 ≤ s.val ∧ Mrow w 9 (cHas s) ≠ 0 ∧ Mrow w 9 (cName s) = 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨hwf, hn0, hall⟩ := hc
  rw [mrow9_wf, ws_eq] at hwf
  have hws : formsP w ∧ noBP w := by
    by_contra h'; rw [bI_neg h'] at hwf; exact hwf rfl
  rw [mrow9_name] at hn0
  obtain ⟨x, hx⟩ := nameM_ne hn0
  have hx' : nameOfM w 0 = some x := hx
  have hn : ∀ s, 1 ≤ s → s ≤ 13 → hasP w s → ∃ y, nameOfM w s = some y := by
    intro s hs1 hs13 hh
    have h1 := hall ⟨s, by omega⟩ hs1
    rw [mrow9_has w ⟨s, by omega⟩ hs1, hasF_eq w s hs1 hs13, bI_pos hh, mrow9_name] at h1
    exact nameM_ne (h1 (by norm_num))
  obtain ⟨L, hok, hsh⟩ := sound hws.1 hws.2 hx' hn
  exact hno L hok hsh

end TM.Parse.Sem
