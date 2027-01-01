/-
TM.Parse.Sem.EncS: `Sem w L` for the three-token and value lines (lemma P, part P5): given (x = v), the relations with a value
(x < v, x > v) and with a name (x < y, x > y, x = y), for a window that shows the line.
-/
import TM.Parse.Sem.Enc1
import TM.Parse.Sem.Alpha

namespace TM.Parse.Sem

open Finset TM TM.System1 TM.Parse

variable {w : ℕ → Sym}

theorem not_formOf {f0 : Form} (h : formOf w f0) (f : Form) (hf : f0 ≠ f) : ¬ formOf w f := by
  intro h'
  have h1 : formVal w f0.idx = 1 := by rw [formVal_eq]; exact bI_pos h
  have h2 : formVal w f.idx = 1 := by rw [formVal_eq]; exact bI_pos h'
  have := formVal_excl w f0 f hf
  omega

theorem start_of_shows {ln : List Sym} {t : Sym} (hs : Shows w ln) (h0 : ln[0]? = some t) :
    ∃ k ∈ Icc 1 31, isStart w k ∧ w k = t := by
  have hl : 0 < ln.length := by
    cases ln with
    | nil => simp at h0
    | cons _ _ => simp
  refine ⟨ln.length, mem_Icc.2 ⟨hl, hs.len⟩, hs.start, ?_⟩
  have := hs.at' 0 hl
  rw [Nat.sub_zero] at this
  rw [this]
  rw [List.getElem?_eq_getElem hl] at h0
  exact Option.some.inj h0

theorem noPlace_of (ho : ∀ p, 1 ≤ p → ¬ opnd w p) (s : ℕ) : ¬ usedP w s := by
  rintro ⟨p, hp, hd⟩
  exact dist6P_none ho s p (mem_Icc.1 hp).1 hd

theorem minus_false_of (hsum : ¬ fSumP w) (s : ℕ) : ¬ minusP w s := by
  rintro ⟨q, _, hs, _⟩
  exact hsum hs

theorem lineOps_slot (L : Line Nm) (s : Fin 14) (hs : 1 ≤ s.val) : lineSlot L s = (lineOps L)[s.val - 1]? := by
  simp [lineSlot, show s.val ≠ 0 by omega]

/-- the value slot of a relation: place 1, the digits of the value -/
theorem rel_valP {t0 s : Sym} {v : ℕ} (hs : Shows w (t0 :: s :: valS v)) (hv : v < 10 ^ 9) (hz : opmN w = 0)
    (ho : ∀ p, 1 ≤ p → (opnd w p ↔ p = 1)) (j b : ℕ) : valP w 1 j b ↔ (v / 10 ^ j % 10).testBit b = true := by
  unfold valP
  obtain ⟨hd, hsp, _, _⟩ := sv_facts hs
  constructor
  · rintro ⟨e, he, _, hde, hdg, hbit⟩
    have he1 : e = 1 := ((dist6P_one hz ho 1 e le_rfl (by norm_num) (mem_Icc.1 he).1).1 hde).2
    subst he1
    by_cases hj : j < (decS v).length
    · rw [show 1 + j = j + 1 by omega, sv_digit hs j hj] at hbit
      simp only [Sym.bitOf, Sym.code] at hbit
      rw [decimal_get v j (by rw [decS_length] at hj; exact hj)] at hbit
      exact hbit
    · have := hdg ((decS v).length + 1) (mem_Icc.2 ⟨by omega, by omega⟩)
      rw [hsp] at this
      simp [Sym.isDig] at this
  · intro hbit
    have hj : j < (decS v).length := by
      by_contra hj
      rw [decS_length] at hj
      rw [decimal_small v j (by omega)] at hbit
      simp at hbit
    have hd9 := decimal_length_le v hv
    rw [← decS_length] at hd9
    refine ⟨1, mem_Icc.2 ⟨le_rfl, by norm_num⟩, ⟨Or.inl ⟨rfl, rfl⟩, by omega, by omega⟩,
      (dist6P_one hz ho 1 1 le_rfl (by norm_num) le_rfl).2 ⟨rfl, rfl⟩, fun q hq => ?_, ?_⟩
    · have hq' := mem_Icc.1 hq
      exact hd q (by omega) (by omega)
    · rw [show 1 + j = j + 1 by omega, sv_digit hs j hj]
      simp only [Sym.bitOf, Sym.code]
      rw [decimal_get v j (by rw [decS_length] at hj; exact hj)]
      exact hbit

theorem bcd_zero (j b : ℕ) : ((0 : ℕ) / 10 ^ j % 10).testBit b = false := by simp

/-! ## given -/

theorem sem_given {x : Nm} {v : ℕ} (hs : Shows w (symLine (.given x v))) (hok : lineOk (.given x v) = true) :
    Sem w (.given x v) := by
  have hs' : Shows w (Sym.pn x :: .eq :: valS v) := by simpa [symLine] using hs
  have hv : v < 10 ^ 9 := by
    unfold lineOk at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    exact hok.1.1.1.2
  have hform : formOf w .given := sv_formN hs' hv 1 rfl
  have hno := sv_opnd_given hs'
  have hnlt : ¬ (fLtP w ∨ fGtP w) := by
    rintro (h | h)
    · exact not_formOf hform .lt (by simp [lineForm]) h
    · exact not_formOf hform .gt (by simp [lineForm]) h
  refine ⟨⟨Or.inl hform, sv_noBP hs' rfl hv⟩, hform, start_of_shows hs' rfl, fun s hs1 => ?_, fun s hs2 => ?_,
    fun j b => ?_, fun j b => ?_, ?_, fun j b => ?_⟩
  · unfold SlotOK
    rw [lineOps_slot _ s hs1]
    simp only [lineOps, List.getElem?_nil]
    exact noPlace_of (fun p hp => hno p hp) s.val
  · simp only [lineMinus, Bool.false_eq_true, iff_false]
    exact minus_false_of (not_formOf hform .sum (by simp [lineForm])) s.val
  · exact sv_v1_given hs' j b
  · simp only [lineV2, bcd_zero, Bool.false_eq_true, iff_false]
    rintro ⟨_, h | h⟩
    · exact not_formOf hform .quot (by simp [lineForm]) h
    · exact not_formOf hform .rem (by simp [lineForm]) h
  · simp only [lineDefines, Option.isSome_some, iff_true]
    exact given_df hs'
  · simp only [lineDefines, Option.isSome_some, true_and, lineV1]
    rw [← sv_v1_given hs' j b]
    constructor
    · rintro ⟨h1, _⟩; exact ⟨h1, hnlt⟩
    · rintro ⟨h1, _⟩; exact ⟨h1, given_df hs'⟩

/-! ## relations with a value -/

theorem sem_rel_num {x : Nm} {v : ℕ} {L : Line Nm} {s : Sym}
    (hL : (L = .less x (.num v) ∧ s = .lt) ∨ (L = .greater x (.num v) ∧ s = .gt))
    (hs : Shows w (Sym.pn x :: s :: valS v)) (hv : v < 10 ^ 9) : Sem w L := by
  have hsg : s.isSg = true := by rcases hL with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  have hsop : s.isOp = false := by rcases hL with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  have hsr : s = .lt ∨ s = .gt := by rcases hL with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
  have hz := sv_opmN hs hsop
  have ho := sv_opnd_rel hs hv hsr
  have hform : formOf w (lineForm L) := by
    rcases hL with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl (sv_formN hs hv 8 rfl)
    · exact Or.inl (sv_formN hs hv 9 rfl)
  have hfirst := sv_firstSign hs
  have hne : s ≠ .eq := by rcases hsr with rfl | rfl <;> simp
  have hndf : ¬ dfP w := not_df_of_first hfirst hne
  have hlg : fLtP w ∨ fGtP w := by
    rcases hL with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl hform
    · exact Or.inr hform
  have hnq : ¬ (fQuotP w ∨ fRemP w) := by
    rintro (h | h)
    · rcases hL with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact not_formOf hform .quot (by simp [lineForm]) h
      · exact not_formOf hform .quot (by simp [lineForm]) h
    · rcases hL with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact not_formOf hform .rem (by simp [lineForm]) h
      · exact not_formOf hform .rem (by simp [lineForm]) h
  have hns : ¬ fSumP w := by
    rcases hL with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact not_formOf hform .sum (by simp [lineForm])
    · exact not_formOf hform .sum (by simp [lineForm])
  have hX : lineX L = x := by rcases hL with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hops : lineOps L = [.num v] := by rcases hL with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hV1 : lineV1 L = 0 := by rcases hL with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hV2 : lineV2 L = 0 := by rcases hL with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hD : lineDefines L = none := by rcases hL with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hM : ∀ s' : Fin 14, lineMinus L s' = false := by
    intro s'; rcases hL with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  obtain ⟨hd, _, _, _⟩ := sv_facts hs
  refine ⟨⟨Or.inr (Or.inr ?_), sv_noBP hs hsg hv⟩, hform, ?_, fun s' hs1 => ?_, fun s' hs2 => ?_, fun j b => ?_,
    fun j b => ?_, ?_, fun j b => ?_⟩
  · rcases hL with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl hform
    · exact Or.inr (Or.inl hform)
  · rw [hX]; exact start_of_shows hs rfl
  · unfold SlotOK
    rw [lineOps_slot _ s' hs1, hops]
    by_cases h1 : s'.val = 1
    · rw [h1]
      simp only [Nat.sub_self, List.getElem?_cons_zero]
      refine ⟨1, mem_Icc.2 ⟨le_rfl, by norm_num⟩, (dist6P_one hz ho 1 1 le_rfl (by norm_num) le_rfl).2 ⟨rfl, rfl⟩,
        hd 1 le_rfl (by have := decS_length v ▸ decimal_length_pos v; omega), rel_valP hs hv hz ho⟩
    · rw [show s'.val - 1 = (s'.val - 2) + 1 by omega]
      simp only [List.getElem?_cons_succ, List.getElem?_nil]
      rintro ⟨p, hp, hdp⟩
      have := (dist6P_one hz ho s'.val p hs1 (by omega) (mem_Icc.1 hp).1).1 hdp
      omega
  · rw [hM s']; simp only [Bool.false_eq_true, iff_false]; exact minus_false_of hns s'.val
  · rw [hV1, bcd_zero]; simp only [Bool.false_eq_true, iff_false]; rintro ⟨_, h⟩; exact h hlg
  · rw [hV2, bcd_zero]; simp only [Bool.false_eq_true, iff_false]; rintro ⟨_, h⟩; exact hnq h
  · rw [hD]; simp only [Option.isSome_none, Bool.false_eq_true, iff_false]; exact hndf
  · rw [hD]; simp only [Option.isSome_none, Bool.false_eq_true, false_and, iff_false]; rintro ⟨_, h⟩; exact hndf h

/-! ## relations with a name -/

theorem sem_rel_name {x y : Nm} {L : Line Nm} {s : Sym}
    (hL : (L = .less x (.name y) ∧ s = .lt) ∨ (L = .greater x (.name y) ∧ s = .gt) ∨ (L = .equal x y ∧ s = .eq))
    (hs : Shows w [Sym.pn x, s, Sym.sn y]) : Sem w L := by
  have hsg : s.isSg = true := by rcases hL with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  have ht : (Sym.sn y).isSk = false := rfl
  have hz := st_opmN hs ht
  have ho := st_opnd hs ht
  have hform : formOf w (lineForm L) := by
    rcases hL with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr (st_form3 hs ht 8 rfl)
    · exact Or.inr (st_form3 hs ht 9 rfl)
    · exact st_form3 hs ht 1 rfl
  have hndf : ¬ dfP w := st_not_df hs
  have hnq : ¬ (fQuotP w ∨ fRemP w) := by
    rintro (h | h)
    · rcases hL with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact not_formOf hform .quot (by simp [lineForm]) h
      · exact not_formOf hform .quot (by simp [lineForm]) h
      · exact not_formOf hform .quot (by simp [lineForm]) h
    · rcases hL with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact not_formOf hform .rem (by simp [lineForm]) h
      · exact not_formOf hform .rem (by simp [lineForm]) h
      · exact not_formOf hform .rem (by simp [lineForm]) h
  have hns : ¬ fSumP w := by
    rcases hL with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact not_formOf hform .sum (by simp [lineForm])
    · exact not_formOf hform .sum (by simp [lineForm])
    · exact not_formOf hform .sum (by simp [lineForm])
  have hX : lineX L = x := by rcases hL with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hops : lineOps L = [.name y] := by rcases hL with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hV1 : lineV1 L = 0 := by rcases hL with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hV2 : lineV2 L = 0 := by rcases hL with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hD : lineDefines L = none := by rcases hL with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hM : ∀ s' : Fin 14, lineMinus L s' = false := by
    intro s'; rcases hL with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hv1 : ∀ j b, ¬ (v1L3P w j b ∧ ¬ (fLtP w ∨ fGtP w)) := by
    rintro j b ⟨h1, h2⟩
    rcases hL with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h2 (Or.inl hform)
    · exact h2 (Or.inr hform)
    · exact st_v1_eq hs ht j b h1
  obtain ⟨hw1, _, _⟩ := st_facts hs
  refine ⟨⟨?_, st_noBP hs hsg ht⟩, hform, ?_, fun s' hs1 => ?_, fun s' hs2 => ?_, fun j b => ?_,
    fun j b => ?_, ?_, fun j b => ?_⟩
  · rcases hL with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr (Or.inr (Or.inl hform))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hform)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr hform)))
  · rw [hX]; exact start_of_shows hs rfl
  · unfold SlotOK
    rw [lineOps_slot _ s' hs1, hops]
    by_cases h1 : s'.val = 1
    · rw [h1]
      simp only [Nat.sub_self, List.getElem?_cons_zero]
      exact ⟨1, mem_Icc.2 ⟨le_rfl, by norm_num⟩, (dist6P_one hz ho 1 1 le_rfl (by norm_num) le_rfl).2 ⟨rfl, rfl⟩, hw1⟩
    · rw [show s'.val - 1 = (s'.val - 2) + 1 by omega]
      simp only [List.getElem?_cons_succ, List.getElem?_nil]
      rintro ⟨p, hp, hdp⟩
      have := (dist6P_one hz ho s'.val p hs1 (by omega) (mem_Icc.1 hp).1).1 hdp
      omega
  · rw [hM s']; simp only [Bool.false_eq_true, iff_false]; exact minus_false_of hns s'.val
  · rw [hV1, bcd_zero]; simp only [Bool.false_eq_true, iff_false]; exact hv1 j b
  · rw [hV2, bcd_zero]; simp only [Bool.false_eq_true, iff_false]; rintro ⟨_, h⟩; exact hnq h
  · rw [hD]; simp only [Option.isSome_none, Bool.false_eq_true, iff_false]; exact hndf
  · rw [hD]; simp only [Option.isSome_none, Bool.false_eq_true, false_and, iff_false]; rintro ⟨_, h⟩; exact hndf h

end TM.Parse.Sem
