/-
TM.Parse.Sem.OpForm7: a window that shows a valid operation line: no bad neighbour; the counts of the body's signs; E1 or E2;
the form flag of the line; DF; V1 and V2 (lemma P, part P5).
-/
import TM.Parse.Sem.OpForm6

namespace TM.Parse.Sem

open Finset TM.System1

variable {w : ℕ → Sym} {t0 : Sym} {parts : List Part} {tl : List Sym}

theorem line_num_atom (i : ℕ) (hi : i < parts.length) (v : ℕ) (hv : parts[i].2 = .num v) :
    opLine t0 parts tl = (t0 :: (parts.take i).flatMap partS ++ [parts[i].1]) ++ (Sym.sp :: decS v) ++
      ((parts.drop (i + 1)).flatMap partS ++ tl) := by
  rw [opLine_split t0 parts tl i hi]
  simp [partS, hv, GAtom.syms, valS]

/-- every digit of the body lies in a digit run -/
theorem op_runs (ho : OpOK t0 parts tl) (hs : Shows w (opLine t0 parts tl)) (p : ℕ) (h1 : 1 ≤ p)
    (h2 : p + 2 ≤ (opLine t0 parts tl).length) (hd : (w p).isDig = true) : ∃ lo hi, lo ≤ p ∧ p ≤ hi ∧ DigRun w lo hi := by
  have hm : 0 < parts.length := by have := ho.two; omega
  rw [ho.k_eq] at h2
  rcases cover (parts := parts) (tl := tl) hm p h1 (by omega) with ht | ⟨i, hi, hP, hQ, _⟩
  · rcases ho.tail with ⟨v, hv, rfl⟩ | ⟨q, r, hq, hr, rfl⟩
    · have hrun := val_run hs (t0 :: (parts.flatMap partS ++ [Sym.eq])) [] v hv (by simp [opLine, valS]) (Or.inl rfl)
      simp only [List.length_nil, zero_add] at hrun
      have hl : (Sym.eq :: valS v).length = (decS v).length + 2 := by simp [valS]
      rw [hl] at ht
      refine ⟨1, (decS v).length, h1, ?_, hrun⟩
      by_contra hc
      obtain ⟨_, hsp, heq⟩ := tail1_facts hs
      by_cases hp : p = (decS v).length + 1
      · rw [hp, hsp] at hd; simp [Sym.isDig] at hd
      · rw [show p = (decS v).length + 2 by omega, heq] at hd; simp [Sym.isDig] at hd
    · obtain ⟨hd1, hsp1, hcm, hd2, hsp2, heq⟩ := tail2_facts hs
      have hl : ([Sym.eq] ++ valS q ++ [Sym.cm] ++ valS r).length = (decS r).length + (decS q).length + 4 := by
        simp [valS]; omega
      rw [hl] at ht
      by_cases hpr : p ≤ (decS r).length
      · have hrun := val_run hs (t0 :: (parts.flatMap partS ++ (Sym.eq :: Sym.sp :: decS q ++ [Sym.cm]))) [] r hr
          (by simp [opLine, valS]) (Or.inl rfl)
        simp only [List.length_nil, zero_add] at hrun
        exact ⟨1, (decS r).length, h1, hpr, hrun⟩
      · have hpa : p ≠ (decS r).length + 1 := fun h => by rw [h, hsp1] at hd; simp [Sym.isDig] at hd
        have hpb : p ≠ (decS r).length + 2 := fun h => by rw [h, hcm] at hd; simp [Sym.isDig] at hd
        have hpd : p ≠ (decS r).length + (decS q).length + 3 := fun h => by rw [h, hsp2] at hd; simp [Sym.isDig] at hd
        have hpe : p ≠ (decS r).length + (decS q).length + 4 := fun h => by rw [h, heq] at hd; simp [Sym.isDig] at hd
        have hbel : (w (Sym.cm :: Sym.sp :: decS r).length).isDig = false := by
          rw [show (Sym.cm :: Sym.sp :: decS r).length = (decS r).length + 2 by simp, hcm]
          rfl
        have hrun := val_run hs (t0 :: (parts.flatMap partS ++ [Sym.eq])) (Sym.cm :: Sym.sp :: decS r) q hq
          (by simp [opLine, valS]) (Or.inr hbel)
        simp only [List.length_cons] at hrun
        exact ⟨(decS r).length + 1 + 1 + 1, (decS r).length + 1 + 1 + (decS q).length, by omega, by omega, hrun⟩
  · cases ha : parts[i].2 with
    | nm t =>
      exfalso
      by_cases hq : p = Qp parts tl i
      · rw [hq, sign_at hs i hi] at hd
        rw [(sg_not_dig (sign_sg ho i hi)).1] at hd; simp at hd
      · have hl := atom_len_nm (tl := tl) i hi t ha
        have hm' := atom_mem hs i hi p hP (by omega)
        rw [ha] at hm'
        simp [GAtom.syms] at hm'
        have hok := ho.atoms i hi
        rw [ha] at hok
        rw [hm'] at hd
        have : t.isSk = true := (Sym.isSk_iff _).2 (Or.inl hd)
        unfold GAtom.ok at hok; rw [hok] at this; simp at this
    | num v =>
      have hok := ho.atoms i hi
      rw [ha] at hok
      have hl := atom_len_num (tl := tl) i hi v ha
      have hbel : (w (postP parts tl i)).isDig = false := by
        have := below_not_dig ho hs i hi
        rwa [show Pp parts tl i - 1 = postP parts tl i by unfold Pp; omega] at this
      have hrun := val_run hs _ _ v hok (line_num_atom i hi v ha) (Or.inr hbel)
      have hpost : ((parts.drop (i + 1)).flatMap partS ++ tl).length = postP parts tl i := rfl
      rw [hpost] at hrun
      have e1 : Pp parts tl i = postP parts tl i + 1 := rfl
      refine ⟨postP parts tl i + 1, postP parts tl i + (decS v).length, ?_, ?_, hrun⟩
      · omega
      · by_contra hc
        have hp1 : p = Qp parts tl i ∨ p = Qp parts tl i - 1 := by omega
        rcases hp1 with h | h
        · rw [h, sign_at hs i hi, (sg_not_dig (sign_sg ho i hi)).1] at hd; simp at hd
        · rw [h, atom_sp hs i hi v ha] at hd; simp [Sym.isDig] at hd

theorem op_noBP (ho : OpOK t0 parts tl) (hs : Shows w (opLine t0 parts tl)) : noBP w := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := bp16_zero hs (op_good ho hs)
  obtain ⟨h7, h8⟩ := bp78_zero hs (op_runs ho hs)
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

/-! ## The counts of the body's signs -/

theorem atom_ndId (a : GAtom) (ha : a.ok) : ∀ s ∈ a.syms, s.ndId = none ∨ s.ndId = some 0 := by
  intro s hs
  cases a with
  | nm t =>
    simp [GAtom.syms] at hs
    subst hs
    left
    unfold GAtom.ok at ha
    cases h : s <;> simp_all [Sym.ndId, Sym.code, Sym.isSk]
  | num v =>
    simp only [GAtom.syms, valS, List.mem_cons] at hs
    rcases hs with rfl | hs
    · right; rfl
    · left
      have := mem_decS hs
      cases h : s <;> simp_all [Sym.ndId, Sym.code, Sym.isDig]

theorem countP_atom_id (a : GAtom) (ha : a.ok) (i : ℕ) (hi : 1 ≤ i) :
    a.syms.countP (fun s => decide (s.ndId = some i)) = 0 := by
  rw [List.countP_eq_zero]
  intro s hs
  rcases atom_ndId a ha s hs with h | h <;> simp [h] <;> omega

theorem countP_parts (ps : List Part) (hok : ∀ pa ∈ ps, pa.2.ok) (P : Sym → Bool)
    (hP : ∀ pa ∈ ps, (pa.2.syms).countP P = 0) : (ps.flatMap partS).countP P = (ps.map Prod.fst).countP P := by
  induction ps with
  | nil => rfl
  | cons pa ps ih =>
    rw [List.flatMap_cons, List.countP_append, List.map_cons, List.countP_cons,
      ih (fun q hq => hok q (List.mem_cons_of_mem _ hq)) (fun q hq => hP q (List.mem_cons_of_mem _ hq))]
    unfold partS
    rw [List.countP_cons, hP pa (List.mem_cons_self ..)]
    simp
    omega

theorem decS_countP (v : ℕ) (P : Sym → Bool) (hP : ∀ d : Fin 10, P (.dig d) = false) : (decS v).countP P = 0 := by
  rw [List.countP_eq_zero]
  intro s hs
  unfold decS at hs
  rw [List.mem_map] at hs
  obtain ⟨d, _, rfl⟩ := hs
  simp [hP d]

theorem later_ok (ho : OpOK t0 parts tl) : ∀ pa ∈ parts.drop 1, pa.2.ok := by
  intro pa hpa
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem hpa
  simp only [List.getElem_drop, List.length_drop] at he hi
  rw [← he]
  exact ho.atoms (1 + i) (by omega)

theorem later_ops (ho : OpOK t0 parts tl) : ∀ s ∈ (parts.drop 1).map Prod.fst, s.isOp = true := by
  intro s hs
  rw [List.mem_map] at hs
  obtain ⟨pa, hpa, rfl⟩ := hs
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem hpa
  simp only [List.getElem_drop, List.length_drop] at he hi
  rw [← he]
  exact ho.ops (1 + i) (by omega) (by omega)

/-- the count of the body's signs of non-digit class i >= 1: the later parts' signs and the tail's -/
theorem cntN_op (ho : OpOK t0 parts tl) (hs : Shows w (opLine t0 parts tl)) (i : ℕ) (hi : 1 ≤ i) :
    cntN w i = ((parts.drop 1).map Prod.fst).countP (fun s => decide (s.ndId = some i)) +
      tl.countP (fun s => decide (s.ndId = some i)) := by
  rw [cntN_eq ho hs]
  unfold bodyL
  have h0 : 0 < parts.length := by have := ho.two; omega
  rw [getD_eq 0 h0, List.countP_append, List.countP_append, countP_atom_id _ (ho.atoms 0 h0) i hi,
    countP_parts _ (later_ok ho) _ (fun pa hpa => countP_atom_id _ (later_ok ho pa hpa) i hi)]
  omega

theorem decS_no_op (v : ℕ) : (decS v).countP (fun s => decide (s.isOp = true)) = 0 :=
  decS_countP v (fun s => decide (s.isOp = true)) (fun d => by simp [Sym.isOp])

theorem decS_no_id (v i : ℕ) : (decS v).countP (fun s => decide (s.ndId = some i)) = 0 :=
  decS_countP v (fun s => decide (s.ndId = some i)) (fun d => by simp [Sym.ndId, Sym.code])

theorem opmN_op (ho : OpOK t0 parts tl) (hs : Shows w (opLine t0 parts tl)) : opmN w = parts.length - 1 := by
  rw [opmN_eq ho hs]
  unfold bodyL
  have h0 : 0 < parts.length := by have := ho.two; omega
  rw [getD_eq 0 h0, List.countP_append, List.countP_append, countP_op_atom _ (ho.atoms 0 h0),
    countP_parts _ (later_ok ho) _ (fun pa hpa => countP_op_atom _ (later_ok ho pa hpa))]
  have hops : ((parts.drop 1).map Prod.fst).countP (fun s => decide (s.isOp = true)) = parts.length - 1 := by
    rw [List.countP_eq_length.2 (fun s hs => by simp [later_ops ho s hs])]
    simp
  have htl : tl.countP (fun s => decide (s.isOp = true)) = 0 := by
    rcases ho.tail with ⟨v, _, rfl⟩ | ⟨q, r, _, _, rfl⟩
    · simp only [valS, List.countP_cons, decS_no_op v]
      simp [Sym.isOp]
    · simp only [valS, List.countP_append, List.countP_cons, List.countP_nil, decS_no_op q, decS_no_op r]
      simp [Sym.isOp]
  omega

/-- the tail's count of class i -/
theorem tail_id_one (v i : ℕ) (hi : 1 ≤ i) :
    (Sym.eq :: valS v).countP (fun s => decide (s.ndId = some i)) = if i = 1 then 1 else 0 := by
  simp only [valS, List.countP_cons, decS_no_id v i]
  by_cases h : i = 1
  · subst h; simp [Sym.ndId, Sym.code]
  · simp [Sym.ndId, Sym.code, h]
    omega

theorem tail_id_two (q r i : ℕ) (hi : 1 ≤ i) :
    ([Sym.eq] ++ valS q ++ [Sym.cm] ++ valS r).countP (fun s => decide (s.ndId = some i)) =
      (if i = 1 then 1 else 0) + (if i = 10 then 1 else 0) := by
  simp only [valS, List.countP_append, List.countP_cons, List.countP_nil, decS_no_id q i, decS_no_id r i]
  by_cases h1 : i = 1
  · subst h1; simp [Sym.ndId, Sym.code]
  · by_cases h10 : i = 10
    · subst h10; simp [Sym.ndId, Sym.code]
    · simp [Sym.ndId, Sym.code, h1, h10]
      omega

end TM.Parse.Sem
