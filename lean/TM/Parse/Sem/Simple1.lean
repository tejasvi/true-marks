/-
TM.Parse.Sem.Simple1: the parse layers on a window that shows a line of one of the fixed shapes (lemma P, part P5):
* a given line t0 ␣= VALUE;
* a relation with a number, t0 ␣< VALUE or t0 ␣> VALUE;
* a relation with a name, t0 s t with s one of ␣= ␣< ␣> and t a token without a skeleton class.
This file: the general facts for a line t0 s X (s a sign) with X a VALUE or a single non-skeleton token.
-/
import TM.Parse.Sem.OpForm9

namespace TM.Parse.Sem

open Finset TM.System1

variable {w : ℕ → Sym}

/-- a value in any line shown by the window forms a digit run -/
theorem val_runG {ln : List Sym} (hs : Shows w ln) (pre post : List Sym) (v : ℕ) (hv : v < 10 ^ 9)
    (he : ln = pre ++ (Sym.sp :: decS v) ++ post) (hbelow : post.length = 0 ∨ (w post.length).isDig = false) :
    DigRun w (post.length + 1) (post.length + (decS v).length) := by
  have hd1 : 1 ≤ (decS v).length := by rw [decS_length]; exact decimal_length_pos v
  have hd9 : (decS v).length ≤ 9 := by rw [decS_length]; exact decimal_length_le v hv
  refine ⟨by omega, by omega, fun q h1 h2 => ?_, ?_, ?_, ?_⟩
  · have := hs.place (pre ++ [Sym.sp]) (decS v) post (by rw [he]; simp) q h1 h2
    exact mem_decS this
  · have := hs.chunk pre (Sym.sp :: decS v) post he 0 (by simp)
    rw [show post.length + (decS v).length + 1 = post.length + (Sym.sp :: decS v).length - 0 by
      simp only [List.length_cons]; omega]
    exact this
  · rcases hbelow with h | h
    · left; omega
    · right; simpa using h
  · intro h0
    have := hs.chunk (pre ++ [Sym.sp]) (decS v) post (by rw [he]; simp) 0 hd1
    rw [show post.length + (decS v).length - 0 = post.length + (decS v).length by omega, h0] at this
    rw [decS_get] at this
    have hz : (Alphabet.decimal v)[0]'(decimal_length_pos v) = 0 := by
      have := Sym.dig.inj this
      exact this.symm
    have := decimal_zero_len v hz
    rw [decS_length] at *
    omega

/-- the places of a line t0 s VALUE: the digits at 1..d, the space at d + 1, s at d + 2, t0 at d + 3 -/
theorem sv_facts {t0 s : Sym} {v : ℕ} (hs : Shows w (t0 :: s :: valS v)) :
    (∀ q, 1 ≤ q → q ≤ (decS v).length → (w q).isDig = true) ∧ w ((decS v).length + 1) = .sp ∧
      w ((decS v).length + 2) = s ∧ (t0 :: s :: valS v).length = (decS v).length + 3 := by
  refine ⟨fun q h1 h2 => ?_, ?_, ?_, by simp [valS]⟩
  · have := hs.place [t0, s, Sym.sp] (decS v) [] (by simp [valS]) q (by simp; omega) (by simp; omega)
    exact mem_decS this
  · exact hs.at1 [t0, s] (decS v) Sym.sp (by simp [valS])
  · have := hs.at1 [t0] (Sym.sp :: decS v) s (by simp [valS])
    rw [show (decS v).length + 2 = (Sym.sp :: decS v).length + 1 by simp]
    exact this

/-- the places of a line t0 s t: t at 1, s at 2, t0 at 3 -/
theorem st_facts {t0 s t : Sym} (hs : Shows w [t0, s, t]) : w 1 = t ∧ w 2 = s ∧ w 3 = t0 := by
  refine ⟨hs.at1 [t0, s] [] t (by simp), hs.at1 [t0] [t] s (by simp), hs.at1 [] [s, t] t0 (by simp)⟩

/-! ## No bad neighbour -/

theorem sv_chain (s : Sym) (hsg : s.isSg = true) (v : ℕ) : List.IsChain goodPair ((t0 :: s :: valS v).drop 1) := by
  simp only [List.drop_succ_cons, List.drop_zero]
  have := chain_val v
  unfold valS at this ⊢
  exact isChain_cons' (good_sign _ _ hsg (Or.inl rfl)) this

theorem st_chain (s t : Sym) (hsg : s.isSg = true) (ht : t.isSk = false) : List.IsChain goodPair (([t0, s, t] : List Sym).drop 1) := by
  simp only [List.drop_succ_cons, List.drop_zero]
  exact isChain_cons' (good_sign _ _ hsg (Or.inr ht)) (List.isChain_singleton _)

theorem sv_noBP {t0 s : Sym} {v : ℕ} (hs : Shows w (t0 :: s :: valS v)) (hsg : s.isSg = true) (hv : v < 10 ^ 9) :
    noBP w := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := bp16_zero hs (fun p hp1 hp2 => hs.pairs (sv_chain s hsg v) p hp1 hp2)
  obtain ⟨hd, hsp, hss, hl⟩ := sv_facts hs
  have hrun := val_runG hs [t0, s] [] v hv (by simp [valS]) (Or.inl rfl)
  simp only [List.length_nil, zero_add] at hrun
  obtain ⟨h7, h8⟩ := bp78_zero hs (fun p hp1 hp2 hdp => by
    refine ⟨1, (decS v).length, hp1, ?_, hrun⟩
    rw [hl] at hp2
    by_contra hc
    have : p = (decS v).length + 1 := by omega
    rw [this, hsp] at hdp; simp [Sym.isDig] at hdp)
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

theorem st_noBP {t0 s t : Sym} (hs : Shows w [t0, s, t]) (hsg : s.isSg = true) (ht : t.isSk = false) : noBP w := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := bp16_zero hs (fun p hp1 hp2 => hs.pairs (st_chain s t hsg ht) p hp1 hp2)
  obtain ⟨hw1, _, _⟩ := st_facts hs
  obtain ⟨h7, h8⟩ := bp78_zero hs (fun p hp1 hp2 hdp => by
    simp at hp2
    have : p = 1 := by omega
    subst this
    rw [hw1] at hdp
    have : t.isSk = true := (Sym.isSk_iff _).2 (Or.inl hdp)
    rw [ht] at this; simp at this)
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

/-! ## The operators, DIVR and the operand places of these lines -/

theorem sv_no_op {t0 s : Sym} {v : ℕ} (hs : Shows w (t0 :: s :: valS v)) (hsg : s.isOp = false) (p : ℕ) (hp : 1 ≤ p)
    (hp2 : p + 2 ≤ (t0 :: s :: valS v).length) : (w p).isOp = false := by
  obtain ⟨hd, hsp, _, hl⟩ := sv_facts hs
  rw [hl] at hp2
  by_cases h : p ≤ (decS v).length
  · have := hd p hp h; cases hh : w p <;> simp_all [Sym.isDig, Sym.isOp]
  · rw [show p = (decS v).length + 1 by omega, hsp]; rfl

theorem sv_opmN {t0 s : Sym} {v : ℕ} (hs : Shows w (t0 :: s :: valS v)) (hsg : s.isOp = false) : opmN w = 0 := by
  unfold opmN
  rw [Finset.card_eq_zero]
  apply Finset.eq_empty_of_forall_notMem
  intro q hq
  rw [Finset.mem_filter] at hq
  obtain ⟨hop, hb⟩ := hq.2
  rw [sv_no_op hs hsg q (mem_Icc.1 hq.1).1 ((hs.inBody_iff q).1 hb)] at hop
  simp at hop

theorem st_opmN {t0 s t : Sym} (hs : Shows w [t0, s, t]) (ht : t.isSk = false) : opmN w = 0 := by
  unfold opmN
  rw [Finset.card_eq_zero]
  apply Finset.eq_empty_of_forall_notMem
  intro q hq
  rw [Finset.mem_filter] at hq
  obtain ⟨hop, hb⟩ := hq.2
  have := (hs.inBody_iff q).1 hb
  simp at this
  have hq1 : q = 1 := by have := (mem_Icc.1 hq.1).1; omega
  subst hq1
  rw [(st_facts hs).1] at hop
  cases h : t <;> simp_all [Sym.isOp, Sym.isSk, Sym.code]

theorem opsL_zero (hz : opmN w = 0) (p : ℕ) : opsL w p = 0 := by
  unfold opsL
  unfold opmN at hz
  rw [Finset.card_eq_zero] at hz ⊢
  apply Finset.eq_empty_of_forall_notMem
  intro q hq
  rw [Finset.mem_filter] at hq
  have : q ∈ (Icc 1 31).filter (opmP w) := Finset.mem_filter.2 ⟨mem_Icc.2 ⟨by have := (mem_Icc.1 hq.1).1; omega,
    (mem_Icc.1 hq.1).2⟩, hq.2⟩
  rw [hz] at this
  simp at this

theorem sv_no_divr {t0 s : Sym} {v : ℕ} (hs : Shows w (t0 :: s :: valS v)) (hs' : s ≠ .cm) : ¬ divrEx w := by
  rintro ⟨c, hc, hdig, hsp, hcm⟩
  obtain ⟨hd, hsp', hss, hl⟩ := sv_facts hs
  have hc3 := (mem_Icc.1 hc).1
  have h1 : c - 1 = (decS v).length + 1 := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have := hd (c - 1) (by omega) (by omega)
      rw [hsp] at this; simp [Sym.isDig] at this
    · have := hdig ((decS v).length + 1) (mem_Icc.2 ⟨by omega, by omega⟩)
      rw [hsp'] at this; simp [Sym.isDig] at this
  rw [show c = (decS v).length + 2 by omega, hss] at hcm
  exact hs' hcm

theorem st_no_divr {t0 s t : Sym} (hs : Shows w [t0, s, t]) (ht : t.isSk = false) : ¬ divrEx w := by
  rintro ⟨c, hc, hdig, _, _⟩
  have := hdig 1 (mem_Icc.2 ⟨le_rfl, by have := (mem_Icc.1 hc).1; omega⟩)
  rw [(st_facts hs).1] at this
  have : t.isSk = true := (Sym.isSk_iff _).2 (Or.inl this)
  rw [ht] at this; simp at this

end TM.Parse.Sem
