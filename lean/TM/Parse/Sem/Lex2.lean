/-
TM.Parse.Sem.Lex2: reading a line off an accepted window (lemma P, part P5, soundness), continued: the good pairs of a
window without bad neighbours, the operators of the body as a count over the line, and the body of an operation line as
operands joined by operators.
-/
import TM.Parse.Sem.Lex1

namespace TM.Parse.Sem

open Finset TM.System1

variable {w : ℕ → Sym}

theorem bp_pos1 {p : ℕ} (h1 : 1 ≤ p) (h2 : p ≤ 29) (h : bp1P w p) : 1 ≤ bpN w 1 :=
  Finset.card_pos.2 ⟨p, Finset.mem_filter.2 ⟨mem_Icc.2 ⟨h1, h2⟩, h⟩⟩
theorem bp_pos2 {p : ℕ} (h1 : 1 ≤ p) (h2 : p ≤ 29) (h : bp2P w p) : 1 ≤ bpN w 2 :=
  Finset.card_pos.2 ⟨p, Finset.mem_filter.2 ⟨mem_Icc.2 ⟨h1, h2⟩, h⟩⟩
theorem bp_pos3 {p : ℕ} (h1 : 1 ≤ p) (h2 : p ≤ 29) (h : bp3P w p) : 1 ≤ bpN w 3 :=
  Finset.card_pos.2 ⟨p, Finset.mem_filter.2 ⟨mem_Icc.2 ⟨h1, h2⟩, h⟩⟩
theorem bp_pos4 {p : ℕ} (h1 : 1 ≤ p) (h2 : p ≤ 29) (h : bp4P w p) : 1 ≤ bpN w 4 :=
  Finset.card_pos.2 ⟨p, Finset.mem_filter.2 ⟨mem_Icc.2 ⟨h1, h2⟩, h⟩⟩
theorem bp_pos5 {p : ℕ} (h1 : 1 ≤ p) (h2 : p ≤ 29) (h : bp5P w p) : 1 ≤ bpN w 5 :=
  Finset.card_pos.2 ⟨p, Finset.mem_filter.2 ⟨mem_Icc.2 ⟨h1, h2⟩, h⟩⟩
theorem bp_pos6 {p : ℕ} (h1 : 1 ≤ p) (h2 : p ≤ 29) (h : bp6P w p) : 1 ≤ bpN w 6 :=
  Finset.card_pos.2 ⟨p, Finset.mem_filter.2 ⟨mem_Icc.2 ⟨h1, h2⟩, h⟩⟩

/-- no bad neighbour: every pair of places in the body is a good pair -/
theorem good_of_noBP (hnb : noBP w) {k : ℕ} (hk : isStart w k) (hk31 : k ≤ 31) :
    ∀ p, 1 ≤ p → p + 2 ≤ k → goodPair (w (p + 1)) (w p) := by
  intro p h1 h2
  have hb : inBody w p := ⟨k, mem_Icc.2 ⟨h2, hk31⟩, hk⟩
  have h29 : p ≤ 29 := by omega
  obtain ⟨n1, n2, n3, n4, n5, n6, -, -⟩ := hnb
  refine ⟨fun ha => ?_, fun ha => ?_, fun ha => ?_, fun ha => ?_, fun ha => ?_, fun ha => ?_⟩
  · by_contra hc
    push Not at hc
    have := bp_pos1 h1 h29 ⟨hb, ha, by
      refine ⟨?_, hc.1⟩
      cases h : (w p).isSk
      · exact absurd h hc.2
      · rfl⟩
    omega
  · by_contra hc
    have := bp_pos2 h1 h29 ⟨hb, ha, by simpa using hc⟩
    omega
  · by_contra hc
    have := bp_pos3 h1 h29 ⟨hb, ha, by
      by_cases hs : w p = .sp
      · exact Or.inl hs
      · right
        cases h : (w p).isSk
        · rfl
        · exact absurd ⟨hs, h⟩ hc⟩
    omega
  · by_contra hc
    have := bp_pos4 h1 h29 ⟨hb, ha, by
      by_cases hs : w p = .sp
      · exact Or.inl hs
      · right
        cases h : (w p).isN
        · rfl
        · exact absurd ⟨h, hs⟩ hc⟩
    omega
  · by_contra hc
    have := bp_pos5 h1 h29 ⟨hb, ha, hc⟩
    omega
  · by_contra hc
    have := bp_pos6 h1 h29 ⟨hb, ha, by simpa using hc⟩
    omega

/-- the window's line, from its start k: the token at k, the first sign at k - 1, the body -/
theorem segE_line {k : ℕ} (hk2 : 2 ≤ k) : segE w k 0 = [w k, w (k - 1)] ++ segE w (k - 2) 0 ++ [] := by
  rw [segE_cons (by omega), segE_cons (by omega), show k - 1 - 1 = k - 2 by omega]
  simp

/-- the operators of the body, as a count over the window's line -/
theorem opmN_segE {k : ℕ} (hk : isStart w k) (hk31 : k ≤ 31) (hk2 : 2 ≤ k) :
    opmN w = (segE w (k - 2) 0).countP (fun s => decide (s.isOp = true)) := by
  have hs := shows_segE hk hk31
  have hc := hs.cnt (fun s => s.isOp = true) (segE w (k - 2) 0) [w k, w (k - 1)] [] (segE_line hk2)
  simp only [List.length_nil, zero_add, segE_length] at hc
  rw [← hc]
  unfold opmN cntW
  congr 1
  ext q
  simp only [Finset.mem_filter, mem_Icc, opmP]
  rw [hs.inBody_iff, segE_length]
  constructor
  · rintro ⟨⟨a, _⟩, b, c⟩; exact ⟨⟨a, by omega⟩, b⟩
  · rintro ⟨⟨a, b⟩, c⟩; exact ⟨⟨a, by omega⟩, c, by omega⟩

/-- the count of the body's signs of class i, as a count over the window's line -/
theorem cntN_segE {k : ℕ} (hk : isStart w k) (hk31 : k ≤ 31) (hk2 : 2 ≤ k) (i : ℕ) :
    cntN w i = (segE w (k - 2) 0).countP (fun s => decide (s.ndId = some i)) := by
  have hs := shows_segE hk hk31
  have hc := hs.cnt (fun s => s.ndId = some i) (segE w (k - 2) 0) [w k, w (k - 1)] [] (segE_line hk2)
  simp only [List.length_nil, zero_add, segE_length] at hc
  rw [← hc]
  unfold cntN cntW
  congr 1
  ext q
  simp only [Finset.mem_filter, mem_Icc, cntP]
  rw [hs.inBody_iff, segE_length]
  constructor
  · rintro ⟨⟨a, _⟩, b, c⟩; exact ⟨⟨a, by omega⟩, c⟩
  · rintro ⟨⟨a, b⟩, c⟩; exact ⟨⟨a, by omega⟩, by omega, c⟩

/-- **the body of an operation line**: below a sign at hi + 1 and above the sign at e, with only operators as signs and no
comma in between, the places hi..e+1 hold operands joined by operators -/
theorem body_parts {k e : ℕ} (hk : isStart w k) (hk31 : k ≤ 31) (hg : ∀ p, 1 ≤ p → p + 2 ≤ k → goodPair (w (p + 1)) (w p))
    (h7 : bpN w 7 = 0) (h8 : bpN w 8 = 0) (he1 : 1 ≤ e) (hsge : (w e).isSg = true)
    (hmid : ∀ q, e < q → q + 2 ≤ k → ((w q).isSg = true → (w q).isOp = true) ∧ w q ≠ .cm) :
    ∀ hi, e < hi → hi + 2 ≤ k → (w (hi + 1)).isSg = true →
      ∃ (a : GAtom) (ps : List Part), a.ok ∧ (∀ pa ∈ ps, pa.1.isOp = true ∧ pa.2.ok) ∧
        segE w hi e = a.syms ++ ps.flatMap partS := by
  intro hi
  induction hi using Nat.strong_induction_on with
  | _ hi ih =>
  intro hehi hhi htop
  have hbr : ∀ q, 1 ≤ q → q ≤ k → w q ≠ .br := fun q h1 h2 => hk.2 q (mem_Icc.2 ⟨h1, h2⟩)
  have sg_pair : ∀ p, 1 ≤ p → p + 2 ≤ k → (w (p + 1)).isSg = true → (w p).isSg = false := by
    intro p h1 h2 hs
    obtain ⟨g1, -⟩ := hg p h1 h2
    rcases g1 hs with h | h
    · rw [h]; rfl
    · cases hh : w p <;> simp_all [Sym.isSg, Sym.isSk, Sym.code]
  by_cases hex : ∃ q, q ≤ hi ∧ (e < q ∧ (w q).isSg = true)
  · obtain ⟨q0, hq0, hPq0⟩ := hex
    have hPM := Nat.findGreatest_spec (P := fun q => e < q ∧ (w q).isSg = true) hq0 hPq0
    have hMle := Nat.findGreatest_le (P := fun q => e < q ∧ (w q).isSg = true) hi
    have hgr : ∀ q, Nat.findGreatest (fun q => e < q ∧ (w q).isSg = true) hi < q → q ≤ hi →
        ¬ (e < q ∧ (w q).isSg = true) :=
      fun q h1 h2 => Nat.findGreatest_is_greatest h1 h2
    generalize Nat.findGreatest (fun q => e < q ∧ (w q).isSg = true) hi = M at hPM hMle hgr
    have hMhi : M < hi := by
      by_contra hc
      have : M = hi := by omega
      rw [this] at hPM
      have := sg_pair hi (by omega) hhi htop
      rw [this] at hPM; simp at hPM
    have hMe : e + 1 < M := by
      by_contra hc
      have hme : M = e + 1 := by omega
      have := sg_pair e he1 (by omega) (by rw [← hme]; exact hPM.2)
      rw [this] at hsge; simp at hsge
    obtain ⟨a, haok, hae⟩ := seg_atom hk hk31 hg h7 h8 (hi := hi) (lo := M) hhi hMhi htop
      (fun q h1 h2 => ⟨by
        have := hgr q h1 h2
        cases hh : (w q).isSg
        · rfl
        · exact absurd ⟨by omega, hh⟩ this, (hmid q (by omega) (by omega)).2, hbr q (by omega) (by omega)⟩)
      (Or.inl ⟨by omega, hPM.2⟩)
    obtain ⟨a', ps', ha'ok, hps', he'⟩ := ih (M - 1) (by omega) (by omega) (by omega)
      (by rw [show M - 1 + 1 = M by omega]; exact hPM.2)
    refine ⟨a, (w M, a') :: ps', haok, ?_, ?_⟩
    · intro pa hpa
      rcases List.mem_cons.1 hpa with h | h
      · subst h
        exact ⟨(hmid M hPM.1 (by omega)).1 hPM.2, ha'ok⟩
      · exact hps' pa h
    · rw [segE_append (show e ≤ M by omega) hMle, hae, segE_cons (show e < M by omega), he']
      simp [partS]
  · push Not at hex
    obtain ⟨a, haok, hae⟩ := seg_atom hk hk31 hg h7 h8 (hi := hi) (lo := e) hhi hehi htop
      (fun q h1 h2 => ⟨by
        cases hh : (w q).isSg
        · rfl
        · exact absurd hh (by have := hex q h2 h1; simp [this]),
        (hmid q h1 (by omega)).2, hbr q (by omega) (by omega)⟩)
      (Or.inl ⟨he1, hsge⟩)
    exact ⟨a, [], haok, by simp, by rw [hae]; simp⟩

end TM.Parse.Sem
