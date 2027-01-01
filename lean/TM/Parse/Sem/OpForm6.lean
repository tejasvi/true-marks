/-
TM.Parse.Sem.OpForm6: a window that shows a valid operation line has no bad neighbour of any kind (lemma P, part P5):
BP1-BP6 from the good pairs, BP7 (leading zero) and BP8 (ten digits) from the digit runs, each of which is one VALUE.
-/
import TM.Parse.Sem.OpForm5

namespace TM.Parse.Sem

open Finset TM.System1

variable {w : ℕ → Sym}

/-- good pairs at every place of the body give no bad neighbour of kinds 1-6 -/
theorem bp16_zero {ln : List Sym} (hs : Shows w ln) (hg : ∀ p, 1 ≤ p → p + 2 ≤ ln.length → goodPair (w (p + 1)) (w p)) :
    bpN w 1 = 0 ∧ bpN w 2 = 0 ∧ bpN w 3 = 0 ∧ bpN w 4 = 0 ∧ bpN w 5 = 0 ∧ bpN w 6 = 0 := by
  have key : ∀ (P : ℕ → Prop) [DecidablePred P] (a b : ℕ), (∀ p, a ≤ p → p ≤ b → ¬ P p) → ((Icc a b).filter P).card = 0 := by
    intro P _ a b h
    rw [Finset.card_eq_zero]
    apply Finset.eq_empty_of_forall_notMem
    intro p hp
    rw [Finset.mem_filter, mem_Icc] at hp
    exact h p hp.1.1 hp.1.2 hp.2
  have gp : ∀ p, 1 ≤ p → inBody w p → goodPair (w (p + 1)) (w p) := fun p h1 hb => hg p h1 ((hs.inBody_iff p).1 hb)
  refine ⟨key _ _ _ (fun p h1 _ ⟨hb, ha, hb2⟩ => ?_), key _ _ _ (fun p h1 _ ⟨hb, ha, hb2⟩ => ?_),
    key _ _ _ (fun p h1 _ ⟨hb, ha, hb2⟩ => ?_), key _ _ _ (fun p h1 _ ⟨hb, ha, hb2⟩ => ?_),
    key _ _ _ (fun p h1 _ ⟨hb, ha, hb2⟩ => ?_), key _ _ _ (fun p h1 _ ⟨hb, ha, hb2⟩ => ?_)⟩
  · obtain ⟨g1, -⟩ := gp p h1 hb
    rcases g1 ha with h | h
    · exact hb2.2 h
    · rw [hb2.1] at h; simp at h
  · obtain ⟨-, g2, -⟩ := gp p h1 hb
    rw [g2 ha] at hb2; simp at hb2
  · obtain ⟨-, -, g3, -⟩ := gp p h1 hb
    obtain ⟨n1, n2⟩ := g3 ha
    rcases hb2 with h | h
    · exact n1 h
    · rw [n2] at h; simp at h
  · obtain ⟨-, -, -, g4, -⟩ := gp p h1 hb
    obtain ⟨n1, n2⟩ := g4 ha
    rcases hb2 with h | h
    · exact n2 h
    · rw [n1] at h; simp at h
  · obtain ⟨-, -, -, -, g5, -⟩ := gp p h1 hb
    exact hb2 (g5 ha)
  · obtain ⟨-, -, -, -, -, g6⟩ := gp p h1 hb
    rw [g6 ha] at hb2; simp at hb2

/-- a digit run: the places lo..hi hold digits, at most nine of them, the space above, no digit below, and a leading 0 only
as the one digit of the value 0 -/
def DigRun (w : ℕ → Sym) (lo hi : ℕ) : Prop :=
  lo ≤ hi ∧ hi ≤ lo + 8 ∧ (∀ q, lo ≤ q → q ≤ hi → (w q).isDig = true) ∧ w (hi + 1) = .sp ∧
    (lo = 1 ∨ (w (lo - 1)).isDig = false) ∧ (w hi = .dig 0 → lo = hi)

/-- digit runs in the body give no bad neighbour of kinds 7 and 8 -/
theorem bp78_zero {ln : List Sym} (hs : Shows w ln)
    (hr : ∀ p, 1 ≤ p → p + 2 ≤ ln.length → (w p).isDig = true → ∃ lo hi, lo ≤ p ∧ p ≤ hi ∧ DigRun w lo hi) :
    bpN w 7 = 0 ∧ bpN w 8 = 0 := by
  refine ⟨?_, ?_⟩
  · show ((Icc 2 29).filter (bp7P w)).card = 0
    rw [Finset.card_eq_zero]
    apply Finset.eq_empty_of_forall_notMem
    intro p hp
    rw [Finset.mem_filter, mem_Icc] at hp
    obtain ⟨⟨h1, _⟩, hb, hsp, h0, hd⟩ := hp
    have hk := (hs.inBody_iff p).1 hb
    obtain ⟨lo, hi, hlo, hhi, hrun⟩ := hr p (by omega) hk (by rw [h0]; rfl)
    obtain ⟨_, _, hdig, _, hbelow, hzero⟩ := hrun
    have hph : p = hi := by
      by_contra hne
      have := hdig (p + 1) (by omega) (by omega)
      rw [hsp] at this; simp [Sym.isDig] at this
    subst hph
    have := hzero h0
    subst this
    rcases hbelow with h | h
    · omega
    · rw [hd] at h; simp at h
  · show ((Icc 1 21).filter (bp8P w)).card = 0
    rw [Finset.card_eq_zero]
    apply Finset.eq_empty_of_forall_notMem
    intro p hp
    rw [Finset.mem_filter, mem_Icc] at hp
    obtain ⟨⟨h1, _⟩, hb, hds⟩ := hp
    have hk := (hs.inBody_iff (p + 8)).1 hb
    obtain ⟨lo, hi, hlo, hhi, hrun⟩ := hr (p + 8) (by omega) (by omega) (hds (p + 8) (mem_Icc.2 ⟨by omega, by omega⟩))
    obtain ⟨_, hle, hdig, hsp, hbelow, _⟩ := hrun
    have hhi9 : p + 9 ≤ hi := by
      by_contra hc
      have : hi = p + 8 := by omega
      subst this
      have := hds (p + 9) (mem_Icc.2 ⟨by omega, le_rfl⟩)
      rw [show p + 9 = p + 8 + 1 by omega, hsp] at this
      simp [Sym.isDig] at this
    have := hds (lo - 1) (mem_Icc.2 ⟨by omega, by omega⟩)
    rcases hbelow with h | h
    · omega
    · rw [this] at h; simp at h

/-! ## Digit runs of an operation line -/

theorem decimal_head_zero (v : ℕ) (h : (Alphabet.decimal v)[0]'(decimal_length_pos v) = 0) : v = 0 := by
  by_contra hv
  have hd : Alphabet.decimal v = (Nat.digits 10 v).reverse.map (fun d => ⟨d % 10, Nat.mod_lt d (by norm_num)⟩) := by
    simp [Alphabet.decimal, hv]
  have hne : Nat.digits 10 v ≠ [] := Nat.digits_ne_nil_iff_ne_zero.2 hv
  have hl := Nat.getLast_digit_ne_zero 10 hv
  have : ((Alphabet.decimal v)[0]'(decimal_length_pos v)).val = (Nat.digits 10 v).getLast hne % 10 := by
    simp [hd, List.getElem_reverse, List.getLast_eq_getElem]
  rw [h] at this
  have hlt := Nat.digits_lt_base (b := 10) (m := v) (by norm_num) (List.getLast_mem hne)
  rw [Nat.mod_eq_of_lt hlt] at this
  exact hl this.symm

theorem decimal_zero_len (v : ℕ) (h : (Alphabet.decimal v)[0]'(decimal_length_pos v) = 0) :
    (Alphabet.decimal v).length = 1 := by
  have := decimal_head_zero v h
  subst this
  simp [Alphabet.decimal]

variable {t0 : Sym} {parts : List Part} {tl : List Sym}

/-- the digits of a value in the line at the places base + 1 .. base + d (the leading digit at base + d) -/
theorem val_run (hs : Shows w (opLine t0 parts tl)) (pre post : List Sym) (v : ℕ) (hv : v < 10 ^ 9)
    (he : opLine t0 parts tl = pre ++ (Sym.sp :: decS v) ++ post) (hbelow : post.length = 0 ∨ (w post.length).isDig = false) :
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

end TM.Parse.Sem
