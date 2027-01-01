/-
TM.Parse.Sem.Lex3: **soundness of the layer parse** (lemma P, part P5).  A window with WS (exactly one form, no bad neighbour)
shows a generalized line of that form: a given line, a relation with a number or with one token, or an operation line
(product, exact division, //, %, sum) whose operands are names-or-tokens and numbers.
-/
import TM.Parse.Sem.Lex2

namespace TM.Parse.Sem

open Finset TM.System1

/-- a generalized line -/
inductive GenLine
  | given (t0 : Sym) (v : ℕ)
  | relN (t0 s : Sym) (v : ℕ)
  | relT (t0 s t : Sym)
  | op (t0 : Sym) (parts : List Part) (tl : List Sym)

/-- a generalized line as written -/
def GenLine.syms : GenLine → List Sym
  | .given t0 v => t0 :: .eq :: valS v
  | .relN t0 s v => t0 :: s :: valS v
  | .relT t0 s t => [t0, s, t]
  | .op t0 parts tl => opLine t0 parts tl

/-- the tail ␣= VALUE -/
def tail1 (tl : List Sym) : Prop := ∃ v, v < 10 ^ 9 ∧ tl = .eq :: valS v
/-- the tail ␣= VALUE , VALUE -/
def tail2 (tl : List Sym) : Prop := ∃ q r, q < 10 ^ 9 ∧ r < 10 ^ 9 ∧ tl = [Sym.eq] ++ valS q ++ [Sym.cm] ++ valS r

/-- the kinds of an operation line: product or exact division (two parts, ␣= VALUE), // or % (two parts, ␣= VALUE , VALUE),
sum (signs ␣+ ␣- only, ␣= VALUE) -/
def opKind (parts : List Part) (tl : List Sym) : Prop :=
  (∃ h : parts.length = 2, ((parts[1]'(by omega)).1 = .ti ∨ (parts[1]'(by omega)).1 = .dv) ∧ tail1 tl) ∨
    (∃ h : parts.length = 2, ((parts[1]'(by omega)).1 = .fd ∨ (parts[1]'(by omega)).1 = .mo) ∧ tail2 tl) ∨
    ((∀ i (h : i < parts.length), 1 ≤ i → parts[i].1 = .pl ∨ parts[i].1 = .mi) ∧ tail1 tl)

/-- a valid generalized line -/
def GenLine.ok : GenLine → Prop
  | .given t0 v => t0 ≠ .br ∧ v < 10 ^ 9
  | .relN t0 s v => t0 ≠ .br ∧ (s = .lt ∨ s = .gt) ∧ v < 10 ^ 9
  | .relT t0 s t => t0 ≠ .br ∧ (s = .eq ∨ s = .lt ∨ s = .gt) ∧ t.isSk = false
  | .op t0 parts tl => OpOK t0 parts tl ∧ opKind parts tl

variable {w : ℕ → Sym}

/-- the written value at the places 1..n below the space at n + 1 -/
theorem lex_value {k n : ℕ} (hk : isStart w k) (hk31 : k ≤ 31) (h7 : bpN w 7 = 0) (hn1 : 1 ≤ n) (hn9 : n ≤ 9)
    (hnk : n + 2 ≤ k) (hd : digs w 1 n) (hsp : w (n + 1) = .sp) : ∃ v, v < 10 ^ 9 ∧ segE w n 0 = decS v := by
  obtain ⟨v, hv, he⟩ := digits_to_decS (w := w) n 0 n (by omega) hn1
    (fun q h1 h2 => hd q (mem_Icc.2 ⟨by omega, h2⟩)) (fun h2 h0 => by
      have := bp7_pos (w := w) (p := n) (by omega) (by omega)
        ⟨⟨k, mem_Icc.2 ⟨hnk, hk31⟩, hk⟩, hsp, h0, hd (n - 1) (mem_Icc.2 ⟨by omega, by omega⟩)⟩
      omega)
  exact ⟨v, lt_of_lt_of_le hv (Nat.pow_le_pow_right (by norm_num) hn9), he⟩

/-- a value at the places lo+1..lo+n below the space at lo+n+1 -/
theorem lex_value' {k lo n : ℕ} (hk : isStart w k) (hk31 : k ≤ 31) (h7 : bpN w 7 = 0) (hn1 : 1 ≤ n) (hn9 : n ≤ 9)
    (hnk : lo + n + 2 ≤ k) (hd : digs w (lo + 1) (lo + n)) (hsp : w (lo + n + 1) = .sp) :
    ∃ v, v < 10 ^ 9 ∧ segE w (lo + n) lo = decS v := by
  obtain ⟨v, hv, he⟩ := digits_to_decS (w := w) n lo (lo + n) rfl hn1
    (fun q h1 h2 => hd q (mem_Icc.2 ⟨by omega, h2⟩)) (fun h2 h0 => by
      have := bp7_pos (w := w) (p := lo + n) (by omega) (by omega)
        ⟨⟨k, mem_Icc.2 ⟨hnk, hk31⟩, hk⟩, hsp, h0, by
          rw [show lo + n - 1 = lo + (n - 1) by omega]; exact hd _ (mem_Icc.2 ⟨by omega, by omega⟩)⟩
      omega)
  exact ⟨v, lt_of_lt_of_le hv (Nat.pow_le_pow_right (by norm_num) hn9), he⟩

/-- a fixed-shape line t0 s VALUE read off the window -/
theorem lex_formN {sid n : ℕ} (hnb : noBP w) (hn : n ∈ Icc 1 9) (h : formNP w sid n) :
    ∃ v, v < 10 ^ 9 ∧ segE w (n + 3) 0 = w (n + 3) :: w (n + 2) :: valS v := by
  obtain ⟨hst, hd, hsp, _⟩ := h
  have hn' := mem_Icc.1 hn
  obtain ⟨v, hv, he⟩ := lex_value hst (by omega) hnb.2.2.2.2.2.2.1 hn'.1 hn'.2 (by omega) hd hsp
  refine ⟨v, hv, ?_⟩
  rw [segE_cons (by omega), segE_cons (by omega), segE_cons (by omega),
    show n + 3 - 1 = n + 2 by omega, show n + 2 - 1 = n + 1 by omega, show n + 1 - 1 = n by omega, he, hsp]
  rfl

theorem not_br_start {k q : ℕ} (hk : isStart w k) (h1 : 1 ≤ q) (h2 : q ≤ k) : w q ≠ .br := hk.2 q (mem_Icc.2 ⟨h1, h2⟩)

/-- two different places of the filter: a count of at least 2 -/
theorem two_le_card {P : ℕ → Prop} [DecidablePred P] {a b p q : ℕ} (hp : p ∈ Icc a b) (hq : q ∈ Icc a b) (hpq : p ≠ q)
    (hP : P p) (hQ : P q) : 2 ≤ ((Icc a b).filter P).card := by
  have hsub : ({p, q} : Finset ℕ) ⊆ (Icc a b).filter P := by
    intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_filter.2 ⟨hp, hP⟩
    · exact Finset.mem_filter.2 ⟨hq, hQ⟩
  have := Finset.card_le_card hsub
  rwa [Finset.card_pair hpq] at this

theorem one_le_card {P : ℕ → Prop} [DecidablePred P] {a b p : ℕ} (hp : p ∈ Icc a b) (hP : P p) :
    1 ≤ ((Icc a b).filter P).card :=
  Finset.card_pos.2 ⟨p, Finset.mem_filter.2 ⟨hp, hP⟩⟩

end TM.Parse.Sem
