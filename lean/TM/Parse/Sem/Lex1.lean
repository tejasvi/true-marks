/-
TM.Parse.Sem.Lex1: reading a line off an accepted window (lemma P, part P5, soundness).  `segE w hi lo` is the list of the
symbols at the places hi, hi-1, ..., lo+1 (text order).  Between two signs, a window without bad neighbours holds exactly one
operand: a token without a skeleton class, or the space and 1 to 9 digits without a leading zero (a VALUE).
-/
import TM.Parse.Sem.Simple2

namespace TM.Parse.Sem

open Finset TM.System1

variable {w : ℕ → Sym}

/-- the symbols at the places hi down to lo + 1 -/
def segE (w : ℕ → Sym) (hi lo : ℕ) : List Sym := (List.range (hi - lo)).map (fun i => w (hi - i))

theorem segE_length (hi lo : ℕ) : (segE w hi lo).length = hi - lo := by simp [segE]

theorem segE_nil {hi lo : ℕ} (h : hi ≤ lo) : segE w hi lo = [] := by
  simp [segE, show hi - lo = 0 by omega]

theorem segE_cons {hi lo : ℕ} (h : lo < hi) : segE w hi lo = w hi :: segE w (hi - 1) lo := by
  unfold segE
  rw [show hi - lo = (hi - 1 - lo) + 1 by omega, List.range_succ_eq_map, List.map_cons, List.map_map]
  simp only [Nat.sub_zero]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp, Nat.succ_eq_add_one]
  congr 1
  omega

theorem segE_append {hi mid lo : ℕ} (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    segE w hi lo = segE w hi mid ++ segE w mid lo := by
  induction hi, h2 using Nat.le_induction with
  | base => rw [segE_nil (le_refl mid)]; rfl
  | succ n hmn ih =>
    rw [segE_cons (hi := n + 1) (lo := lo) (by omega), segE_cons (hi := n + 1) (lo := mid) (by omega),
      Nat.add_sub_cancel, ih]
    rfl

theorem segE_get (hi lo i : ℕ) (h : i < hi - lo) : (segE w hi lo)[i]'(by rw [segE_length]; exact h) = w (hi - i) := by
  simp [segE]

/-- a window whose line starts at k shows the list of its places k..1 -/
theorem shows_segE {k : ℕ} (hk : isStart w k) (h31 : k ≤ 31) : Shows w (segE w k 0) := by
  refine ⟨by rw [segE_length]; omega, by rw [segE_length]; exact hk.1, fun i h => ?_, ?_⟩
  · rw [segE_get k 0 i (by rw [segE_length] at h; exact h), segE_length]
    simp only [Nat.sub_zero]
  · intro hm
    obtain ⟨i, hi, he⟩ := List.getElem_of_mem hm
    rw [segE_length] at hi
    rw [segE_get k 0 i (by omega)] at he
    exact hk.2 (k - 0 - i) (mem_Icc.2 ⟨by omega, by omega⟩) he

/-! ## Digits -/

/-- the value of a digit symbol -/
def digv : Sym → ℕ
  | .dig d => d.val
  | _ => 0

theorem decimal_single (d : Fin 10) : Alphabet.decimal d.val = [d] := by
  unfold Alphabet.decimal
  by_cases h : d.val = 0
  · rw [if_pos h]
    congr 1
    exact Fin.ext (by simp [h])
  · rw [if_neg h]
    rw [Nat.digits_of_lt 10 d.val h d.isLt]
    simp only [List.reverse_singleton, List.map_cons, List.map_nil, List.cons.injEq, and_true]
    exact Fin.ext (Nat.mod_eq_of_lt d.isLt)

theorem decimal_snoc (v : ℕ) (hv : 0 < v) (d : Fin 10) :
    Alphabet.decimal (10 * v + d.val) = Alphabet.decimal v ++ [d] := by
  have h1 : 10 * v + d.val ≠ 0 := by omega
  have h2 : v ≠ 0 := by omega
  unfold Alphabet.decimal
  rw [if_neg h1, if_neg h2]
  have e : Nat.digits 10 (10 * v + d.val) = d.val :: Nat.digits 10 v := by
    rw [Nat.digits_def' (by norm_num) (by omega)]
    congr 1
    · omega
    · congr 1; omega
  rw [e, List.reverse_cons, List.map_append]
  congr 1
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
  exact Fin.ext (Nat.mod_eq_of_lt d.isLt)

theorem decS_first_ne_zero (v : ℕ) (h : (decS v).head? ≠ some (.dig 0)) : 0 < v := by
  by_contra hv
  have : v = 0 := by omega
  subst this
  simp [decS, Alphabet.decimal] at h

/-- digits at the places lo+1..hi, without a leading zero, are the written value of a number below 10^n -/
theorem digits_to_decS : ∀ n lo hi, hi = lo + n → 1 ≤ n → (∀ q, lo < q → q ≤ hi → (w q).isDig = true) →
    (2 ≤ n → w hi ≠ .dig 0) → ∃ v, v < 10 ^ n ∧ segE w hi lo = decS v := by
  intro n
  induction n with
  | zero => intro _ _ _ h; omega
  | succ n ih =>
    intro lo hi hhi _ hd hz
    have hd1 := hd (lo + 1) (by omega) (by omega)
    obtain ⟨d, hdd⟩ : ∃ d, w (lo + 1) = .dig d := by
      cases h : w (lo + 1) with
      | dig d => exact ⟨d, rfl⟩
      | _ => rw [h] at hd1; simp [Sym.isDig] at hd1
    by_cases hn : n = 0
    · subst hn
      refine ⟨d.val, by simpa using d.isLt, ?_⟩
      rw [segE_cons (by omega), segE_nil (by omega), show hi = lo + 1 by omega, hdd]
      simp [decS, decimal_single]
    · obtain ⟨v, hv, he⟩ := ih (lo + 1) hi (by omega) (by omega) (fun q h1 h2 => hd q (by omega) h2)
        (fun _ => hz (by omega))
      have hv0 : 0 < v := by
        apply decS_first_ne_zero
        rw [← he, segE_cons (by omega)]
        simp only [List.head?_cons, ne_eq, Option.some.injEq]
        exact hz (by omega)
      refine ⟨10 * v + d.val, ?_, ?_⟩
      · have := d.isLt
        rw [pow_succ]
        omega
      · rw [segE_append (show lo ≤ lo + 1 by omega) (by omega), he, segE_cons (by omega), segE_nil (by omega), hdd]
        simp [decS, decimal_snoc v hv0 d]

/-- an N-symbol other than the space: a sign, the comma or a break -/
theorem isN_cases (s : Sym) (h1 : s.isN = true) (h2 : s ≠ .sp) : s.isSg = true ∨ s = .cm ∨ s = .br := by
  cases s <;> simp_all [Sym.isN, Sym.code, Sym.isSg]

/-- a skeleton symbol other than the space: a digit, a sign, the comma or a break -/
theorem isSk_cases (s : Sym) (h1 : s.isSk = true) (h2 : s ≠ .sp) : s.isDig = true ∨ s.isSg = true ∨ s = .cm ∨ s = .br := by
  cases s <;> simp_all [Sym.isSk, Sym.code, Sym.isSg, Sym.isDig]

theorem bp7_pos {p : ℕ} (hp1 : 2 ≤ p) (hp2 : p ≤ 29) (h : bp7P w p) : 1 ≤ bpN w 7 := by
  show 1 ≤ ((Icc 2 29).filter (bp7P w)).card
  exact Finset.card_pos.2 ⟨p, Finset.mem_filter.2 ⟨mem_Icc.2 ⟨hp1, hp2⟩, h⟩⟩

theorem bp8_pos {p : ℕ} (hp1 : 1 ≤ p) (hp2 : p ≤ 21) (h : bp8P w p) : 1 ≤ bpN w 8 := by
  show 1 ≤ ((Icc 1 21).filter (bp8P w)).card
  exact Finset.card_pos.2 ⟨p, Finset.mem_filter.2 ⟨mem_Icc.2 ⟨hp1, hp2⟩, h⟩⟩

/-- **one operand between two signs**: below a sign at hi + 1 and above a sign at lo (or the line's end, with a digit or
a non-skeleton token at place 1), with no sign, comma or break in between, the places hi..lo+1 hold one operand -/
theorem seg_atom {k : ℕ} (hk : isStart w k) (hk31 : k ≤ 31) (hg : ∀ p, 1 ≤ p → p + 2 ≤ k → goodPair (w (p + 1)) (w p))
    (h7 : bpN w 7 = 0) (h8 : bpN w 8 = 0) {hi lo : ℕ} (hhi : hi + 2 ≤ k) (hlo : lo < hi)
    (htop : (w (hi + 1)).isSg = true)
    (hmid : ∀ q, lo < q → q ≤ hi → (w q).isSg = false ∧ w q ≠ .cm ∧ w q ≠ .br)
    (hbot : (1 ≤ lo ∧ (w lo).isSg = true) ∨ (lo = 0 ∧ ((w 1).isDig = true ∨ (w 1).isSk = false))) :
    ∃ a : GAtom, a.ok ∧ segE w hi lo = a.syms := by
  obtain ⟨g1, -⟩ := hg hi (by omega) hhi
  rcases g1 htop with hsp | hns
  · -- a VALUE
    have hdig : ∀ q, lo < q → q ≤ hi - 1 → (w q).isDig = true := by
      intro q hq1 hq2
      induction hq : hi - 1 - q generalizing q with
      | zero =>
        have : q = hi - 1 := by omega
        subst this
        obtain ⟨-, g2, -⟩ := hg (hi - 1) (by omega) (by omega)
        rw [show hi - 1 + 1 = hi by omega] at g2
        exact g2 hsp
      | succ m ihm =>
        have hd' := ihm (q + 1) (by omega) (by omega) (by omega)
        obtain ⟨-, -, g3, -⟩ := hg q (by omega) (by omega)
        obtain ⟨n1, n2⟩ := g3 hd'
        rcases isSk_cases (w q) n2 n1 with h | h | h | h
        · exact h
        · exact absurd h (by rw [(hmid q hq1 (by omega)).1]; simp)
        · exact absurd h (hmid q hq1 (by omega)).2.1
        · exact absurd h (hmid q hq1 (by omega)).2.2
    have hge : lo + 2 ≤ hi := by
      by_contra hc
      have hhl : hi = lo + 1 := by omega
      rcases hbot with ⟨hlo1, hsg⟩ | ⟨hlo0, hend⟩
      · obtain ⟨-, g2, -⟩ := hg lo hlo1 (by omega)
        rw [show lo + 1 = hi by omega] at g2
        have := g2 hsp
        cases h : w lo <;> simp_all [Sym.isSg, Sym.isDig]
      · subst hlo0
        rw [show hi = 1 by omega] at hsp
        rw [hsp] at hend
        simp [Sym.isDig, Sym.isSk, Sym.code] at hend
    have hn9 : hi - 1 - lo ≤ 9 := by
      by_contra hc
      have := bp8_pos (p := lo + 1) (by omega) (by omega)
        ⟨(Shows.inBody_iff (shows_segE hk hk31) _).2 (by rw [segE_length]; omega),
          fun q hq => hdig q (by have := (mem_Icc.1 hq).1; omega) (by have := (mem_Icc.1 hq).2; omega)⟩
      omega
    have hlz : 2 ≤ hi - 1 - lo → w (hi - 1) ≠ .dig 0 := by
      intro h2 h0
      have := bp7_pos (p := hi - 1) (by omega) (by omega)
        ⟨(Shows.inBody_iff (shows_segE hk hk31) _).2 (by rw [segE_length]; omega),
          by rw [show hi - 1 + 1 = hi by omega]; exact hsp, h0, hdig (hi - 1 - 1) (by omega) (by omega)⟩
      omega
    obtain ⟨v, hv, he⟩ := digits_to_decS (w := w) (hi - 1 - lo) lo (hi - 1) (by omega) (by omega) hdig hlz
    refine ⟨.num v, lt_of_lt_of_le hv (Nat.pow_le_pow_right (by norm_num) hn9), ?_⟩
    rw [segE_cons hlo, hsp, he]
    rfl
  · -- a name: one token
    have hhl : hi = lo + 1 := by
      by_contra hc
      obtain ⟨-, -, -, g4, -⟩ := hg (hi - 1) (by omega) (by omega)
      rw [show hi - 1 + 1 = hi by omega] at g4
      obtain ⟨n1, n2⟩ := g4 hns
      rcases isN_cases (w (hi - 1)) n1 n2 with h | h | h
      · exact absurd h (by rw [(hmid (hi - 1) (by omega) (by omega)).1]; simp)
      · exact absurd h (hmid (hi - 1) (by omega) (by omega)).2.1
      · exact absurd h (hmid (hi - 1) (by omega) (by omega)).2.2
    refine ⟨.nm (w hi), hns, ?_⟩
    rw [segE_cons hlo, segE_nil (by omega)]
    rfl

end TM.Parse.Sem
