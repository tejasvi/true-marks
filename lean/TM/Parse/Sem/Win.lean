/-
TM.Parse.Sem.Win: a window that shows a line (lemma P, part P5).  `Shows w ln`: the places k, k-1, ..., 1 in front of the MARK
hold the line ln (text order, k = its length, at most 31), the place k + 1 a break, and the line holds no break.  Then the line
starts at k, the body is the places 1..k-2, and a piece X of the line (ln = pre ++ X ++ post) stands at the places
|post| + 1 .. |post| + |X|, with its counts.
-/
import TM.Parse.Sem.L67

namespace TM.Parse.Sem

open Finset

variable (w : ℕ → Sym)

/-- the window shows the line ln behind a break -/
structure Shows (ln : List Sym) : Prop where
  len : ln.length ≤ 31
  brk : w (ln.length + 1) = .br
  at' : ∀ i (h : i < ln.length), w (ln.length - i) = ln[i]
  nobr : Sym.br ∉ ln

variable {w}

/-- a piece of the line at its places -/
theorem Shows.chunk {ln : List Sym} (hs : Shows w ln) (pre X post : List Sym) (he : ln = pre ++ X ++ post)
    (j : ℕ) (hj : j < X.length) : w (post.length + X.length - j) = X[j] := by
  have hl : ln.length = pre.length + X.length + post.length := by rw [he]; simp only [List.length_append]
  have hi : pre.length + j < ln.length := by omega
  have h1 := hs.at' (pre.length + j) hi
  have e : ln.length - (pre.length + j) = post.length + X.length - j := by omega
  rw [e] at h1
  rw [h1]
  have : ln[pre.length + j] = (pre ++ X ++ post)[pre.length + j]'(by rw [← he]; exact hi) := by
    congr 1
  rw [this]
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
  simp

/-- the line starts at its length -/
theorem Shows.start {ln : List Sym} (hs : Shows w ln) : isStart w ln.length := by
  refine ⟨hs.brk, fun q hq hb => ?_⟩
  have hq' := mem_Icc.1 hq
  have h1 := hs.at' (ln.length - q) (by omega)
  rw [show ln.length - (ln.length - q) = q by omega, hb] at h1
  exact hs.nobr (h1 ▸ List.getElem_mem _)

theorem Shows.inBody_iff {ln : List Sym} (hs : Shows w ln) (p : ℕ) : inBody w p ↔ p + 2 ≤ ln.length := by
  constructor
  · rintro ⟨k, hk, hst⟩
    have := isStart_unique w hst hs.start
    subst this
    exact (mem_Icc.1 hk).1
  · intro h
    exact ⟨ln.length, mem_Icc.2 ⟨h, hs.len⟩, hs.start⟩

theorem Shows.startEx {ln : List Sym} (hs : Shows w ln) (h1 : 1 ≤ ln.length) : startEx w :=
  ⟨ln.length, mem_Icc.2 ⟨h1, hs.len⟩, hs.start⟩

theorem Shows.isStart_iff {ln : List Sym} (hs : Shows w ln) (k : ℕ) : isStart w k ↔ k = ln.length :=
  ⟨fun h => isStart_unique w h hs.start, fun h => h ▸ hs.start⟩

/-! ## Counts over places -/

/-- the count of the places a..b whose symbol has the property P -/
def cntW (P : Sym → Prop) [DecidablePred P] (a b : ℕ) : ℕ := ((Icc a b).filter (fun q => P (w q))).card

theorem cntW_split (P : Sym → Prop) [DecidablePred P] (a b c : ℕ) (hab : a ≤ b + 1) (hbc : b ≤ c) :
    cntW (w := w) P a c = cntW (w := w) P a b + cntW (w := w) P (b + 1) c := by
  unfold cntW
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext q
    simp only [Finset.mem_filter, Finset.mem_union, mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      by_cases h : q ≤ b
      · exact Or.inl ⟨⟨h1, h⟩, h3⟩
      · exact Or.inr ⟨⟨by omega, h2⟩, h3⟩
    · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩)
      · exact ⟨⟨h1, by omega⟩, h3⟩
      · exact ⟨⟨by omega, h2⟩, h3⟩
  · rw [Finset.disjoint_left]
    intro q h1 h2
    simp only [Finset.mem_filter, mem_Icc] at h1 h2
    omega

theorem cntW_empty (P : Sym → Prop) [DecidablePred P] (a b : ℕ) (h : b < a) : cntW (w := w) P a b = 0 := by
  unfold cntW
  rw [Finset.card_eq_zero]
  apply Finset.eq_empty_of_forall_notMem
  intro q hq
  simp only [Finset.mem_filter, mem_Icc] at hq
  omega

theorem cntW_single (P : Sym → Prop) [DecidablePred P] (a : ℕ) :
    cntW (w := w) P a a = if P (w a) then 1 else 0 := by
  unfold cntW
  rw [Finset.Icc_self]
  by_cases h : P (w a)
  · rw [if_pos h, Finset.filter_singleton, if_pos h, Finset.card_singleton]
  · rw [if_neg h, Finset.filter_singleton, if_neg h, Finset.card_empty]

/-- the count over the places of a piece of the line is the count over the piece -/
theorem Shows.cnt {ln : List Sym} (hs : Shows w ln) (P : Sym → Prop) [DecidablePred P] :
    ∀ (X pre post : List Sym), ln = pre ++ X ++ post →
      cntW (w := w) P (post.length + 1) (post.length + X.length) = X.countP (fun s => decide (P s))
  | [], pre, post, _ => by
    rw [cntW_empty P _ _ (by simp)]
    rfl
  | x :: X, pre, post, he => by
    have ih := hs.cnt P X (pre ++ [x]) post (by rw [he]; simp)
    have hx : w (post.length + (x :: X).length - 0) = x := hs.chunk pre (x :: X) post he 0 (by simp)
    simp only [List.length_cons] at hx ⊢
    rw [cntW_split P (post.length + 1) (post.length + X.length) (post.length + (X.length + 1)) (by omega) (by omega)]
    rw [ih, show post.length + X.length + 1 = post.length + (X.length + 1) by omega, cntW_single]
    rw [show post.length + (X.length + 1) - 0 = post.length + (X.length + 1) by omega] at hx
    rw [hx, List.countP_cons]
    by_cases h : P x <;> simp [h] <;> omega

/-- the symbols at the places of a piece -/
theorem Shows.place {ln : List Sym} (hs : Shows w ln) (pre X post : List Sym) (he : ln = pre ++ X ++ post)
    (p : ℕ) (h1 : post.length + 1 ≤ p) (h2 : p ≤ post.length + X.length) :
    w p ∈ X := by
  have := hs.chunk pre X post he (post.length + X.length - p) (by omega)
  rw [show post.length + X.length - (post.length + X.length - p) = p by omega] at this
  rw [this]
  exact List.getElem_mem _

end TM.Parse.Sem
