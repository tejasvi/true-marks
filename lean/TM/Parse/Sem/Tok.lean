/-
TM.Parse.Sem.Tok: the symbol (TM.Parse.Sem.Sym) that the parse layers see in a token of Qwen3-4B (lemma P, part P5).

The class units of layer 1 react to the thirty skeleton tokens of TM.Q4Data (the digits, the lone space, the ten signs, the
nine breaks); the name units of layers 8 and 9 to the plain and the spaced forms of the 474 names (name n: the pair n of
Q4.nameIds).  Every other token is `oth`.
-/
import TM.Parse.Sem.Basic
import TM.Q4Data

namespace TM.Parse.Sem

/-- the position of t in a list, counted from i, if it occurs -/
def idxFrom (i : ℕ) : List ℕ → ℕ → Option ℕ
  | [], _ => none
  | x :: xs, t => if x = t then some i else idxFrom (i + 1) xs t

/-- the position of t in a list, if it occurs -/
def idxIn (xs : List ℕ) (t : ℕ) : Option ℕ := idxFrom 0 xs t

theorem idxFrom_spec {xs : List ℕ} {t i j : ℕ} (h : idxFrom i xs t = some j) :
    i ≤ j ∧ ∃ h' : j - i < xs.length, xs[j - i] = t := by
  induction xs generalizing i with
  | nil => simp [idxFrom] at h
  | cons x xs ih =>
    simp only [idxFrom] at h
    split_ifs at h with hx
    · cases h
      exact ⟨le_rfl, by simp, by simpa using hx⟩
    · obtain ⟨h1, h2, h3⟩ := ih h
      refine ⟨by omega, by simp; omega, ?_⟩
      simp only [show j - i = (j - (i + 1)) + 1 from by omega, List.getElem_cons_succ]
      exact h3

theorem idxFrom_none {xs : List ℕ} {t i : ℕ} (h : idxFrom i xs t = none) : t ∉ xs := by
  induction xs generalizing i with
  | nil => simp
  | cons x xs ih =>
    by_cases hx : x = t
    · simp [idxFrom, hx] at h
    · simp only [idxFrom, if_neg hx] at h
      simp only [List.mem_cons, not_or]
      exact ⟨fun e => hx e.symm, ih h⟩

theorem idxIn_lt {xs : List ℕ} {t i : ℕ} (h : idxIn xs t = some i) : i < xs.length := by
  obtain ⟨_, h2, _⟩ := idxFrom_spec h
  simpa using h2

theorem idxIn_get {xs : List ℕ} {t i : ℕ} (h : idxIn xs t = some i) : xs[i]'(idxIn_lt h) = t := by
  obtain ⟨_, h2, h3⟩ := idxFrom_spec h
  simpa using h3

theorem idxIn_none {xs : List ℕ} {t : ℕ} (h : idxIn xs t = none) : t ∉ xs := idxFrom_none h

/-- the sign of position i of Q4.signIds (␣= ␣+ ␣- ␣* ␣/ ␣// ␣% ␣< ␣> ,) -/
def signSym : ℕ → Sym
  | 0 => .eq
  | 1 => .pl
  | 2 => .mi
  | 3 => .ti
  | 4 => .dv
  | 5 => .fd
  | 6 => .mo
  | 7 => .lt
  | 8 => .gt
  | 9 => .cm
  | _ => .oth

/-- **the symbol of a token** -/
def tokSym (t : ℕ) : Sym :=
  match idxIn Q4.digitIds t with
  | some d => if h : d < 10 then .dig ⟨d, h⟩ else .oth
  | none =>
    if t = Q4.spaceId then .sp else
    match idxIn Q4.signIds t with
    | some i => signSym i
    | none =>
      if t ∈ Q4.breakIds then .br else
      match idxIn (Q4.nameIds.map Prod.fst) t with
      | some n => if h : n < 474 then .pn ⟨n, h⟩ else .oth
      | none =>
        match idxIn (Q4.nameIds.map Prod.snd) t with
        | some n => if h : n < 474 then .sn ⟨n, h⟩ else .oth
        | none => .oth

/-- the symbols of a window of tokens -/
def symWin (win : ℕ → ℕ) (p : ℕ) : Sym := tokSym (win p)

end TM.Parse.Sem
