/-
TM.Parse.Sem.MH1: the model of layer 1 as token forms (lemma P, part P5 (b)): the value of each role after layer 1 is
g (the symbol at its place) for a function g of the symbol that is 0 off the thirty skeleton symbols, so it is the sum over
the thirty skeleton tokens t of g (tokSym t) [the token at the place is t] (`skel_sum`), the token form `mtok1`.
-/
import TM.Parse.Sem.DM3
import TM.Parse.Sem.Tok

open scoped BigOperators

namespace TM.Parse.Sem.MM

open TM.Parse TM.Parse.Sem

/-- the thirty skeleton tokens -/
def skelL : List ℕ := Q4.digitIds ++ [Q4.spaceId] ++ Q4.signIds ++ Q4.breakIds

theorem skelL_nodup : skelL.Nodup := by decide

theorem mem_of_idxIn {xs : List ℕ} {t i : ℕ} (h : idxIn xs t = some i) : t ∈ xs := by
  have h1 := List.getElem_mem (idxIn_lt h)
  rw [idxIn_get h] at h1
  exact h1

/-- a token whose symbol is a skeleton symbol is one of the thirty -/
theorem mem_skel_of_isSk (x : ℕ) (h : (tokSym x).isSk = true) : x ∈ skelL := by
  unfold skelL
  simp only [List.mem_append, List.mem_singleton]
  unfold tokSym at h
  cases hd : idxIn Q4.digitIds x with
  | some d => exact Or.inl (Or.inl (Or.inl (mem_of_idxIn hd)))
  | none =>
    rw [hd] at h
    try simp only at h
    by_cases hs : x = Q4.spaceId
    · exact Or.inl (Or.inl (Or.inr hs))
    · rw [if_neg hs] at h
      cases hg : idxIn Q4.signIds x with
      | some i => exact Or.inl (Or.inr (mem_of_idxIn hg))
      | none =>
        rw [hg] at h
        try simp only at h
        by_cases hb : x ∈ Q4.breakIds
        · exact Or.inr hb
        · exfalso
          rw [if_neg hb] at h
          split at h
          · split at h <;> simp [Sym.isSk, Sym.code] at h
          · split at h
            · split at h <;> simp [Sym.isSk, Sym.code] at h
            · simp [Sym.isSk, Sym.code] at h

theorem sum_ind_nodup (f : ℕ → ℚ) (x : ℕ) : ∀ S : List ℕ, S.Nodup →
    (S.map fun t => f t * (if x = t then 1 else 0)).sum = if x ∈ S then f x else 0
  | [], _ => by simp
  | a :: S, hn => by
    rw [List.nodup_cons] at hn
    rw [List.map_cons, List.sum_cons, sum_ind_nodup f x S hn.2]
    by_cases hx : x = a
    · subst hx
      simp [hn.1]
    · simp [hx]

/-- **the sum over the skeleton tokens**: a function of the symbol that is 0 off the skeleton symbols -/
theorem skel_sum (g : Sym → ℤ) (hg : ∀ s, s.isSk = false → g s = 0) (x : ℕ) :
    (skelL.map fun t => ((g (tokSym t) : ℤ) : ℚ) * (if x = t then 1 else 0)).sum = (g (tokSym x) : ℚ) := by
  have h := sum_ind_nodup (fun t => ((g (tokSym t) : ℤ) : ℚ)) x skelL skelL_nodup
  try simp only at h
  rw [h]
  split_ifs with hx
  · rfl
  · have hs : (tokSym x).isSk = false := by
      cases hsk : (tokSym x).isSk
      · rfl
      · exact absurd (mem_skel_of_isSk x hsk) hx
    rw [hg _ hs]; simp

/-! ### The roles of layer 1 -/

/-- CLS[p][i] as a function of the symbol -/
def gCls (i : ℕ) (s : Sym) : ℤ :=
  match i with
  | 0 => bI (s.isN = true) | 1 => bI (s.isDig = true) | 2 => bI (s.bitOf 3 = true) | 3 => bI (s.nbitOf 3 = true)
  | 4 => bI (s.bitOf 2 = true) | 5 => bI (s.nbitOf 2 = true) | 6 => bI (s.bitOf 1 = true) | 7 => bI (s.nbitOf 1 = true)
  | 8 => bI (s.bitOf 0 = true) | _ => bI (s.nbitOf 0 = true)

/-- the value of a role after layer 1 as a function of the symbol at its place -/
def g1 : Role → Sym → ℤ
  | .cls _ i => gCls i
  | .br _ => fun s => bI (s = .br)
  | .op _ => fun s => bI (s.isOp = true)
  | .sp _ => fun s => bI (s = .sp)
  | .sg _ => fun s => bI (s.isSg = true)
  | _ => fun _ => 0

/-- the place of a role of layer 1 -/
def p1 : Role → ℕ
  | .cls p _ => p
  | .br p => p
  | .op p => p
  | .sp p => p
  | .sg p => p
  | _ => 0

/-- the token form of a role after layer 1 -/
def mtok1 (r : Role) : TF := skelL.map fun t => (((g1 r (tokSym t) : ℤ) : ℚ), p1 r, t)

def mrole1 (_r : Role) : CE := .zero

theorem gCls_off (i : ℕ) (s : Sym) (hs : s.isSk = false) : gCls i s = 0 := by
  rcases (Sym.not_isSk s).mp hs with ⟨n, rfl⟩ | ⟨n, rfl⟩ | rfl <;>
  · unfold gCls; split <;> simp [bI, Sym.isN, Sym.isDig, Sym.bitOf, Sym.nbitOf, Sym.code]

theorem g1_off (r : Role) (s : Sym) (hs : s.isSk = false) : g1 r s = 0 := by
  cases r with
  | cls p i => exact gCls_off i s hs
  | _ => rcases (Sym.not_isSk s).mp hs with ⟨n, rfl⟩ | ⟨n, rfl⟩ | rfl <;> simp [g1, bI, Sym.isOp, Sym.isSg]

theorem clsVal_g (w : ℕ → Sym) (p i : ℕ) : clsVal w p i = gCls i (w p) :=
  match i with
  | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl | 6 => rfl | 7 => rfl | 8 => rfl | _ + 9 => rfl

theorem roleVal1_g (w : ℕ → Sym) (r : Role) (hr : r.alive 1 = true) : roleVal w 1 r = g1 r (w (p1 r)) := by
  cases r with
  | cls p i => exact clsVal_g w p i
  | br p => rfl
  | op p => rfl
  | sp p => rfl
  | sg p => rfl
  | _ => simp [Role.alive, Role.life] at hr <;> (try split_ifs at hr) <;> simp_all

/-- **the model of layer 1 as token forms** -/
theorem mrole1_eval (win : ℕ → ℕ) (r : Role) (hr : r.alive 1 = true) :
    (scaleZ r : ℚ) * CE.eval (roleU (symWin win) 0) (mrole1 r) + TF.eval (fun p t => win p == t) (mtok1 r) =
      roleVal (symWin win) 1 r := by
  simp only [mrole1, CE.eval, Int.cast_zero, mul_zero, zero_add]
  rw [roleVal1_g _ r hr]
  unfold symWin
  have h := skel_sum (g1 r) (g1_off r) (win (p1 r))
  rw [← h]
  unfold mtok1 TF.eval
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro t _
  simp only [Function.comp, beq_iff_eq]
  try rfl

end TM.Parse.Sem.MM
