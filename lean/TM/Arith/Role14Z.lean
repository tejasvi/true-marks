/-
TM.Arith.Role14Z: the role link of layer 14 at the codes after layer 13 (piece (a) of lemma G). At a held line and at a line
not held (with the arithmetic's columns 0), the codes z1 z lie in the ranges of layer 14's argument blocks (`range14_held`,
from the ranges of TM.Arith.Sem.PRange; `range14_mal`, where every output of layer 13 is 0), so the tables of layer 14 write
A2's outputs: for every column o, the sum over the tables of `tabSum (-14) T (z1 z) o` is `LinZ.coef (a2list (z1 z)) o`
(`role14_held`, `role14_mal`; the tables' checks are TM.Arith.Data.allOK14).
-/
import TM.Arith.Role14
import TM.Arith.Sem.PRange
import TM.Arith.Data.Ok14

open TM.System1

namespace TM.Arith

open TM TM.Arith.Data TM.Arith.Sem

/-- each comparison pair is an entry of `cmpPairs` -/
theorem r14_pair (p : ℕ) (hp : p < 3) : ∃ P ∈ cmpPairs, P.2.2 = r14cmp p := by
  interval_cases p
  · exact ⟨(.v2, .slot 2, colCmpV2s2), by simp [cmpPairs], rfl⟩
  · exact ⟨(.v1, .slot 2, colCmpV1s2), by simp [cmpPairs], rfl⟩
  · exact ⟨(.slot 0, .slot 1, colCmps0s1), by simp [cmpPairs], rfl⟩

/-- **the ranges at a held line** -/
theorem range14_held {L : Line Nm} {lk : Fin 14 → Option ℕ} {z : ℕ → ℤ} (hz : IfaceZ L lk z) (hok : lineOk L = true)
    (hsm : ∀ s v, lk s = some v → v < 10 ^ 9) (har : ∀ c ∈ Q4.colArith, z c = 0) : Range14 (z1 z) where
  xB i hi b hb := by
    rw [show r14xb i b = (colXB.getD i []).getD b 0 from rfl, z1_arith0 har (mem_a1_xB z hi hb)]
    exact r1_xB hz _ _
  xX i hi := by rw [z1_arith0 har (mem_a1_xX z hi)]; exact r1_xX hz hok hsm hi
  xL i hi := by rw [z1_arith0 har (mem_a1_xL z hi)]; exact r1_xL hz hok hsm hi
  zs i hi := by rw [z1_arith0 har (mem_a1_zs z hi)]; exact r1_zs hz hok hsm hi
  t j hj := by
    interval_cases j
    · rw [show r14cutX 0 = colTs1 from rfl, z1_arith0 har (mem_a1_t1 z)]; exact r1_t hz hok hsm _
    · rw [show r14cutX 1 = colTV1 from rfl, z1_arith0 har (mem_a1_tv1 z)]; exact r1_t hz hok hsm _
    · rw [show r14cutX 2 = colTV2 from rfl, z1_arith0 har (mem_a1_tv2 z)]; exact r1_t hz hok hsm _
  t2 := by rw [z1_arith0 har (mem_a1_t2 z)]; exact r1_t hz hok hsm _
  lt p hp g hg := by
    obtain ⟨P, hP, hP2⟩ := r14_pair p hp
    rw [show r14ltc p g = ((r14cmp p).getD g (0, 0)).1 from rfl, ← hP2, z1_arith0 har (mem_a1_lt z hP hg)]
    exact r1_lt hz _ _ _
  eq p hp g hg := by
    obtain ⟨P, hP, hP2⟩ := r14_pair p hp
    rw [show r14eqc p g = ((r14cmp p).getD g (0, 0)).2 from rfl, ← hP2, z1_arith0 har (mem_a1_eq z hP hg)]
    exact r1_eq hz _ _ _

/-- **the ranges at a line not held**: every output of layer 13 is 0 -/
theorem range14_mal {z : ℕ → ℤ} (hz : MalZ z) (har : ∀ c ∈ Q4.colArith, z c = 0) : Range14 (z1 z) := by
  have h0 : ∀ {c : ℕ} {v : ℤ}, (c, v) ∈ a1list z → z1 z c = 0 := by
    intro c v h
    rw [z1_wf0 hz.wf]
    exact har c (a1cols_arith c (mem_a1cols h))
  refine ⟨fun i hi b hb => Or.inl (h0 (mem_a1_xB z hi hb)), fun i hi => ?_, fun i hi => ?_, fun i hi => ?_,
    fun j hj => ?_, ?_, fun p hp g hg => ?_, fun p hp g hg => ?_⟩
  · rw [h0 (mem_a1_xX z hi), abs_zero]; exact hM_nonneg hi
  · rw [h0 (mem_a1_xL z hi), abs_zero]; have := hM_nonneg hi; linarith
  · rw [h0 (mem_a1_zs z hi), abs_zero]; have := hM_nonneg hi; linarith
  · interval_cases j
    · rw [show r14cutX 0 = colTs1 from rfl, h0 (mem_a1_t1 z)]; norm_num
    · rw [show r14cutX 1 = colTV1 from rfl, h0 (mem_a1_tv1 z)]; norm_num
    · rw [show r14cutX 2 = colTV2 from rfl, h0 (mem_a1_tv2 z)]; norm_num
  · rw [h0 (mem_a1_t2 z)]; norm_num
  · obtain ⟨P, hP, hP2⟩ := r14_pair p hp
    left
    rw [show r14ltc p g = ((r14cmp p).getD g (0, 0)).1 from rfl, ← hP2]
    exact h0 (mem_a1_lt z hP hg)
  · obtain ⟨P, hP, hP2⟩ := r14_pair p hp
    left
    rw [show r14eqc p g = ((r14cmp p).getD g (0, 0)).2 from rfl, ← hP2]
    exact h0 (mem_a1_eq z hP hg)

/-- **the role link of layer 14 at a held line**: the tables of layer 14 write A2's outputs at the codes after layer 13 -/
theorem role14_held {L : Line Nm} {lk : Fin 14 → Option ℕ} {z : ℕ → ℤ} (hz : IfaceZ L lk z) (hok : lineOk L = true)
    (hsm : ∀ s v, lk s = some v → v < 10 ^ 9) (har : ∀ c ∈ Q4.colArith, z c = 0) (o : ℕ) :
    (tables14.map fun T => tabSum (-14) T (z1 z) o).sum = LinZ.coef (a2list (z1 z)) o :=
  role14 allOK14 (range14_held hz hok hsm har) o

/-- **the role link of layer 14 at a line not held** -/
theorem role14_mal {z : ℕ → ℤ} (hz : MalZ z) (har : ∀ c ∈ Q4.colArith, z c = 0) (o : ℕ) :
    (tables14.map fun T => tabSum (-14) T (z1 z) o).sum = LinZ.coef (a2list (z1 z)) o :=
  role14 allOK14 (range14_mal hz har) o

/-- `On14` at a held line -/
theorem on14_held {L : Line Nm} {lk : Fin 14 → Option ℕ} {z : ℕ → ℤ} (hz : IfaceZ L lk z) (hok : lineOk L = true)
    (hsm : ∀ s v, lk s = some v → v < 10 ^ 9) (har : ∀ c ∈ Q4.colArith, z c = 0) : On14 (z1 z) :=
  on14_of_range (range14_held hz hok hsm har)

/-- `On14` at a line not held -/
theorem on14_mal {z : ℕ → ℤ} (hz : MalZ z) (har : ∀ c ∈ Q4.colArith, z c = 0) : On14 (z1 z) :=
  on14_of_range (range14_mal hz har)

end TM.Arith

#print axioms TM.Arith.role14_held
#print axioms TM.Arith.role14_mal
