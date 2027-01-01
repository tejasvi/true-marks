/-
TM.Look.Heads: the two ways a look-up head of layer LL may end, from the machine contract (`Kernel.Ok3`).

* `attn_pick_of_levels` (a name with a record): the record js scores at least `lo`, every other position j up to the MARK p
  scores at most `up j`, and `up j + 200 ≤ lo`: the head returns the record's value exactly (attn_pick).
* `attn_zero_of_far` (a name without a record): some position p0 up to the MARK (the MARK itself in the design) scores at least
  200 more than every position whose value is not 0 in component f: the head returns 0 in that component (attn_zero, with the
  top-scoring position as the reference; positions whose value is 0, such as the other MARKs, may score as high as p0 or higher).
* `HeadOK`: the shared conditions of the attention clauses (head size, length, finite and bounded tables).
-/
import NetSem2.Contract3

open scoped BigOperators
open B16 NetSem

namespace TM.Look

variable {K : Kernel} {eps base : ℝ} {m0 Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}

/-- the conditions that every attention clause of the contract shares: the head size, the length of the text, and finite
queries, keys and values within the clause's bounds -/
structure HeadOK (m0 Tmax : ℕ) {T H : ℕ} {κ : Type} [Fintype κ] (q k v : Fin H → Fin T → κ → B16) : Prop where
  card : Fintype.card κ = 2 * m0
  card_le : Fintype.card κ ≤ 1024
  len : T ≤ Tmax
  q_ok : ∀ a j f, (q a j f).fin ∧ |(q a j f).val| ≤ (2:ℝ) ^ (40:ℤ)
  k_ok : ∀ a j f, (k a j f).fin ∧ |(k a j f).val| ≤ (2:ℝ) ^ (40:ℤ)
  v_ok : ∀ a j f, (v a j f).fin ∧ |(v a j f).val| ≤ (2:ℝ) ^ (100:ℤ)

/-- **A name with a record**: the record js leads every other position up to the MARK p by 200 score units (each position j
below its own bound `up j`, every bound 200 below the record's floor `lo`), so the head returns the record's value exactly -/
theorem attn_pick_of_levels (hK : K.Ok3 eps base m0 Tmax Pmax Ws Ns) {T H : ℕ} {κ : Type} [Fintype κ]
    {q k v : Fin H → Fin T → κ → B16} (hh : HeadOK m0 Tmax q k v) (a : Fin H) (p js : Fin T) (hjs : js ≤ p)
    (hsize : ∀ j ≤ p, ∑ f, |(q a p f).val * (k a j f).val| ≤ 4096 * Real.sqrt (Fintype.card κ))
    {lo : ℝ} (up : Fin T → ℝ) (hlo : lo ≤ score (q a p) (k a js))
    (hup : ∀ j ≤ p, j ≠ js → score (q a p) (k a j) ≤ up j) (hlead : ∀ j ≤ p, j ≠ js → up j + 200 ≤ lo)
    (f : κ) (hv : Nrm (v a js f)) :
    (K.attn q k v a p f).fin ∧ (K.attn q k v a p f).val = (v a js f).val :=
  hK.attn_pick q k v hh.card hh.card_le hh.len hh.q_ok hh.k_ok hh.v_ok a p js hjs hsize
    (fun j hj hne => by linarith [hup j hj hne, hlead j hj hne]) f hv

/-- **A name without a record**: some position p0 up to the MARK p leads by 200 every position whose value is not 0 in the
component f, so the head returns 0 there.  The reference of the contract's clause is the top-scoring position, which may be p0
or a position of value 0 (another MARK) that scores even higher. -/
theorem attn_zero_of_far (hK : K.Ok3 eps base m0 Tmax Pmax Ws Ns) {T H : ℕ} {κ : Type} [Fintype κ]
    {q k v : Fin H → Fin T → κ → B16} (hh : HeadOK m0 Tmax q k v) (a : Fin H) (p p0 : Fin T) (hp0 : p0 ≤ p)
    (hsize : ∀ j ≤ p, ∑ f, |(q a p f).val * (k a j f).val| ≤ 4096 * Real.sqrt (Fintype.card κ)) (f : κ)
    (hfar : ∀ j ≤ p, (v a j f).val ≠ 0 → score (q a p) (k a j) + 200 ≤ score (q a p) (k a p0)) :
    (K.attn q k v a p f).fin ∧ (K.attn q k v a p f).val = 0 := by
  obtain ⟨js, hjs, htop⟩ := Finset.exists_max_image (Finset.univ.filter fun j : Fin T => j ≤ p)
    (fun j => score (q a p) (k a j)) ⟨p, by simp⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hjs htop
  refine hK.attn_zero q k v hh.card hh.card_le hh.len hh.q_ok hh.k_ok hh.v_ok a p js hjs hsize htop f ?_
  intro j hj hclose
  by_contra hne
  have h1 := hfar j hj hne
  have h2 := htop p0 hp0
  linarith

/-- the present case with the levels of a classification of the positions: every position of kind c (other than the record)
scores at most `lvl c`, and every level is 200 below the record's floor -/
theorem attn_pick_of_kinds (hK : K.Ok3 eps base m0 Tmax Pmax Ws Ns) {T H : ℕ} {κ : Type} [Fintype κ]
    {q k v : Fin H → Fin T → κ → B16} (hh : HeadOK m0 Tmax q k v) (a : Fin H) (p js : Fin T) (hjs : js ≤ p)
    (hsize : ∀ j ≤ p, ∑ f, |(q a p f).val * (k a j f).val| ≤ 4096 * Real.sqrt (Fintype.card κ))
    {C : Type} (kind : Fin T → C) (lvl : C → ℝ) {lo : ℝ} (hlo : lo ≤ score (q a p) (k a js))
    (hup : ∀ j ≤ p, j ≠ js → score (q a p) (k a j) ≤ lvl (kind j)) (hlead : ∀ c, lvl c + 200 ≤ lo)
    (f : κ) (hv : Nrm (v a js f)) :
    (K.attn q k v a p f).fin ∧ (K.attn q k v a p f).val = (v a js f).val :=
  attn_pick_of_levels hK hh a p js hjs hsize (fun j => lvl (kind j)) hlo hup (fun j _ _ => hlead (kind j)) f hv

/-- the absent case with the levels of a classification: every position of a kind whose value is not 0 scores at most its
level, and every such level is 200 below the floor of p0 -/
theorem attn_zero_of_kinds (hK : K.Ok3 eps base m0 Tmax Pmax Ws Ns) {T H : ℕ} {κ : Type} [Fintype κ]
    {q k v : Fin H → Fin T → κ → B16} (hh : HeadOK m0 Tmax q k v) (a : Fin H) (p p0 : Fin T) (hp0 : p0 ≤ p)
    (hsize : ∀ j ≤ p, ∑ f, |(q a p f).val * (k a j f).val| ≤ 4096 * Real.sqrt (Fintype.card κ)) (f : κ)
    {C : Type} (kind : Fin T → C) (lvl : C → ℝ) (zeroKind : C → Prop) {lo : ℝ}
    (hlo : lo ≤ score (q a p) (k a p0))
    (hzero : ∀ j ≤ p, zeroKind (kind j) → (v a j f).val = 0)
    (hup : ∀ j ≤ p, ¬ zeroKind (kind j) → score (q a p) (k a j) ≤ lvl (kind j))
    (hlead : ∀ c, ¬ zeroKind c → lvl c + 200 ≤ lo) :
    (K.attn q k v a p f).fin ∧ (K.attn q k v a p f).val = 0 := by
  refine attn_zero_of_far hK hh a p p0 hp0 hsize f fun j hj hv => ?_
  have hz : ¬ zeroKind (kind j) := fun hz => hv (hzero j hj hz)
  linarith [hup j hj hz, hlead (kind j) hz]

end TM.Look
