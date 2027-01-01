/-
M3.AttnZero: the requested attention clause "zero values near the top give zero" (stated at the level of values: the bits of a zero
computed by a matrix product are not fixed by the contract), and the lemma that turns score bounds by classes into its hypotheses.
The clause is the field `attn_zero` of contract v3 (`Kernel.Ok3`); `AttnZero.of_ok3` extracts it, so no theorem carries it as a
hypothesis.
-/
import NetSem2.Contract3

open scoped BigOperators
open B16 NetSem

namespace NetSem2.M3

variable {K : Kernel} {m0 Tmax : ℕ}

/-- if every visible position whose score is within 200 of the top score `js` carries value 0 in coordinate f, the output is 0 there
(same preconditions as the clause `attn_near` of contract v3) -/
structure AttnZero (K : Kernel) (m0 Tmax : ℕ) : Prop where
  zero : ∀ {T H : ℕ} {κ : Type} [Fintype κ] (q k v : Fin H → Fin T → κ → B16), Fintype.card κ = 2 * m0 →
    Fintype.card κ ≤ 1024 → T ≤ Tmax →
    (∀ a j f, (q a j f).fin ∧ |(q a j f).val| ≤ (2:ℝ) ^ (40:ℤ)) → (∀ a j f, (k a j f).fin ∧ |(k a j f).val| ≤ (2:ℝ) ^ (40:ℤ)) →
    (∀ a j f, (v a j f).fin ∧ |(v a j f).val| ≤ (2:ℝ) ^ (100:ℤ)) →
    ∀ (a : Fin H) (p js : Fin T), js ≤ p → (∀ j ≤ p, ∑ f, |(q a p f).val * (k a j f).val| ≤ 4096 * Real.sqrt (Fintype.card κ)) →
    (∀ j ≤ p, score (q a p) (k a j) ≤ score (q a p) (k a js)) →
    ∀ f, (∀ j ≤ p, score (q a p) (k a js) < score (q a p) (k a j) + 200 → (v a j f).val = 0) →
      (K.attn q k v a p f).fin ∧ (K.attn q k v a p f).val = 0

/-- the clause is the field `attn_zero` of contract v3 -/
theorem AttnZero.of_ok3 {eps base : ℝ} {Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}
    (hK : K.Ok3 eps base m0 Tmax Pmax Ws Ns) : AttnZero K m0 Tmax :=
  ⟨hK.attn_zero⟩

/-- zero output from score bounds by classes: the positions of a set F all carry value 0 in coordinate f and score at least Lf, one of
them is visible, and every visible position outside F scores at least 200 below Lf -/
theorem zero_of_scores (hZ : AttnZero K m0 Tmax) {T H : ℕ} {κ : Type} [Fintype κ] (q k v : Fin H → Fin T → κ → B16)
    (hc : Fintype.card κ = 2 * m0) (hc2 : Fintype.card κ ≤ 1024) (hT : T ≤ Tmax)
    (hq : ∀ a j f, (q a j f).fin ∧ |(q a j f).val| ≤ (2:ℝ) ^ (40:ℤ)) (hk : ∀ a j f, (k a j f).fin ∧ |(k a j f).val| ≤ (2:ℝ) ^ (40:ℤ))
    (hv : ∀ a j f, (v a j f).fin ∧ |(v a j f).val| ≤ (2:ℝ) ^ (100:ℤ)) (a : Fin H) (p : Fin T)
    (hsz : ∀ j ≤ p, ∑ f, |(q a p f).val * (k a j f).val| ≤ 4096 * Real.sqrt (Fintype.card κ))
    (F : Fin T → Prop) (Lf : ℝ) (j0 : Fin T) (hj0 : j0 ≤ p) (hF0 : F j0) (hFlo : ∀ j ≤ p, F j → Lf ≤ score (q a p) (k a j))
    (hout : ∀ j ≤ p, ¬ F j → score (q a p) (k a j) + 200 ≤ Lf) (f : κ) (hFv : ∀ j ≤ p, F j → (v a j f).val = 0) :
    (K.attn q k v a p f).fin ∧ (K.attn q k v a p f).val = 0 := by
  classical
  obtain ⟨js, hjs, hmax⟩ : ∃ js : Fin T, js ≤ p ∧ ∀ j ≤ p, score (q a p) (k a j) ≤ score (q a p) (k a js) := by
    have hne : (Finset.univ.filter fun j : Fin T => j ≤ p).Nonempty := ⟨p, by simp⟩
    obtain ⟨js, hmem, hmx⟩ := Finset.exists_max_image _ (fun j => score (q a p) (k a j)) hne
    exact ⟨js, (Finset.mem_filter.mp hmem).2, fun j hj => hmx j (by simp [hj])⟩
  refine hZ.zero q k v hc hc2 hT hq hk hv a p js hjs hsz hmax f ?_
  intro j hj hlt
  by_cases hFj : F j
  · exact hFv j hj hFj
  · exfalso
    have h1 := hout j hj hFj
    have h2 := hFlo j0 hj0 hF0
    have h3 := hmax j0 hj0
    linarith

end NetSem2.M3
