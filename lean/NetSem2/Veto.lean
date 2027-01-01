/-
NetSem2.Veto: the only condition on the embedding table that the gates need.
A fixed vector `v` (the veto) is added, scaled by `lam`, to every gate row; the rest of a gate row (`g - lam v`) is small in total size.
Then one inequality per token about `v` alone (`VetoOK`) gives the gate condition of `Quiet2` for every hidden unit at once.
-/
import NetSem2.Quiet2

open scoped BigOperators
open B16 NetSem

namespace NetSem2

variable {V d : ℕ}

/-- the table condition for the veto `v` with margin `Kv`: for every ordinary token `t`,
`sum_c v_c E_tc + (sum_c |v_c E_tc|) / 100 <= -Kv * rho(E_t)` -/
def VetoOK (E : Fin V → Fin d → B16) (ord : Fin V → Prop) (eps : ℝ) (v : Fin d → ℝ) (Kv : ℝ) : Prop :=
  ∀ t, ord t → ∑ c, v c * (E t c).val + (∑ c, |v c * (E t c).val|) / 100 ≤ -Kv * rho eps (E t)

/-- a gate row `g = lam v + e` with `sum |e| <= B` and `200 + 2 d B <= lam Kv` meets the gate condition on every ordinary token -/
theorem gate_of_veto {eps : ℝ} (heps : 0 < eps) {E : Fin V → Fin d → B16} {ord : Fin V → Prop} {v : Fin d → ℝ} {Kv : ℝ}
    (hV : VetoOK E ord eps v Kv) (g : Fin d → B16) (lam B : ℝ) (hlam : 0 ≤ lam)
    (hB : ∑ c, |(g c).val - lam * v c| ≤ B) (hscale : 200 + 2 * d * B ≤ lam * Kv) :
    ∀ t, ord t → ∑ c, (g c).val * (E t c).val + (∑ c, |(g c).val * (E t c).val|) / 100 ≤ -200 * rho eps (E t) := by
  intro t ht
  have hr := rho_pos heps (E t)
  set ρ := rho eps (E t) with hρ
  have hE : ∀ c, |(E t c).val| ≤ d * ρ := fun c => by
    have h := div_rho_le heps (E t) c
    rw [Fintype.card_fin, abs_div, abs_of_pos hr, div_le_iff₀ hr] at h
    exact h
  have h1 : ∀ c, (g c).val * (E t c).val ≤ lam * (v c * (E t c).val) + |(g c).val - lam * v c| * (d * ρ) := by
    intro c
    have e : (g c).val * (E t c).val = lam * (v c * (E t c).val) + ((g c).val - lam * v c) * (E t c).val := by ring
    rw [e]
    have h3 : ((g c).val - lam * v c) * (E t c).val ≤ |(g c).val - lam * v c| * (d * ρ) := by
      calc ((g c).val - lam * v c) * (E t c).val ≤ |((g c).val - lam * v c) * (E t c).val| := le_abs_self _
        _ = |(g c).val - lam * v c| * |(E t c).val| := abs_mul _ _
        _ ≤ |(g c).val - lam * v c| * (d * ρ) := mul_le_mul_of_nonneg_left (hE c) (abs_nonneg _)
    linarith
  have h2 : ∀ c, |(g c).val * (E t c).val| ≤ lam * |v c * (E t c).val| + |(g c).val - lam * v c| * (d * ρ) := by
    intro c
    have e : (g c).val * (E t c).val = lam * (v c * (E t c).val) + ((g c).val - lam * v c) * (E t c).val := by ring
    rw [e]
    have h3 := mul_le_mul_of_nonneg_left (hE c) (abs_nonneg ((g c).val - lam * v c))
    calc |lam * (v c * (E t c).val) + ((g c).val - lam * v c) * (E t c).val|
        ≤ |lam * (v c * (E t c).val)| + |((g c).val - lam * v c) * (E t c).val| := abs_add_le _ _
      _ = lam * |v c * (E t c).val| + |(g c).val - lam * v c| * |(E t c).val| := by
          rw [abs_mul lam, abs_of_nonneg hlam, abs_mul ((g c).val - lam * v c)]
      _ ≤ lam * |v c * (E t c).val| + |(g c).val - lam * v c| * (d * ρ) := by linarith
  have s1 : ∑ c, (g c).val * (E t c).val ≤ lam * ∑ c, v c * (E t c).val + (∑ c, |(g c).val - lam * v c|) * (d * ρ) := by
    calc ∑ c, (g c).val * (E t c).val ≤ ∑ c, (lam * (v c * (E t c).val) + |(g c).val - lam * v c| * (d * ρ)) :=
          Finset.sum_le_sum fun c _ => h1 c
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  have s2 : ∑ c, |(g c).val * (E t c).val| ≤ lam * ∑ c, |v c * (E t c).val| + (∑ c, |(g c).val - lam * v c|) * (d * ρ) := by
    calc ∑ c, |(g c).val * (E t c).val| ≤ ∑ c, (lam * |v c * (E t c).val| + |(g c).val - lam * v c| * (d * ρ)) :=
          Finset.sum_le_sum fun c _ => h2 c
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  have hv := hV t ht
  have hB0 : 0 ≤ B := le_trans (Finset.sum_nonneg fun _ _ => abs_nonneg _) hB
  have hd0 : (0:ℝ) ≤ d := by positivity
  have h3 : (∑ c, |(g c).val - lam * v c|) * (d * ρ) ≤ B * (d * ρ) := mul_le_mul_of_nonneg_right hB (by positivity)
  have h4 : lam * (∑ c, v c * (E t c).val + (∑ c, |v c * (E t c).val|) / 100) ≤ lam * (-Kv * ρ) :=
    mul_le_mul_of_nonneg_left hv hlam
  have h5 : (200 + 2 * d * B) * ρ ≤ lam * Kv * ρ := mul_le_mul_of_nonneg_right hscale hr.le
  have h6 : 0 ≤ (d:ℝ) * B * ρ := by positivity
  nlinarith

end NetSem2
