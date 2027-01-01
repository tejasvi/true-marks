/-
TM.Look.QKNorm: exact values of a norm from bounds on the scale (contract v3's tight norm clause and a window around a bf16
number), and the normalised MARK row after layer 10 (16 times every entry, TM.Parse.Norm16).
-/
import TM.Look.Inner
import TM.Look.P11Quiet
import TM.Parse.Norm16

set_option maxRecDepth 100000

open scoped BigOperators
open NetSem NetSem2 B16

namespace TM.Look

variable {K : Kernel} {eps base : ℝ} {m0 Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}

/-- **an exact normalised entry from a window**: if every number within 2^-16 (relative) of x_c / rho lies within half the gap
around the bf16 number b, the tight norm clause gives exactly b -/
theorem rms_window (hK : K.Ok3 eps base m0 Tmax Pmax Ws Ns) {I κ : Type} [Fintype κ] (x : I → κ → B16) (i : I) (c : κ)
    (hn : Sz2 Ns (Fintype.card κ)) (hx : ∀ c, (x i c).fin) (hxb : ∀ c, |(x i c).val| ≤ (2:ℝ) ^ (56:ℤ))
    (hne : (2:ℝ) ^ (-126:ℤ) ≤ |(x i c).val / rho eps (x i)|) {b : B16} (hb : b.fin) (hex : 2 ≤ b.ex)
    (hwin : ∀ s : ℝ, |s - (x i c).val / rho eps (x i)| ≤ (2:ℝ) ^ (-16:ℤ) * |(x i c).val / rho eps (x i)| →
      2 * |s - b.val| < lgap b * (2:ℝ) ^ (-133:ℤ)) :
    (K.rms x i c).val = b.val := by
  obtain ⟨t, ht, hr⟩ := hK.rms_tight x i hn hx hxb c hne
  exact round_known hb hex hr (hwin t ht)

/-- a window from an interval: if x_c / rho lies in [A, B] and the interval widened by 2^-16 of its size lies within half the
gap around b -/
theorem window_of_interval {v : ℝ} {b : B16} {A B M : ℝ} (hA : A ≤ v) (hB : v ≤ B) (hM : |v| ≤ M)
    (h1 : 2 * (b.val - (A - (2:ℝ) ^ (-16:ℤ) * M)) < lgap b * (2:ℝ) ^ (-133:ℤ))
    (h2 : 2 * ((B + (2:ℝ) ^ (-16:ℤ) * M) - b.val) < lgap b * (2:ℝ) ^ (-133:ℤ)) :
    ∀ s : ℝ, |s - v| ≤ (2:ℝ) ^ (-16:ℤ) * |v| → 2 * |s - b.val| < lgap b * (2:ℝ) ^ (-133:ℤ) := by
  intro s hs
  have h16 : (0:ℝ) < (2:ℝ) ^ (-16:ℤ) := by positivity
  have hs' : |s - v| ≤ (2:ℝ) ^ (-16:ℤ) * M := hs.trans (mul_le_mul_of_nonneg_left hM h16.le)
  rw [abs_le] at hs'
  rcases le_total s b.val with h | h
  · rw [abs_of_nonpos (by linarith)]; linarith
  · rw [abs_of_nonneg (by linarith)]; linarith

/-- the anchors of the interface are those of TM.Parse -/
theorem anc_eq : TM.Parse.anc = Q4.anchors := rfl

/-- the anchors are no copy or payload column -/
theorem anc_not_copy : Q4.anchors.all (fun a => !(Q4.colCopy.contains a) && !(payloadCols.contains a)) = true := by
  decide

/-- **the normalised MARK row after layer 10 is 16 times the row** (with weight 1): the row keeps the anchors, and its squares
off the anchors are at most those of the row after the parse -/
theorem mark10_norm16 (hK : K.Ok3 (1 / 1000000) base m0 Tmax Pmax Ws Ns) (hd : Sz2 Ns 2560)
    {w : Fin 2560 → B16} (hw : ∀ c, (w c).fin ∧ (w c).val = 1) {pl : Option (TM.System1.Line Nm)} {T : ℕ}
    (x y : Fin T → Fin dq → B16) (p : Fin T) (hP : ParseRow pl (x p)) (hM : Mark10 (x p) (y p)) (c : Fin 2560) :
    (K.norm w y p c).fin ∧ ((y p c).val = 0 → (K.norm w y p c).val = 0) ∧
      (∀ b : B16, b.fin → 2 ≤ b.ex → (y p c).val * 16 = b.val → (K.norm w y p c).val = b.val) := by
  have hanc : ∀ c : Fin 2560, c.val ∈ TM.Parse.anc → (y p c).val = 1 := by
    intro c hc
    have hc' : c.val ∈ Q4.anchors := hc
    have h := List.all_eq_true.mp anc_not_copy c.val hc'
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [hM.keep c (by simpa using h.1) (by simpa using h.2)]
    have := hP.anchors c.val hc'
    rwa [L11.at'_fin] at this
  have hS : TM.Parse.restSq (y p) ≤ 356 / 10000 := by
    refine le_trans ?_ hP.budget
    unfold TM.Parse.restSq normRest
    refine Finset.sum_le_sum fun c _ => ?_
    rw [anc_eq]
    split_ifs with hc
    · exact le_rfl
    · by_cases he : c.val ∈ Q4.colCopy ∨ c.val ∈ payloadCols
      · rw [hM.erased c he, zero_pow two_ne_zero]; exact sq_nonneg _
      · push Not at he
        rw [hM.keep c he.1 he.2]
  exact TM.Parse.norm16 hK rfl hd hw y p (hM.fin) hanc hS c

end TM.Look
