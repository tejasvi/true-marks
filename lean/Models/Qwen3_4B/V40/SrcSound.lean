/-
Models.Qwen3_4B.V40.SrcSound: the soundness of the source-column check (`srcChk`), and the step from the chunks of a table to
every row of it (as Cert.tbl_ok does for `Cert.allChkFrom`).
-/
import Models.Qwen3_4B.V40.Src
import Cert.Assemble

set_option maxRecDepth 100000

open scoped BigOperators
open B16 NetSem

namespace Models.Qwen3_4B.V40

/-- every row of the table that is not skipped passes `srcChk`, if every chunk passed -/
theorem tblSrc_ok {R V : Nat} {skip : List Nat} {chunks : List (List Nat)} (hR : 0 < R) (hlen : V ≤ R * chunks.length)
    (h : Cert.AllIdx (fun k L => srcAllFrom skip (R * k) L = true ∧ min R (V - R * k) ≤ L.length) 0 chunks)
    (t : Nat) (ht : t < V) (hs : t ∉ skip) : srcChk (Cert.tblRow chunks R t) = true := by
  have hk : t / R < chunks.length := by
    rw [Nat.div_lt_iff_lt_mul hR]; rw [Nat.mul_comm] at hlen; omega
  obtain ⟨h1, h2⟩ := Cert.AllIdx.get chunks 0 h (t / R) hk
  rw [zero_add] at h1 h2
  have hmod : t % R < R := Nat.mod_lt _ hR
  have hdm : R * (t / R) + t % R = t := Nat.div_add_mod t R
  have hi : t % R < (chunks.getD (t / R) []).length := by
    refine lt_of_lt_of_le ?_ h2
    rw [lt_min_iff]; exact ⟨hmod, by omega⟩
  exact srcAllFrom_spec _ _ h1 (t % R) hi (by rw [hdm]; exact hs)

theorem two_pow_m133_sq : ((2:ℝ) ^ (-133:ℤ)) ^ 2 = (2:ℝ) ^ (-266:ℤ) := by
  rw [← zpow_natCast, ← zpow_mul]; norm_num

theorem two_pow_266_mul : (2:ℝ) ^ (266:ℕ) * (2:ℝ) ^ (-266:ℤ) = 1 := by
  rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]; norm_num

/-- **the source-column check is sound**: a row that passes it has every entry in the source columns at most 6 rho in size,
with eps = 10^-6 -/
theorem srcChk_sound {P : Nat} (h : srcChk P = true) (c : Fin 2560) (hc : c.val ∈ srcCols) :
    |(Cert.rowE P 2560 c).val| ≤ 6 * rho (1 / 1000000) (Cert.rowE P 2560) := by
  unfold srcChk at h
  simp only [Bool.and_eq_true, Nat.beq_eq, List.all_eq_true, Nat.ble_eq] at h
  obtain ⟨-, hall⟩ := h
  have hcc := hall c.val hc
  set B := ∑ c ∈ Finset.range 2560, Cert.bad (Cert.fld P c) (Cert.fld 0 c) with hB
  set Z := ∑ c ∈ Finset.range 2560, Cert.magOf (Cert.fld P c) * Cert.magOf (Cert.fld P c) with hZ
  have hX : ∑ c ∈ Finset.range 2560, Cert.pp (Cert.fld P c) (Cert.fld 0 c) = 0 := by
    apply Finset.sum_eq_zero; intro c _
    unfold Cert.pp Cert.fld; simp
  have hY : ∑ c ∈ Finset.range 2560, Cert.pn (Cert.fld P c) (Cert.fld 0 c) = 0 := by
    apply Finset.sum_eq_zero; intro c _
    unfold Cert.pn Cert.fld; simp
  have hr : Cert.rowGo 10 P 0 0 = B + 2 ^ 1536 * Z := by
    rw [Cert.rowGo_parts, show 256 * 10 = 2560 from rfl, hX, hY, ← hB, ← hZ]; ring
  have hB2 : B < 2 ^ 1536 := by
    have hB1 : B ≤ 2560 := by
      calc B ≤ ∑ _c ∈ Finset.range 2560, 1 := Finset.sum_le_sum fun c _ => by unfold Cert.bad; split_ifs <;> omega
        _ = 2560 := by simp
    exact lt_of_le_of_lt hB1 (lt_of_lt_of_le (by norm_num : 2560 < 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) (by norm_num)))
  have hS : Cert.rowGo 10 P 0 0 / 2 ^ 1536 = Z := by
    rw [hr, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hB2, zero_add]
  rw [hS] at hcc
  -- real numbers
  have hval : ∀ c : Fin 2560, (Cert.rowE P 2560 c).val ^ 2 = (Cert.magOf (Cert.fld P c) : ℝ) ^ 2 * (2:ℝ) ^ (-266:ℤ) := by
    intro c
    rw [← sq_abs, Cert.abs_val_rowE, mul_pow, two_pow_m133_sq]
  have hsum : ∑ c : Fin 2560, (Cert.rowE P 2560 c).val ^ 2 = (Z : ℝ) * (2:ℝ) ^ (-266:ℤ) := by
    rw [Finset.sum_congr rfl (fun c _ => hval c), ← Finset.sum_mul]
    refine congrArg (fun x : ℝ => x * (2:ℝ) ^ (-266:ℤ)) ?_
    rw [hZ, Nat.cast_sum, ← Fin.sum_univ_eq_sum_range (fun c => ((Cert.magOf (Cert.fld P c) * Cert.magOf (Cert.fld P c) : ℕ) : ℝ))]
    apply Finset.sum_congr rfl
    intro c _
    push_cast
    ring
  have hrho : rho (1 / 1000000) (Cert.rowE P 2560) = Real.sqrt ((Z : ℝ) * (2:ℝ) ^ (-266:ℤ) / 2560 + 1 / 1000000) := by
    unfold rho
    rw [hsum, Fintype.card_fin, Nat.cast_ofNat]
  have hm : (2560 * 1000000 : ℝ) * ((Cert.magOf (Cert.fld P c.val) : ℝ) * (Cert.magOf (Cert.fld P c.val) : ℝ)) ≤
      36 * 1000000 * (Z : ℝ) + 36 * 2560 * (2:ℝ) ^ (266:ℕ) := by exact_mod_cast hcc
  have hp : (0:ℝ) ≤ (2:ℝ) ^ (-266:ℤ) := by positivity
  have h3 := mul_le_mul_of_nonneg_right hm hp
  have h4 : (36 * 1000000 * (Z : ℝ) + 36 * 2560 * (2:ℝ) ^ (266:ℕ)) * (2:ℝ) ^ (-266:ℤ) =
      36 * 1000000 * (Z : ℝ) * (2:ℝ) ^ (-266:ℤ) + 36 * 2560 := by
    rw [add_mul, mul_assoc (36 * 2560 : ℝ), two_pow_266_mul, mul_one]
  rw [h4] at h3
  have key : (Cert.rowE P 2560 c).val ^ 2 ≤ 36 * ((Z : ℝ) * (2:ℝ) ^ (-266:ℤ) / 2560 + 1 / 1000000) := by
    rw [hval c]
    linarith
  rw [hrho]
  have h6 : 6 * Real.sqrt ((Z : ℝ) * (2:ℝ) ^ (-266:ℤ) / 2560 + 1 / 1000000) =
      Real.sqrt (36 * ((Z : ℝ) * (2:ℝ) ^ (-266:ℤ) / 2560 + 1 / 1000000)) := by
    rw [Real.sqrt_mul (by norm_num), show Real.sqrt 36 = 6 by rw [show (36:ℝ) = 6 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)]
  rw [h6, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt key

end Models.Qwen3_4B.V40
