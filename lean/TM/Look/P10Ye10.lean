/-
TM.Look.P10Ye10: **layer 10 at a YES or GIVEN row whose position before is no MARK** (`yes_after_other`): the row after the
layer is `Yes10` with no record.  The copied source entries are at most 8 in size after the norm (at an ordinary token the host
fact srcMax, at most 6 rho; at YES and GIVEN the row PYES, at most 6.8 rho, a kernel check), so every copy is at most
8 x 2^-47 = 2^-44, the MLP writes nothing (TM.Look.P10Ye7.mlp_bound_yes), and the row keeps its copies.
-/
import TM.Look.P10Ye9

set_option maxRecDepth 100000
set_option exponentiation.threshold 600

open scoped BigOperators
open B16 NetSem NetSem2 TM.System1

namespace TM.Look.P10A

open Cert NetSem2.M3 TM.Look.P10C Models.Qwen3_4B TM.Look.P10M TM.Look.Data.PY TM.Look.P10Y

/-- every entry of PYES is at most 6.8 times PYES's bracket scale R / 2^40 -/
theorem chk_pyes_small : pyesBits.all (fun b => decide (|iv b| * 2 ^ 40 * 10 ≤ 68 * pyesR * 2 ^ 133)) = true := by
  decide +kernel

attribute [local irreducible] TM.Look.Data.PY.pyesBits TM.Look.Data.PY.pyesHat TM.Look.Data.PY.pyesBad

/-- a normalised entry whose row entry is at most B rho in size is at most B (1 + 1/200) + 2^-134 -/
theorem norm_le_of {K : Kernel} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ} (hK : K.Ok2 (1 / 1000000) 64 4096 Ws Ns)
    (hd : Sz2 Ns 2560) {T : ℕ} (x : Fin T → Fin 2560 → B16) (j : Fin T) (hxb : ∀ c, (x j c).fin ∧ |(x j c).val| ≤ 2 ^ 20)
    (c : Fin 2560) {B : ℝ} (hB : |(x j c).val| ≤ B * rho (1 / 1000000) (x j)) :
    |(K.norm TM.Look.A10.n1 x j c).val| ≤ B * (201 / 200) + (2:ℝ) ^ (-134:ℤ) := by
  have h := ord_norm2 hK (by norm_num) (w := TM.Look.A10.n1) (fun c => Cert.bv_one) (by norm_num) hd x j hxb c
  have hρ : 0 < rho (1 / 1000000) (x j) := rho_pos (by norm_num) (x j)
  have hq : |(x j c).val / rho (1 / 1000000) (x j)| ≤ B := by
    rw [abs_div, abs_of_pos hρ, div_le_iff₀ hρ]; exact hB
  have h2 := h.2.2
  have h3 := abs_sub_abs_le_abs_sub (K.norm TM.Look.A10.n1 x j c).val ((x j c).val / rho (1 / 1000000) (x j))
  linarith

set_option maxHeartbeats 8000000 in
/-- **layer 10 at a YES or GIVEN row whose position before is no MARK** -/
theorem yes_after_other (host : Net Vq dq Hq Gq mq Fq) (rowE : Fin Vq → Fin dq → B16) (hH : HostFacts host rowE)
    (hY : YesRows rowE) (K : Kernel) (hK : KernelRules K 1000000 host) (parse : List (Fin Vq) → Option (Line Nm)) {T : ℕ}
    (ts : Fin T → Fin Vq) (hsh : Shape q4 ts) (x : Fin T → Fin dq → B16) (hx : ParseOK host parse rowE ts x) (p : Fin T)
    (hpy : ts p = q4.YES ∨ ts p = q4.GIVEN) (js : Fin T) (hjs : js.val + 1 = p.val) (hjm : ts js ≠ q4.MARK) :
    Yes10 (recAt parse ts p) (x p) (K.layer host.grp TM.Look.A10 x p) := by
  have hK3 : K.Ok3 (1 / 1000000) 1000000 64 4096 4096 (shapes Vq dq Hq Gq mq Fq) (normLens dq mq) := hK.1
  have hd : Sz2 (normLens dq mq) 2560 := by unfold Sz2 normLens; decide
  have hm : Sz2 (normLens dq mq) 128 := by unfold Sz2 normLens; decide
  have hsq := sh2_of (ι := Fin 32 × HD 64) (κ := Fin 2560) (a := 4096) (b := 2560) (by simp [HD]) (by simp) (by norm_num) (by decide)
  have hsk := sh2_of (ι := Fin 8 × HD 64) (κ := Fin 2560) (a := 1024) (b := 2560) (by simp [HD]) (by simp) (by norm_num) (by decide)
  have hso := sh2_of (ι := Fin 2560) (κ := Fin 32 × HD 64) (a := 2560) (b := 4096) (by simp) (by simp [HD]) (by norm_num) (by decide)
  have hsg := sh2_of (ι := Fin 9728) (κ := Fin 2560) (a := 9728) (b := 2560) (by simp) (by simp) (by norm_num) (by decide)
  have hsd := sh2_of (ι := Fin 2560) (κ := Fin 9728) (a := 2560) (b := 9728) (by simp) (by simp) (by norm_num) (by decide)
  have hB := TM.Look.Chk.L10.block_ok hd hm hsq hsk hso hsg hsd
  have hxb : ∀ j c, (x j c).fin ∧ |(x j c).val| ≤ 2 ^ 20 := fun j c => parseOK_small hH hx j c
  obtain ⟨hfin, hkeep, hcopyv, hxp⟩ := yes_resid host rowE hH hY K hK parse ts hsh x hx p hpy js hjs
  set h := K.res x (K.attnPart host.grp TM.Look.A10 x) with hhdef
  have hjv : js.val = p.val - 1 := by omega
  have hp0 : 0 < p.val := by omega
  have hjs' : (⟨p.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) p.isLt⟩ : Fin T) = js := Fin.ext (by simp [hjv])
  have hrec : recAt parse ts p = none := by
    unfold recAt
    rw [if_pos hp0, if_neg (by rw [hjs']; exact hjm)]
  rw [hrec]
  -- the copied source entries are at most 8 after the norm
  have hsrc8 : ∀ s : Fin 2560, s.val ∈ srcL → |(K.norm TM.Look.A10.n1 x js s).val| ≤ 8 := by
    intro s hs
    have hxj := hx.others js hjm
    by_cases hjy : ts js = q4.YES ∨ ts js = q4.GIVEN
    · -- PYES
      have hrow : x js = Cert.rowE TM.Parse.PYES 2560 := by
        rw [hxj]; unfold inRow
        have hnew : q4.isNew (ts js) := by rcases hjy with h' | h' <;> rw [h'] <;> decide
        rw [if_pos hnew]
        rcases hjy with h' | h'
        · rw [h']; exact hY.1
        · rw [h']; exact hY.2
      have hxc : ∀ c : Fin 2560, x js c = bv (pyesBits.getD c.val 0) := fun c => by rw [hrow, pyes_row]
      obtain ⟨-, -, -, hb1, -⟩ := norm_known hK3 (by norm_num) hd pyes_chk TM.Look.A10.n1 (fun c => Cert.bv_one) x js hxc
      have hR : (0:ℝ) < (pyesR : ℝ) / 2 ^ 40 := by
        have : (0:ℝ) < (pyesR : ℝ) := by exact_mod_cast (show (0:ℤ) < pyesR by decide)
        positivity
      have hbound : |(x js s).val| ≤ (68 / 10) * rho (1 / 1000000) (x js) := by
        have hchk := List.all_eq_true.mp chk_pyes_small (pyesBits.getD s.val 0)
          (getD_mem_of_lt (by have := pyes_fields.1; rw [this]; exact s.isLt))
        simp only [decide_eq_true_eq] at hchk
        rw [hxc s, val_iv, abs_mul, abs_of_pos (by positivity : (0:ℝ) < (2:ℝ) ^ (-133:ℤ))]
        have h1 : |(iv (pyesBits.getD s.val 0) : ℝ)| * 2 ^ 40 * 10 ≤ 68 * (pyesR : ℝ) * 2 ^ 133 := by
          have := hchk; rw [← Int.cast_abs]; exact_mod_cast this
        have h2 : (68 / 10 : ℝ) * ((pyesR : ℝ) / 2 ^ 40) ≤ (68 / 10) * rho (1 / 1000000) (x js) :=
          mul_le_mul_of_nonneg_left (by simpa using hb1) (by norm_num)
        have h3 : |(iv (pyesBits.getD s.val 0) : ℝ)| * (2:ℝ) ^ (-133:ℤ) ≤ (68 / 10 : ℝ) * ((pyesR : ℝ) / 2 ^ 40) := by
          have e : (2:ℝ) ^ (-133:ℤ) = 1 / 2 ^ 133 := by norm_num [zpow_neg]
          rw [e]
          rw [mul_one_div, div_le_iff₀ (by positivity)]
          have : (68 / 10 : ℝ) * ((pyesR : ℝ) / 2 ^ 40) * 2 ^ 133 = 68 * (pyesR : ℝ) * 2 ^ 133 / (10 * 2 ^ 40) := by ring
          rw [this, le_div_iff₀ (by positivity)]
          linarith
        linarith
      have := norm_le_of hK3.toOk2 hd x js (hxb js) s hbound
      have h134 : (2:ℝ) ^ (-134:ℤ) ≤ 1 / 100 := by norm_num [zpow_neg]
      linarith
    · push_neg at hjy
      have hsm := hH.srcMax (ts js) hjm hjy.1 hjy.2 s.val (by
        unfold srcL payloadCols at hs
        simpa using hs)
      rw [← hxj, at'_eq] at hsm
      have := norm_le_of hK3.toOk2 hd x js (hxb js) s hsm
      have h134 : (2:ℝ) ^ (-134:ℤ) ≤ 1 / 100 := by norm_num [zpow_neg]
      linarith
  -- the copies are at most 8 x 2^-47
  have hcp : ∀ c : Fin 2560, c.val ∈ Q4.colCopy → |(h p c).val| ≤ 8 * (2:ℝ) ^ (-47:ℤ) ∧
      ((h p c).val = 0 → h p c = 0#16) ∧ ((h p c).val = 0 ∨ (2:ℝ) ^ (-126:ℤ) ≤ |(h p c).val|) := by
    intro c hc
    obtain ⟨k, hk, hke⟩ := index_of_mem hc
    have hk60 : k < 60 := by have := chk_o.2.2; omega
    obtain ⟨s, hs, hg, hv, hpz⟩ := hcopyv k hk60 c hke.symm
    have hsmem : s.val ∈ srcL := by rw [hs]; exact getD_mem_of_lt (by have := chk_v.2.2.1; omega)
    have h8 := hsrc8 s hsmem
    refine ⟨?_, fun h0 => hpz ?_, ?_⟩
    · rw [hv, abs_mul, abs_of_pos (by positivity : (0:ℝ) < (2:ℝ) ^ (-47:ℤ)), mul_comm]
      exact mul_le_mul_of_nonneg_right h8 (by positivity)
    · rw [hv] at h0
      rcases mul_eq_zero.mp h0 with h' | h'
      · exact absurd h' (by positivity)
      · exact h'
    · rcases hg with h0 | ⟨h1, _⟩
      · left; rw [hv, h0, mul_zero]
      · right
        rw [hv, abs_mul, abs_of_pos (by positivity : (0:ℝ) < (2:ℝ) ^ (-47:ℤ))]
        calc (2:ℝ) ^ (-126:ℤ) ≤ (2:ℝ) ^ (-47:ℤ) * (2:ℝ) ^ (-46:ℤ) := by
              rw [← zpow_add₀ two_ne_zero]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
          _ ≤ (2:ℝ) ^ (-47:ℤ) * |(K.norm TM.Look.A10.n1 x js s).val| := mul_le_mul_of_nonneg_left h1 (by positivity)
  have hyin : YesIn (h p) := by
    refine ⟨hfin, fun c hc => ?_, fun c hc => ?_⟩
    · rw [hkeep c hc, hxp c]
    · exact (hcp c hc).1.trans (by norm_num [zpow_neg])
  have hml := fun c => mlp_bound_yes hK3 hB h p hyin (fun c hc => (hcp c hc).1) c
  have hlayer : K.layer host.grp TM.Look.A10 x p = K.res h (K.mlpPart TM.Look.A10 h) p := rfl
  rw [hlayer]
  -- the residual keeps every entry
  have hnm : ts p ≠ q4.MARK := by rcases hpy with h' | h' <;> rw [h'] <;> decide
  have hplain := hH.plain (ts p) hnm
  rw [← hx.others p hnm] at hplain
  have hr : ∀ c : Fin 2560, K.res h (K.mlpPart TM.Look.A10 h) p c = h p c := by
    intro c
    have hx0 : (h p c).val ≠ 0 ∨ h p c = 0#16 := by
      by_cases hc : c.val ∈ Q4.colCopy
      · by_cases h0 : (h p c).val = 0
        · right; exact (hcp c hc).2.1 h0
        · left; exact h0
      · rw [hkeep c hc]; exact hplain.zero c
    exact keep_bits hK3.toOk2 (fun i : Fin T × Fin dq => h i.1 i.2) (fun i => K.mlpPart TM.Look.A10 h i.1 i.2) (p, c)
      (hfin c) (hml c).1 (hml c).2 hx0 (yesIn_bd hyin c)
  refine ⟨fun c hc => by rw [hr c, hkeep c hc], fun c => by rw [hr c]; exact hfin c, fun c hc h0 => ?_,
    fun c hc => ?_, ?_⟩
  · rw [hr c] at h0 ⊢; exact (hcp c hc).2.1 h0
  · rw [hr c]; exact (hcp c hc).2.2
  · simp only
    have hat : ∀ (i : ℕ) (hi : i < 60), at' (K.res h (K.mlpPart TM.Look.A10 h) p) (cCopy i) =
        (h p ⟨Q4.colCopy.getD i 0, copy_lt i hi⟩).val := by
      intro i hi
      unfold cCopy
      rw [at'_eq _ ⟨Q4.colCopy.getD i 0, copy_lt i hi⟩, hr]
    refine ⟨fun i hi => ?_, fun b hb => ?_⟩
    · rw [hat i hi]
      exact (hcp _ (copy_mem i hi)).1.trans (by norm_num [zpow_neg])
    · rw [hat (2 + b) (by omega)]
      exact (hcp _ (copy_mem (2 + b) (by omega))).1.trans (by norm_num [zpow_neg])

end TM.Look.P10A
