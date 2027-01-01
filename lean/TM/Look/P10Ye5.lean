/-
TM.Look.P10Ye5: hidden values and outputs of layer 10's MLP at a YES or GIVEN row behind a MARK (the record regime).
* `hid_yes`: a record unit's hidden value is 5/8 when it fires (gate 208, up 2^-10 x 197/64, round(208 x 197 / 2^16) = 5/8)
  and 0 otherwise; every other unit's is 0 (an erasure unit's gate is -120 x 9/8 = -135);
* `out_yes`: the down row of the copy column i gives exactly 5/4096 times the record's code in column i, the rows of the
  payload give 0, and every other column has no down row.
-/
import TM.Look.P10Ye4

set_option maxRecDepth 100000
set_option exponentiation.threshold 600

open scoped BigOperators
open B16 NetSem NetSem2 TM.System1

namespace TM.Look.P10A

open Cert NetSem2.M3 TM.Look.P10C Models.Qwen3_4B TM.Look.P10M

variable {K : Kernel} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ} {T : ℕ}

theorem extraCol_mem {rest : List (ℕ × ℕ)} {c : ℕ} (h : extraCol rest = some c) :
    ∃ e ∈ rest, e.1 = c ∧ c ≠ 10 ∧ c ≠ 154 ∧ c ≠ 161 := by
  unfold extraCol at h
  cases hf : rest.find? (fun e => e.1 != 10 && e.1 != 154 && e.1 != 161) with
  | none => rw [hf] at h; simp at h
  | some e =>
    rw [hf] at h
    simp only [Option.map_some, Option.some.injEq] at h
    have hp := List.find?_some hf
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hp
    exact ⟨e, List.mem_of_find?_eq_some hf, h, h ▸ hp.1.1, h ▸ hp.1.2, h ▸ hp.2⟩

/-- the case of a record unit lies in cases3 -/
theorem case_of {xh : Fin 2560 → B16} {df : Bool} {bitc : ℕ → Bool} (hR : RecRegime xh df bitc) {r : RowSpec}
    (hr : recGateOK r = true) : (df, bitFor bitc r.rest) ∈ cases3 := by
  have hb : df = false → bitFor bitc r.rest = false := by
    intro hdf
    unfold bitFor
    cases hx : extraCol r.rest with
    | none => rfl
    | some c =>
      obtain ⟨e, he, he1, h10, h154, h161⟩ := extraCol_mem hx
      unfold recGateOK recRestOK at hr
      simp only [Bool.and_eq_true] at hr
      have h1 := List.all_eq_true.mp hr.1.1.2.1.1.1.1.1 e he
      unfold entOK16 at h1
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
      rcases h1 with ((h | h) | ⟨h, _⟩) | ⟨h, _⟩
      · rw [h] at he1; exact absurd he1.symm h10
      · rw [h] at he1; exact absurd he1.symm h154
      · rw [h] at he1; exact absurd he1.symm h161
      · exact hR.nodf hdf c (he1 ▸ h)
  unfold cases3
  cases hdf : df
  · rw [hb hdf]; simp
  · cases bitFor bitc r.rest <;> simp

/-- the up value of a record unit at YES and GIVEN: 2^-10 x 197/64 -/
theorem up_rec_yes (hK : K.Ok3 (1 / 1000000) 1000000 64 4096 4096 Ws Ns) (hsg : Sh2 Ws (Fin 9728) (Fin 2560))
    (xh : Fin T → Fin 2560 → B16) (p : Fin T) (hxf : ∀ c, (xh p c).fin) (hx10 : (xh p 10).val = 197 / 64)
    (j : Fin 9728) {r : RowSpec} (hu : uRow j.val = some r) (hv : r.vexp = none) (hrest : r.rest = [(10, 14976)]) :
    (K.lin TM.Look.A10.u xh p j).fin ∧ (K.lin TM.Look.A10.u xh p j).val = 197 * (2:ℝ) ^ (-16:ℤ) := by
  have hw : ∀ c : Fin 2560, TM.Look.A10.u j c = bv (if (10 : ℕ) = c.val then 14976 else 0) := by
    intro c; show bentry B.u vq40 j.val c.val = _; rw [bentry_nv hu hv, hrest, restAt_single]
  have hwf : ∀ c, (TM.Look.A10.u j c).fin := by intro c; rw [hw c]; split_ifs <;> decide
  let z : Fin 2560 → ℤ := fun c => if c = 10 then 197 else 0
  have hzc : ∀ c, (TM.Look.A10.u j c).val * (xh p c).val = (z c : ℝ) * (2:ℝ) ^ (-16:ℤ) := by
    intro c
    by_cases hc : c = 10
    · subst hc; simp only [z, if_pos rfl]
      rw [hw 10, if_pos (show (10:ℕ) = ((10 : Fin 2560) : ℕ) from rfl), v14976, hx10]; norm_num [zpow_neg]
    · simp only [z, if_neg hc, Int.cast_zero, zero_mul]
      rw [hw c, if_neg (fun h => hc (Fin.ext h.symm)), bv_zero, val_zero16, zero_mul]
  have hnrm : ∀ c, z c = 0 ∨ (Nrm (TM.Look.A10.u j c) ∧ Nrm (xh p c)) := by
    intro c
    by_cases hc : c = 10
    · subst hc; right
      refine ⟨Or.inr ?_, Or.inr ?_⟩
      · rw [hw 10, if_pos (show (10:ℕ) = ((10 : Fin 2560) : ℕ) from rfl), v14976, abs_of_pos (by positivity)]
        exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      · rw [hx10]; norm_num [zpow_neg]
    · left; simp only [z, if_neg hc]
  have hs1 : ∑ c, z c = 197 := by simp [z]
  have hs2 : ∑ c, |z c| ≤ 2 ^ 24 := by
    have : ∑ c, |z c| = 197 := by simp [z, apply_ite]
    rw [this]; norm_num
  have h := M3.lin_exact_val hK TM.Look.A10.u xh p j hsg hwf hxf (-16) (by norm_num) (by norm_num) z hzc hnrm hs2
    (by rw [hs1]; norm_num)
  exact ⟨h.1, by rw [h.2, hs1]; push_cast; ring⟩

/-- the gate of an erasure unit at YES and GIVEN: -120 x 9/8 = -135 -/
theorem gate_er_yes (hK : K.Ok3 (1 / 1000000) 1000000 64 4096 4096 Ws Ns) (hsg : Sh2 Ws (Fin 9728) (Fin 2560))
    (hgf : ∀ j c, (TM.Look.A10.g j c).fin) (xh : Fin T → Fin 2560 → B16) (p : Fin T) (hxf : ∀ c, (xh p c).fin)
    (hx1 : (xh p 1).val = 9 / 8) (hx17 : (xh p 17).val = 0)
    (hxv : ∀ c : Fin 2560, fld vq40 c.val % 32768 ≠ 0 → (xh p c).val = 0)
    (j : Fin 9728) {r : RowSpec} (hg : gRow j.val = some r) (hr : isErGate r = true) :
    (K.lin TM.Look.A10.g xh p j).fin ∧ (K.lin TM.Look.A10.g xh p j).val = -135 := by
  have hrest : r.rest = [(1, 49904), (17, 17152)] := by
    unfold isErGate at hr; simp only [Bool.and_eq_true, beq_iff_eq] at hr; exact hr.2
  have hw : ∀ c : Fin 2560, fld vq40 c.val % 32768 = 0 →
      TM.Look.A10.g j c = bv (restAt [(1, 49904), (17, 17152)] c.val) := by
    intro c hc; show bentry B.g vq40 j.val c.val = _; rw [bentry_off hg hc, hrest]
  have h1off : fld vq40 1 % 32768 = 0 := anc_off' (by simp)
  have h17off : fld vq40 17 % 32768 = 0 := anc_off' (by simp)
  let z : Fin 2560 → ℤ := fun c => if c = 1 then -135 else 0
  have hz : ∀ c, (TM.Look.A10.g j c).val * (xh p c).val = (z c : ℝ) * (2:ℝ) ^ (0:ℤ) := by
    intro c
    by_cases h1 : c = 1
    · subst h1
      rw [hw 1 h1off, hx1]
      simp only [z, if_pos rfl]
      rw [show restAt [(1, 49904), (17, 17152)] (1 : Fin 2560).val = 49904 by decide, v49904]; norm_num
    · have hz0 : z c = 0 := by simp only [z, if_neg h1]
      rw [hz0, Int.cast_zero, zero_mul]
      by_cases h17 : c = 17
      · subst h17; rw [hx17, mul_zero]
      · by_cases hv : fld vq40 c.val % 32768 = 0
        · have hc1 : c.val ≠ 1 := fun h => h1 (Fin.ext h)
          have hc17 : c.val ≠ 17 := fun h => h17 (Fin.ext h)
          rw [hw c hv, show restAt [(1, 49904), (17, 17152)] c.val = 0 by simp [restAt, Ne.symm hc1, Ne.symm hc17], bv_zero,
            val_zero16, zero_mul]
        · rw [hxv c hv, mul_zero]
  have hnrm : ∀ c, z c = 0 ∨ (Nrm (TM.Look.A10.g j c) ∧ Nrm (xh p c)) := by
    intro c
    by_cases h1 : c = 1
    · subst h1; right
      rw [hw 1 h1off, show restAt [(1, 49904), (17, 17152)] (1 : Fin 2560).val = 49904 by decide]
      refine ⟨Or.inr ?_, Or.inr ?_⟩
      · rw [v49904]; norm_num
      · rw [hx1]; norm_num [zpow_neg]
    · left; simp only [z, if_neg h1]
  have hs1 : ∑ c, z c = -135 := by simp [z]
  have hs2 : ∑ c, |z c| ≤ 2 ^ 24 := by
    have : ∑ c, |z c| = 135 := by simp [z, apply_ite]
    rw [this]; norm_num
  have h := M3.lin_exact_val hK TM.Look.A10.g xh p j hsg (hgf j) hxf 0 (by norm_num) (by norm_num) z hz hnrm hs2
    (by rw [hs1]; norm_num)
  exact ⟨h.1, by rw [h.2, hs1]; norm_num⟩

/-- 208 x 197 / 2^16 rounds to 5/8 -/
theorem round_58 {r : B16} (h : IsRound (208 * (197 * (2:ℝ) ^ (-16:ℤ))) r) : r.val = 5 / 8 := by
  have hb : (bv 16160).fin ∧ 2 ≤ (bv 16160).ex ∧ lgap (bv 16160) = 2 ^ 125 := ⟨by decide, by decide, by decide⟩
  have hv : (bv 16160).val = 5 / 8 := by rw [val_iv, show iv 16160 = 5 * 2 ^ 130 by decide]; norm_num [zpow_neg]
  rw [← hv]
  apply round_known hb.1 hb.2.1 h
  rw [hv, hb.2.2]
  norm_num [zpow_neg]

/-- **the hidden values** at a YES or GIVEN row behind a MARK -/
theorem hid_yes (hK : K.Ok3 (1 / 1000000) 1000000 64 4096 4096 Ws Ns) (hsg : Sh2 Ws (Fin 9728) (Fin 2560))
    (hgf : ∀ j c, (TM.Look.A10.g j c).fin) (hgb : ∀ j, ∑ c, |(TM.Look.A10.g j c).val| ≤ 2 ^ 83)
    (hub : ∀ j, ∑ c, |(TM.Look.A10.u j c).val| ≤ 2 ^ 83) (huf : ∀ j c, (TM.Look.A10.u j c).fin)
    (xh : Fin T → Fin 2560 → B16) (p : Fin T) {df : Bool} {bitc : ℕ → Bool} (hR : RecRegime (xh p) df bitc) (j : Fin 9728) :
    (K.hidden TM.Look.A10 xh p j).fin ∧
    (∀ r, gRow j.val = some r → recUnit j.val = true →
      (K.hidden TM.Look.A10 xh p j).val = if g16 r.rest df (bitFor bitc r.rest) = 13 then 5 / 8 else 0) ∧
    (recUnit j.val = false → (K.hidden TM.Look.A10 xh p j).val = 0) := by
  set G : Fin T × Fin 9728 → B16 := fun i => K.lin TM.Look.A10.g xh i.1 i.2 with hG
  set U : Fin T × Fin 9728 → B16 := fun i => K.lin TM.Look.A10.u xh i.1 i.2 with hU
  have hhid : K.hidden TM.Look.A10 xh p j = K.mul (K.silu G) U (p, j) := rfl
  rw [hhid]
  have hmul : ∀ (s u : ℝ), (K.silu G (p, j)).fin → (K.silu G (p, j)).val = s → (U (p, j)).fin → (U (p, j)).val = u →
      |s * u| ≤ (2:ℝ) ^ (120:ℤ) → IsRound (s * u) (K.mul (K.silu G) U (p, j)) := by
    intro s u h1 h2 h3 h4 h5
    have := hK.mul_ok (K.silu G) U (p, j) h1 h3 (by rw [h2, h4]; exact h5)
    rwa [h2, h4] at this
  -- the up value is finite
  have hupf : (U (p, j)).fin := by
    have hbig : ∑ c, |(TM.Look.A10.u j c).val * (xh p c).val| ≤ (2:ℝ) ^ (120:ℤ) := by
      calc ∑ c, |(TM.Look.A10.u j c).val * (xh p c).val| ≤ ∑ c, |(TM.Look.A10.u j c).val| * 2 ^ 10 := by
            refine Finset.sum_le_sum fun c _ => ?_
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hR.bd c) (abs_nonneg _)
        _ = (∑ c, |(TM.Look.A10.u j c).val|) * 2 ^ 10 := by rw [Finset.sum_mul]
        _ ≤ 2 ^ 83 * 2 ^ 10 := mul_le_mul_of_nonneg_right (hub j) (by norm_num)
        _ ≤ (2:ℝ) ^ (120:ℤ) := by norm_num
    obtain ⟨t, _, hr⟩ := hK.lin_ok TM.Look.A10.u xh p j hsg (huf j) hR.fin hbig
    exact hr.1
  -- a unit whose silu value is 0 has hidden value 0
  have hzero : (K.silu G (p, j)).fin → (K.silu G (p, j)).val = 0 → (K.mul (K.silu G) U (p, j)).fin ∧
      (K.mul (K.silu G) U (p, j)).val = 0 := by
    intro h1 h2
    have := hK.mul_ok (K.silu G) U (p, j) h1 hupf (by rw [h2, zero_mul, abs_zero]; positivity)
    rw [h2, zero_mul] at this
    exact ⟨this.1, this.zero⟩
  rcases unit_cases j.val j.isLt with ⟨hg0, hu0⟩ | hrec | ⟨her, hcol⟩
  · have hgr := gate_none' hK hsg xh p hR.fin j hg0
    have hs := hK.silu_zero G (p, j) hgr.1 hgr.zero
    obtain ⟨h1, h2⟩ := hzero hs.1 hs.2
    refine ⟨h1, fun r hr _ => by rw [hg0] at hr; exact absurd hr (by simp), fun _ => h2⟩
  · obtain ⟨⟨rg, hg, hgk⟩, ⟨ru, hu, huv, hur⟩⟩ := rec_rows hrec
    have hgok : recGateOK rg = true := by
      have := List.all_eq_true.mp rec_ok j.val (List.mem_range.mpr (g_lt hg))
      simp only [Bool.or_eq_true, Bool.not_eq_true'] at this
      rcases this with h | h
      · rw [hrec] at h; exact absurd h (by simp)
      · rw [hg] at h; exact h
    have hgt := rec_gate hK hsg hgf xh p hR j hg hgok (case_of hR hgok)
    have hup := up_rec_yes hK hsg xh p hR.fin hR.v10 j hu huv hur
    have hcs := List.all_eq_true.mp (by unfold recGateOK at hgok; simp only [Bool.and_eq_true] at hgok; exact hgok.2)
      _ (case_of hR hgok)
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hcs
    have hval : ∀ r, gRow j.val = some r → r = rg := by intro r hr; rw [hg] at hr; cases hr; rfl
    by_cases hf : g16 rg.rest df (bitFor bitc rg.rest) = 13
    · have hg208 : (G (p, j)).val = 208 := by show (K.lin TM.Look.A10.g xh p j).val = 208; rw [hgt.2, hf]; norm_num
      have hs := hK.silu_pos G (p, j) hgt.1 (by rw [hg208]; norm_num)
      have hsv : (K.silu G (p, j)).val = 208 := hs.2.trans hg208
      have hr := hmul 208 (197 * (2:ℝ) ^ (-16:ℤ)) hs.1 hsv hup.1 hup.2 (by norm_num [zpow_neg])
      refine ⟨hr.1, fun r hr' _ => ?_, fun h => by rw [hrec] at h; exact absurd h (by simp)⟩
      rw [hval r hr', if_pos hf]; exact round_58 hr
    · have hle : g16 rg.rest df (bitFor bitc rg.rest) ≤ -8 := by
        rcases hcs.1 with h | h
        · exact absurd h hf
        · exact h
      have hgle : (G (p, j)).val ≤ -128 := by
        show (K.lin TM.Look.A10.g xh p j).val ≤ -128
        rw [hgt.2]
        have : ((g16 rg.rest df (bitFor bitc rg.rest) : ℤ) : ℝ) ≤ -8 := by exact_mod_cast hle
        linarith
      have hs := hK.silu_neg G (p, j) hgt.1 hgle
      obtain ⟨h1, h2⟩ := hzero hs.1 hs.2
      refine ⟨h1, fun r hr' _ => ?_, fun h => by rw [hrec] at h; exact absurd h (by simp)⟩
      rw [hval r hr', if_neg hf]; exact h2
  · obtain ⟨⟨rg, hg, hgk⟩, _⟩ := er_rows her
    have hgt := gate_er_yes hK hsg hgf xh p hR.fin hR.v1 hR.v17 hR.v40 j hg hgk
    have hs := hK.silu_neg G (p, j) hgt.1 (by show (K.lin TM.Look.A10.g xh p j).val ≤ -128; rw [hgt.2]; norm_num)
    obtain ⟨h1, h2⟩ := hzero hs.1 hs.2
    refine ⟨h1, fun r hr hrec => ?_, fun _ => h2⟩
    obtain ⟨⟨r', hr', hre⟩, _⟩ := rec_rows hrec
    rw [hg] at hr'; cases hr'
    exact (er_not_rec hgk hre).elim

end TM.Look.P10A
