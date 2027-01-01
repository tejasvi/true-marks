/-
TM.Look.P10Ye1: layer 10 at a YES or GIVEN row p, up to the MLP's norm.
* the residual after the attention (`yes_resid`): PYES outside the copy columns, bit for bit; in the copy column colCopy[k]
  2^-47 times the normalised source entry srcL[k] of p - 1 (GoodV, TM.Look.P10Mk1), and +0 when that entry is 0;
* its scale: PYES's bracket R (TM.Look.Data.PY) still holds with the copies added (`yes_bracket`, a kernel check of the upper
  bound with room for 2560 entries of 51 x 2^-47);
* its normalised entries (`yes_norm`): outside the copy columns and the 22 unsettled columns those of PYES; in a copy column
  51 x 2^-43 for the copy 2^-43, 51 x 2^-49 for 2^-49, 0 for 0; everywhere finite and within 1/200 of h / rho.
-/
import TM.Look.P10Mk3

set_option maxRecDepth 100000

open scoped BigOperators
open B16 NetSem NetSem2 TM.System1

namespace TM.Look.P10A

open Cert NetSem2.M3 TM.Look.P10C Models.Qwen3_4B TM.Look.P10M TM.Look.Data.PY TM.Look.P10Y

/-- PYES holds 0 in the copy columns; the bracket R holds with room for the copies; the copies' normalised values -/
theorem chk_yes : Q4.colCopy.all (fun c => pyesBits.getD c 0 == 0) = true ∧
    decide ((pyesBits.map fun b => iv b ^ 2).sum * 1000000 + 2560 * 1 * 2 ^ 266 + 2560 * (51 * 2 ^ 86) ^ 2 * 1000000 ≤
      (pyesR + 1) ^ 2 * 2 ^ 186 * (2560 * 1000000)) = true ∧
    knw 10752 11468 pyesR = true ∧ knw 9984 10700 pyesR = true := by decide +kernel

theorem v10752 : (bv 10752).val = (2:ℝ) ^ (-43:ℤ) := by
  rw [val_iv, show iv 10752 = 2 ^ 90 by decide]
  rw [show ((2 ^ 90 : ℤ) : ℝ) = (2:ℝ) ^ (90:ℤ) by norm_num, ← zpow_add₀ two_ne_zero]; norm_num
theorem v9984 : (bv 9984).val = (2:ℝ) ^ (-49:ℤ) := by
  rw [val_iv, show iv 9984 = 2 ^ 84 by decide]
  rw [show ((2 ^ 84 : ℤ) : ℝ) = (2:ℝ) ^ (84:ℤ) by norm_num, ← zpow_add₀ two_ne_zero]; norm_num
theorem v11468 : (bv 11468).val = 51 * (2:ℝ) ^ (-43:ℤ) := by
  rw [val_iv, show iv 11468 = 51 * 2 ^ 90 by decide]; norm_num [zpow_neg]
theorem v10700 : (bv 10700).val = 51 * (2:ℝ) ^ (-49:ℤ) := by
  rw [val_iv, show iv 10700 = 51 * 2 ^ 84 by decide]; norm_num [zpow_neg]

theorem pyes_copy0 {c : ℕ} (hc : c ∈ Q4.colCopy) : pyesBits.getD c 0 = 0 := by
  have := List.all_eq_true.mp chk_yes.1 c hc
  simpa using this

/-- **the residual after the attention at a YES or GIVEN row** -/
theorem yes_resid (host : Net Vq dq Hq Gq mq Fq) (rowE : Fin Vq → Fin dq → B16) (hH : HostFacts host rowE)
    (hY : YesRows rowE) (K : Kernel) (hK : KernelRules K 1000000 host) (parse : List (Fin Vq) → Option (Line Nm)) {T : ℕ}
    (ts : Fin T → Fin Vq) (hsh : Shape q4 ts) (x : Fin T → Fin dq → B16) (hx : ParseOK host parse rowE ts x)
    (p : Fin T) (hpy : ts p = q4.YES ∨ ts p = q4.GIVEN) (js : Fin T) (hjs : js.val + 1 = p.val) :
    (∀ c, (K.res x (K.attnPart host.grp TM.Look.A10 x) p c).fin) ∧
    (∀ c : Fin 2560, c.val ∉ Q4.colCopy → K.res x (K.attnPart host.grp TM.Look.A10 x) p c = x p c) ∧
    (∀ (k : ℕ) (hk : k < 60) (c : Fin 2560), c.val = Q4.colCopy.getD k 0 → ∃ s : Fin 2560, s.val = srcL.getD k 0 ∧
      GoodV (K.norm TM.Look.A10.n1 x js s).val ∧
      (K.res x (K.attnPart host.grp TM.Look.A10 x) p c).val = (2:ℝ) ^ (-47:ℤ) * (K.norm TM.Look.A10.n1 x js s).val ∧
      ((K.norm TM.Look.A10.n1 x js s).val = 0 → K.res x (K.attnPart host.grp TM.Look.A10 x) p c = 0#16)) ∧
    (∀ c : Fin 2560, x p c = bv (pyesBits.getD c.val 0)) := by
  have hK3 : K.Ok3 (1 / 1000000) 1000000 64 4096 4096 (shapes Vq dq Hq Gq mq Fq) (normLens dq mq) := hK.1
  have hd : Sz2 (normLens dq mq) 2560 := by unfold Sz2 normLens; decide
  have hm : Sz2 (normLens dq mq) 128 := by unfold Sz2 normLens; decide
  have hsq := sh2_of (ι := Fin 32 × HD 64) (κ := Fin 2560) (a := 4096) (b := 2560) (by simp [HD]) (by simp) (by norm_num) (by decide)
  have hsk := sh2_of (ι := Fin 8 × HD 64) (κ := Fin 2560) (a := 1024) (b := 2560) (by simp [HD]) (by simp) (by norm_num) (by decide)
  have hso := sh2_of (ι := Fin 2560) (κ := Fin 32 × HD 64) (a := 2560) (b := 4096) (by simp) (by simp [HD]) (by norm_num) (by decide)
  have hsg := sh2_of (ι := Fin 9728) (κ := Fin 2560) (a := 9728) (b := 2560) (by simp) (by simp) (by norm_num) (by decide)
  have hsd := sh2_of (ι := Fin 2560) (κ := Fin 9728) (a := 2560) (b := 9728) (by simp) (by simp) (by norm_num) (by decide)
  have hB := TM.Look.Chk.L10.block_ok hd hm hsq hsk hso hsg hsd
  have heps0 : (0:ℝ) < 1 / 1000000 := by norm_num
  have hxb : ∀ j c, (x j c).fin ∧ |(x j c).val| ≤ 2 ^ 20 := fun j c => parseOK_small hH hx j c
  have hT : T ≤ 4096 := hsh.1
  have hg0 : host.grp 0 = (0 : Fin 8) := by rw [hH.grp]; rfl
  -- the row of p
  have hnm : ts p ≠ q4.MARK := by rcases hpy with h | h <;> rw [h] <;> decide
  have hxp : ∀ c : Fin 2560, x p c = bv (pyesBits.getD c.val 0) := by
    intro c
    rw [hx.others p hnm]
    unfold inRow
    have hnew : q4.isNew (ts p) := by rcases hpy with h | h <;> rw [h] <;> decide
    rw [if_pos hnew]
    have hrow : rowE (ts p) = Cert.rowE TM.Parse.PYES 2560 := by
      rcases hpy with h | h
      · rw [h]; exact hY.1
      · rw [h]; exact hY.2
    rw [hrow, pyes_row]
  set a := K.norm TM.Look.A10.n1 x with ha
  have hab : ∀ j c, (a j c).fin ∧ |(a j c).val| ≤ 2 * 2560 := by
    intro j c
    have h := ord_norm2 hK3.toOk2 heps0 (w := TM.Look.A10.n1) (fun c => Cert.bv_one) (by norm_num) hd x j (hxb j) c
    exact ⟨h.1, by simpa using h.2.1⟩
  have hhb := heads_bd hK3.toOk2 heps0 (grp := host.grp) hB x p hT hxb
  have hhf : ∀ i : Fin 32 × HD 64, (K.heads host.grp TM.Look.A10 (K.norm TM.Look.A10.n1 x) i.1 p i.2).fin := fun i => (hhb i).1
  -- the copy head's output in dimension k
  have hcopy : ∀ (k : ℕ) (hk : k < 60), ∃ s : Fin 2560, s.val = srcL.getD k 0 ∧
      (K.heads host.grp TM.Look.A10 a 0 p (fk k hk)).val = (a js s).val ∧ GoodV (a js s).val := by
    intro k hk
    obtain ⟨-, -, hlen, hlt⟩ := chk_v
    have hsl : srcL.getD k 0 < 2560 := by
      have := List.all_eq_true.mp hlt _ (getD_mem_of_lt (by rw [hlen]; exact hk))
      simpa using this
    refine ⟨⟨srcL.getD k 0, hsl⟩, rfl, ?_⟩
    have hmem : srcL.getD k 0 ∈ srcL := getD_mem_of_lt (by rw [hlen]; exact hk)
    have hg := src_good host rowE hH hY K hK parse ts x hx js ⟨srcL.getD k 0, hsl⟩ hmem
    have hval := (val_one hK3 hsk hB.vf a js (hab js) (fk k hk)).1 (by rw [flatF_fk]; exact hk) ⟨srcL.getD k 0, hsl⟩
      (by rw [flatF_fk]) (goodV_ex hg)
    have hvr : K.vRows host.grp TM.Look.A10 a 0 js (fk k hk) = K.lin TM.Look.A10.v a js ((0 : Fin 8), fk k hk) := by
      show K.lin TM.Look.A10.v a js (host.grp 0, fk k hk) = _
      rw [hg0]
    have hn : Nrm (K.vRows host.grp TM.Look.A10 a 0 js (fk k hk)) := by
      rw [hvr]
      unfold Nrm
      rw [hval.2]
      rcases hg with h0 | ⟨h1, _⟩
      · exact Or.inl h0
      · exact Or.inr (le_trans (by norm_num [zpow_neg]) h1)
    have hpick := head0_pick host rowE hH hY K hK parse ts hsh x hx p (Or.inr hpy) js hjs (fk k hk) hn
    refine ⟨?_, hg⟩
    rw [hpick.2, hvr, hval.2]
  have hattn_o : ∀ c : Fin 2560, c.val ∉ Q4.colCopy →
      (K.attnPart host.grp TM.Look.A10 x p c).fin ∧ (K.attnPart host.grp TM.Look.A10 x p c).val = 0 :=
    fun c hc => attn_other hK3 hso x p hhf c hc
  have hfa : ∀ c : Fin 2560, (K.attnPart host.grp TM.Look.A10 x p c).fin ∧ |(K.attnPart host.grp TM.Look.A10 x p c).val| ≤ 51 := by
    intro c
    by_cases hc : c.val ∈ Q4.colCopy
    · obtain ⟨k, hk, hke⟩ := index_of_mem hc
      have hk60 : k < 60 := by have := chk_o.2.2; omega
      obtain ⟨s, -, hsv, hsg⟩ := hcopy k hk60
      have h := attn_copy hK3 hso x p hhf k hk60 c hke.symm (by rw [hsv]; exact hsg)
      refine ⟨h.1, ?_⟩
      rw [h.2, hsv, abs_mul, abs_of_pos (by positivity : (0:ℝ) < (2:ℝ) ^ (-47:ℤ))]
      have hzb : |(a js s).val| ≤ 51 := by
        rcases hsg with h0 | ⟨_, h3⟩
        · rw [h0]; norm_num
        · exact h3
      calc (2:ℝ) ^ (-47:ℤ) * |(a js s).val| ≤ 1 * 51 := mul_le_mul (by norm_num [zpow_neg]) hzb (abs_nonneg _) (by norm_num)
        _ = 51 := by norm_num
    · obtain ⟨h1, h2⟩ := hattn_o c hc
      exact ⟨h1, by rw [h2]; norm_num⟩
  have hres : ∀ c : Fin 2560, IsRound ((x p c).val + (K.attnPart host.grp TM.Look.A10 x p c).val)
      (K.res x (K.attnPart host.grp TM.Look.A10 x) p c) := by
    intro c
    exact hK3.add_ok (fun i : Fin T × Fin dq => x i.1 i.2) (fun i => K.attnPart host.grp TM.Look.A10 x i.1 i.2) (p, c)
      (hxb p c).1 (hfa c).1 (by
        show |(x p c).val + (K.attnPart host.grp TM.Look.A10 x p c).val| ≤ _
        have := abs_add_le (x p c).val (K.attnPart host.grp TM.Look.A10 x p c).val
        have h20 := (hxb p c).2
        have : (2:ℝ) ^ 20 + 51 ≤ (2:ℝ) ^ (120:ℤ) := by norm_num
        linarith [(hfa c).2])
  have hplain := hH.plain (ts p) hnm
  rw [← hx.others p hnm] at hplain
  refine ⟨fun c => (hres c).1, fun c hc => ?_, fun k hk c hc => ?_, hxp⟩
  · -- outside the copy columns: the row itself, bit for bit
    by_cases h0 : (x p c).val = 0
    · have hpz : x p c = 0#16 := by
        rcases hplain.zero c with h | h
        · exact absurd h0 h
        · exact h
      rw [hpz]
      exact hK3.add_pz (fun i : Fin T × Fin dq => x i.1 i.2) (fun i => K.attnPart host.grp TM.Look.A10 x i.1 i.2) (p, c)
        hpz (hfa c).1 (hattn_o c hc).2
    · have hv := (hres c).exact (hxb p c).1 (by rw [(hattn_o c hc).2, add_zero])
      exact B16.val_inj hv (by rw [hv]; exact h0)
  · obtain ⟨s, hs, hsv, hsg⟩ := hcopy k hk
    have hcc : c.val ∈ Q4.colCopy := by rw [hc]; exact getD_mem_of_lt (by have := chk_o.2.2; omega)
    have h := attn_copy hK3 hso x p hhf k hk c hc (by rw [hsv]; exact hsg)
    have hx0 : x p c = 0#16 := by rw [hxp c, pyes_copy0 hcc, bv_zero]
    have hv := (hres c).exact h.1 (by rw [hx0, NetSem2.val_zero16, zero_add])
    refine ⟨s, hs, hsg, by rw [hv, h.2, hsv], fun hz => ?_⟩
    exact hK3.add_pz (fun i : Fin T × Fin dq => x i.1 i.2) (fun i => K.attnPart host.grp TM.Look.A10 x i.1 i.2) (p, c)
      hx0 h.1 (by rw [h.2, hsv, hz, mul_zero])

end TM.Look.P10A
