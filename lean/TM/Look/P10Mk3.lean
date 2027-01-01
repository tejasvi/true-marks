/-
TM.Look.P10Mk3: **layer 10 at a MARK row** (`p10_mark`): the row after the layer is `Mark10` of the row after the parse.
At the MARK p (p >= 32 by the shape of the texts), the copy head copies the source columns of p - 1 into the copy columns at
2^-47 (TM.Look.P10Pick, TM.Look.P10Mk2); the residual then meets `MarkIn` (the anchors 1, the budget 0.0356 plus the copies,
0 on v40, copies and payload of the sizes the MLP needs), and the MLP clears the copy and payload columns and keeps every
other column (TM.Look.P10Mark.mark_mlp).
-/
import TM.Look.P10Mk2

set_option maxRecDepth 100000

open scoped BigOperators
open B16 NetSem NetSem2 TM.System1

namespace TM.Look.P10A

open Cert NetSem2.M3 TM.Look.P10C Models.Qwen3_4B TM.Look.P10M

theorem copy_not_anc' {c : ℕ} (hc : c ∈ Q4.colCopy) : c ∉ Q4.anchors ∧ c ∉ ifaceCols ∧ c ∉ parseOnlyCols := by
  have := List.all_eq_true.mp chk_copy0 c hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact ⟨this.1.1, this.1.2, this.2⟩

theorem copy_off_v40 {c : ℕ} (hc : c ∈ Q4.colCopy) : fld vq40 c % 32768 = 0 := erCols_off' (copy_erCols hc)

set_option maxHeartbeats 4000000 in
/-- **layer 10 at a MARK row**: the row after the layer is `Mark10` of the row after the parse -/
theorem p10_mark (host : Net Vq dq Hq Gq mq Fq) (rowE : Fin Vq → Fin dq → B16) (hH : HostFacts host rowE)
    (hY : YesRows rowE) (K : Kernel) (hK : KernelRules K 1000000 host) (parse : List (Fin Vq) → Option (Line Nm)) {T : ℕ}
    (ts : Fin T → Fin Vq) (hsh : Shape q4 ts) (x : Fin T → Fin dq → B16) (hx : ParseOK host parse rowE ts x)
    (p : Fin T) (hpm : ts p = q4.MARK) :
    Mark10 (x p) (K.layer host.grp TM.Look.A10 x p) := by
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
  have hr := hx.marks p hpm
  have hp32 : 32 ≤ p.val := hsh.2 p (by rw [hpm]; decide)
  set js : Fin T := ⟨p.val - 1, by omega⟩ with hjsd
  have hjs : js.val + 1 = p.val := by simp only [hjsd]; omega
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
    have hpick := head0_pick host rowE hH hY K hK parse ts hsh x hx p (Or.inl hpm) js hjs (fk k hk) hn
    refine ⟨?_, hg⟩
    rw [hpick.2, hvr, hval.2]
  -- the attention part
  have hattn_c : ∀ c : Fin 2560, c.val ∈ Q4.colCopy → ∃ z : ℝ, GoodV z ∧
      (K.attnPart host.grp TM.Look.A10 x p c).fin ∧ (K.attnPart host.grp TM.Look.A10 x p c).val = (2:ℝ) ^ (-47:ℤ) * z := by
    intro c hc
    obtain ⟨k, hk, hke⟩ := index_of_mem hc
    have hk60 : k < 60 := by have := chk_o.2.2; omega
    obtain ⟨s, -, hsv, hsg⟩ := hcopy k hk60
    have h := attn_copy hK3 hso x p hhf k hk60 c hke.symm (by rw [hsv]; exact hsg)
    exact ⟨(a js s).val, hsg, h.1, by rw [h.2, hsv]⟩
  have hattn_o : ∀ c : Fin 2560, c.val ∉ Q4.colCopy →
      (K.attnPart host.grp TM.Look.A10 x p c).fin ∧ (K.attnPart host.grp TM.Look.A10 x p c).val = 0 :=
    fun c hc => attn_other hK3 hso x p hhf c hc
  -- the residual after the attention
  set h := K.res x (K.attnPart host.grp TM.Look.A10 x) with hh
  have hres : ∀ c : Fin 2560, IsRound ((x p c).val + (K.attnPart host.grp TM.Look.A10 x p c).val) (h p c) := by
    intro c
    have hfa : (K.attnPart host.grp TM.Look.A10 x p c).fin ∧ |(K.attnPart host.grp TM.Look.A10 x p c).val| ≤ 51 := by
      by_cases hc : c.val ∈ Q4.colCopy
      · obtain ⟨z, hz, h1, h2⟩ := hattn_c c hc
        refine ⟨h1, ?_⟩
        rw [h2, abs_mul, abs_of_pos (by positivity : (0:ℝ) < (2:ℝ) ^ (-47:ℤ))]
        have hzb : |z| ≤ 51 := by
          rcases hz with h0 | ⟨_, h3⟩
          · rw [h0]; norm_num
          · exact h3
        calc (2:ℝ) ^ (-47:ℤ) * |z| ≤ 1 * 51 := mul_le_mul (by norm_num [zpow_neg]) hzb (abs_nonneg _) (by norm_num)
          _ = 51 := by norm_num
      · obtain ⟨h1, h2⟩ := hattn_o c hc
        exact ⟨h1, by rw [h2]; norm_num⟩
    exact hK3.add_ok (fun i : Fin T × Fin dq => x i.1 i.2) (fun i => K.attnPart host.grp TM.Look.A10 x i.1 i.2) (p, c)
      (hxb p c).1 hfa.1 (by
        show |(x p c).val + (K.attnPart host.grp TM.Look.A10 x p c).val| ≤ _
        have := abs_add_le (x p c).val (K.attnPart host.grp TM.Look.A10 x p c).val
        have h20 := (hxb p c).2
        have : (2:ℝ) ^ 20 + 51 ≤ (2:ℝ) ^ (120:ℤ) := by norm_num
        linarith [hfa.2])
  have hx0 : ∀ c : Fin 2560, c.val ∈ Q4.colCopy → (x p c).val = 0 := by
    intro c hc
    obtain ⟨h1, h2, h3⟩ := copy_not_anc' hc
    exact hr.rest c h1 h2 h3
  -- the residual's values
  have hhc : ∀ c : Fin 2560, c.val ∈ Q4.colCopy → ∃ z : ℝ, GoodV z ∧ (h p c).val = (2:ℝ) ^ (-47:ℤ) * z := by
    intro c hc
    obtain ⟨z, hz, h1, h2⟩ := hattn_c c hc
    refine ⟨z, hz, ?_⟩
    have := (hres c).exact h1 (by rw [hx0 c hc, zero_add])
    rw [this, h2]
  have hho : ∀ c : Fin 2560, c.val ∉ Q4.colCopy → (h p c).val = (x p c).val := by
    intro c hc
    have := (hres c).exact (hxb p c).1 (by rw [(hattn_o c hc).2, add_zero])
    exact this
  have hhfin : ∀ c, (h p c).fin := fun c => (hres c).1
  -- MarkIn
  have hsmall : ∀ c : Fin 2560, c.val ∈ Q4.colCopy → |(h p c).val| ≤ 51 * (2:ℝ) ^ (-47:ℤ) := by
    intro c hc
    obtain ⟨z, hz, hv⟩ := hhc c hc
    rw [hv, abs_mul, abs_of_pos (by positivity : (0:ℝ) < (2:ℝ) ^ (-47:ℤ)), mul_comm]
    have hzb : |z| ≤ 51 := by
      rcases hz with h0 | ⟨_, h3⟩
      · rw [h0]; norm_num
      · exact h3
    exact mul_le_mul_of_nonneg_right hzb (by positivity)
  have hmIn : MarkIn (h p) := by
    refine ⟨hhfin, fun c hc => ?_, ?_, fun c hc => ?_, fun c hc => ?_, hsmall⟩
    · have hnc : c.val ∉ Q4.colCopy := fun h' => (copy_not_anc' h').1 hc
      rw [hho c hnc]
      have := hr.anchors c.val hc
      rwa [at'_eq] at this
    · -- the budget
      have hS := hr.budget
      have e : normRest (x p) = TM.Parse.restSq (x p) := rfl
      rw [e] at hS
      have hpt : ∀ c : Fin 2560, (if c.val ∈ TM.Parse.anc then (0:ℝ) else (h p c).val ^ 2) ≤
          (if c.val ∈ TM.Parse.anc then (0:ℝ) else (x p c).val ^ 2) + (51 * (2:ℝ) ^ (-47:ℤ)) ^ 2 := by
        intro c
        split_ifs with hca
        · positivity
        · by_cases hc : c.val ∈ Q4.colCopy
          · have h1 := hsmall c hc
            have h2 : (h p c).val ^ 2 ≤ (51 * (2:ℝ) ^ (-47:ℤ)) ^ 2 := by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
            nlinarith [sq_nonneg (x p c).val]
          · rw [hho c hc]; nlinarith [sq_nonneg (51 * (2:ℝ) ^ (-47:ℤ))]
      have key : TM.Parse.restSq (h p) ≤ TM.Parse.restSq (x p) + ∑ _c : Fin 2560, (51 * (2:ℝ) ^ (-47:ℤ)) ^ 2 := by
        unfold TM.Parse.restSq
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum (fun c _ => hpt c)
      have hconst : ∑ _c : Fin 2560, (51 * (2:ℝ) ^ (-47:ℤ)) ^ 2 ≤ 3 / 100000 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num [zpow_neg]
      calc TM.Parse.restSq (h p) ≤ TM.Parse.restSq (x p) + ∑ _c : Fin 2560, (51 * (2:ℝ) ^ (-47:ℤ)) ^ 2 := key
        _ ≤ 356 / 10000 + 3 / 100000 := add_le_add hS hconst
        _ = 3563 / 100000 := by norm_num
    · have hnc : c.val ∉ Q4.colCopy := fun h' => hc (by rw [copy_off_v40 h'])
      rw [hho c hnc]
      have := hr.veto c.val (v40_vetoSupport c hc)
      rwa [at'_eq] at this
    · -- copy and payload columns: 0 or an exponent field 15..127
      by_cases hcc : c.val ∈ Q4.colCopy
      · obtain ⟨z, hz, hv⟩ := hhc c hcc
        rcases hz with h0 | ⟨h1, h2⟩
        · left; rw [hv, h0, mul_zero]
        · right
          constructor
          · apply le_trans (by norm_num : 15 ≤ 34)
            apply ex_ge (h p c) 34 (by norm_num)
            rw [hv, abs_mul, abs_of_pos (by positivity : (0:ℝ) < (2:ℝ) ^ (-47:ℤ))]
            calc (2:ℝ) ^ ((34:ℕ) - 127 : ℤ) = (2:ℝ) ^ (-47:ℤ) * (2:ℝ) ^ (-46:ℤ) := by
                  rw [← zpow_add₀ two_ne_zero]; norm_num
              _ ≤ (2:ℝ) ^ (-47:ℤ) * |z| := mul_le_mul_of_nonneg_left h1 (by positivity)
          · apply ex_le127
            rw [hv, abs_mul, abs_of_pos (by positivity : (0:ℝ) < (2:ℝ) ^ (-47:ℤ))]
            calc (2:ℝ) ^ (-47:ℤ) * |z| ≤ (2:ℝ) ^ (-47:ℤ) * 51 := mul_le_mul_of_nonneg_left h2 (by positivity)
              _ < 2 := by norm_num [zpow_neg]
      · have hpay : c.val ∈ payloadCols := by
          unfold erCols at hc
          rcases List.mem_append.mp hc with h' | h'
          · exact absurd h' hcc
          · exact h'
        rw [show (h p c).val = (x p c).val from hho c hcc]
        rcases payload_mark hr c hpay with h0 | h6
        · left; exact h0
        · right
          have hhv : (h p c).val = (2:ℝ) ^ (-6:ℤ) := by rw [hho c hcc, h6]
          constructor
          · apply le_trans (by norm_num : 15 ≤ 121)
            apply ex_ge (h p c) 121 (by norm_num)
            rw [hhv, abs_of_pos (by positivity)]; norm_num
          · apply ex_le127; rw [hhv, abs_of_pos (by positivity)]; norm_num [zpow_neg]
  -- the layer and the MLP
  have hlayer : K.layer host.grp TM.Look.A10 x p = K.res h (K.mlpPart TM.Look.A10 h) p := rfl
  have hml := fun c => mark_mlp hK3 hB h p hmIn c
  refine ⟨fun c => ?_, fun c hc => ?_, fun c h1 h2 => ?_⟩
  · rw [hlayer]; exact (hml c).1
  · rw [hlayer, (hml c).2]
    have : c.val ∈ erCols := by
      unfold erCols
      rcases hc with h' | h'
      · exact List.mem_append_left _ h'
      · exact List.mem_append_right _ h'
    rw [if_pos this]
  · rw [hlayer, (hml c).2]
    have : c.val ∉ erCols := by
      unfold erCols
      intro h'
      rcases List.mem_append.mp h' with h'' | h''
      · exact h1 h''
      · exact h2 h''
    rw [if_neg this, hho c h1]

end TM.Look.P10A
