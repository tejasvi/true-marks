/-
TM.Look.P10Ye9: **layer 10 at a YES or GIVEN row whose position before is a MARK** (`yes_after_mark`): the row after the layer
is `Yes10` with the record the network writes there, the definition of the MARK's line (if any).
The copies are the found copy 2^-43, the DF copy 2^-49 df and the bit copies 2^-49 bit (the MARK after the parse holds 1 at
column 17 and 2^-6 or 0 in its payload, TM.Look.P10Ye8.payload_bits); the MLP (TM.Look.P10Ye6.out_yes) adds 5/4096 times the
record's code; a copy plus +-5/4096 rounds to +-5/4096.
-/
import TM.Look.P10Ye8

set_option maxRecDepth 100000
set_option exponentiation.threshold 600

open scoped BigOperators
open B16 NetSem NetSem2 TM.System1

namespace TM.Look.P10A

open Cert NetSem2.M3 TM.Look.P10C Models.Qwen3_4B TM.Look.P10M TM.Look.Data.PY TM.Look.P10Y

attribute [local irreducible] TM.Look.Data.PY.pyesBits TM.Look.Data.PY.pyesHat TM.Look.Data.PY.pyesBad

theorem copy_lt (k : ℕ) (hk : k < 60) : Q4.colCopy.getD k 0 < 2560 := by
  have := List.all_eq_true.mp erCols_lt (Q4.colCopy.getD k 0)
    (copy_erCols (getD_mem_of_lt (by have := chk_o.2.2; omega)))
  simpa using this

theorem copy_mem (k : ℕ) (hk : k < 60) : Q4.colCopy.getD k 0 ∈ Q4.colCopy := getD_mem_of_lt (by have := chk_o.2.2; omega)

theorem drop2_idx {c : ℕ} (hc : c ∈ Q4.colCopy.drop 2) : ∃ k, 2 ≤ k ∧ k < 60 ∧ Q4.colCopy.getD k 0 = c := by
  obtain ⟨t, ht, hte⟩ := index_of_mem hc
  have hl : Q4.colCopy.length = 60 := chk_o.2.2
  refine ⟨t + 2, by omega, by simp [hl] at ht; omega, ?_⟩
  rw [← hte, List.getD_eq_getElem _ _ (by simp [hl] at ht ⊢; omega), List.getD_eq_getElem _ _ (by simp [hl]; simp [hl] at ht; omega)]
  simp [List.getElem_drop, Nat.add_comm]

theorem eo0 (df b : Bool) : expectOut 0 df b = if df then 1 else 0 := by simp [expectOut]
theorem eo1 (df b : Bool) : expectOut 1 df b = 0 := by simp [expectOut]
theorem eoN {k : ℕ} (h2 : 2 ≤ k) (h24 : k < 24) (df b : Bool) :
    expectOut k df b = if df then (if b then 1 else -1) else 0 := by
  unfold expectOut; rw [if_neg (by omega), if_neg (by omega), if_pos h24]
theorem eoV {k : ℕ} (h24 : 24 ≤ k) (df b : Bool) : expectOut k df b = if df && b then 1 else 0 := by
  unfold expectOut; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
theorem rc0 (n : Nm) (v : ℕ) : recCopyVal n v 0 = 5 / 4096 := by simp [recCopyVal]
theorem rc1 (n : Nm) (v : ℕ) : recCopyVal n v 1 = (2:ℝ) ^ (-49:ℤ) := by simp [recCopyVal]
theorem rcN (n : Nm) (v : ℕ) {k : ℕ} (h2 : 2 ≤ k) (h24 : k < 24) :
    recCopyVal n v k = if codeBitN n (k - 2) then 5 / 4096 else -(5 / 4096) := by
  unfold recCopyVal; rw [if_neg (by omega), if_neg (by omega), if_pos h24]
theorem rcV (n : Nm) (v : ℕ) {k : ℕ} (h24 : 24 ≤ k) (h60 : k < 60) :
    recCopyVal n v k = if bcdN v ((k - 24) / 4) ((k - 24) % 4) then 5 / 4096 else 0 := by
  unfold recCopyVal; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h60]

set_option maxHeartbeats 8000000 in
/-- **layer 10 at a YES or GIVEN row behind a MARK** -/
theorem yes_after_mark (host : Net Vq dq Hq Gq mq Fq) (rowE : Fin Vq → Fin dq → B16) (hH : HostFacts host rowE)
    (hY : YesRows rowE) (K : Kernel) (hK : KernelRules K 1000000 host) (parse : List (Fin Vq) → Option (Line Nm)) {T : ℕ}
    (ts : Fin T → Fin Vq) (hsh : Shape q4 ts) (hheld : HeldBeforeVerdicts parse ts) (x : Fin T → Fin dq → B16)
    (hx : ParseOK host parse rowE ts x) (p : Fin T) (hpy : ts p = q4.YES ∨ ts p = q4.GIVEN) (js : Fin T)
    (hjs : js.val + 1 = p.val) (hjm : ts js = q4.MARK) :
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
  have heps0 : (0:ℝ) < 1 / 1000000 := by norm_num
  have hxb : ∀ j c, (x j c).fin ∧ |(x j c).val| ≤ 2 ^ 20 := fun j c => parseOK_small hH hx j c
  obtain ⟨hfin, hkeep, hcopyv, hxp⟩ := yes_resid host rowE hH hY K hK parse ts hsh x hx p hpy js hjs
  set h := K.res x (K.attnPart host.grp TM.Look.A10 x) with hhdef
  -- the MARK's line
  have hjv : js.val = p.val - 1 := by omega
  have hp0 : 0 < p.val := by omega
  have hjs' : (⟨p.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) p.isLt⟩ : Fin T) = js := Fin.ext (by simp [hjv])
  have hsome := hheld p hpy hp0 (by rw [hjs']; exact hjm)
  obtain ⟨L, hL⟩ := Option.isSome_iff_exists.mp hsome
  have hr := hx.marks js hjm
  rw [hjv, hL] at hr
  have hrec : recAt parse ts p = lineDefines L := by
    unfold recAt
    rw [if_pos hp0, if_pos (by rw [hjs']; exact hjm), hL]
    rfl
  rw [hrec]
  obtain ⟨hanc, hzero, h4⟩ := norm_mark hK3 hd x js (hx.marks js hjm)
  -- the copies
  have hcv : ∀ (k : ℕ) (hk : k < 60), (h p ⟨Q4.colCopy.getD k 0, copy_lt k hk⟩).val =
      (if k = 0 then (2:ℝ) ^ (-43:ℤ) else if lbit L k then (2:ℝ) ^ (-49:ℤ) else 0) ∧
      ((h p ⟨Q4.colCopy.getD k 0, copy_lt k hk⟩).val = 0 → h p ⟨Q4.colCopy.getD k 0, copy_lt k hk⟩ = 0#16) := by
    intro k hk
    obtain ⟨s, hs, _, hv, hpz⟩ := hcopyv k hk ⟨Q4.colCopy.getD k 0, copy_lt k hk⟩ rfl
    have has : (K.norm TM.Look.A10.n1 x js s).val = (if k = 0 then 16 else if lbit L k then 1 / 4 else 0) := by
      by_cases hk0 : k = 0
      · subst hk0
        rw [if_pos rfl]
        have : s = 17 := Fin.ext (by rw [hs, srcL_of 0 (by norm_num)]; rfl)
        rw [this]; exact hanc 17 (by decide)
      · rw [if_neg hk0]
        have hpb := payload_bits hr k (by omega) hk s hs
        unfold pv at hpb
        split_ifs at hpb ⊢ with hb
        · exact h4 s hpb
        · exact hzero s hpb
    refine ⟨?_, fun h0 => hpz ?_⟩
    · rw [hv, has]
      split_ifs <;> norm_num [zpow_neg]
    · rw [hv] at h0
      rcases mul_eq_zero.mp h0 with h' | h'
      · exact absurd h' (by positivity)
      · exact h'
  -- the row after the attention meets YesIn
  have hyin : YesIn (h p) := by
    refine ⟨hfin, fun c hc => ?_, fun c hc => ?_⟩
    · rw [hkeep c hc, hxp c]
    · obtain ⟨k, hk, hke⟩ := index_of_mem hc
      have hk60 : k < 60 := by have := chk_o.2.2; omega
      have hce : c = ⟨Q4.colCopy.getD k 0, copy_lt k hk60⟩ := Fin.ext hke.symm
      rw [hce, (hcv k hk60).1]
      split_ifs <;> norm_num [zpow_neg]
  obtain ⟨hnk, hnz, hn43, hn49, hn⟩ := yes_norm hK3 hd h p hyin
  obtain ⟨hx1, hx10, hx17, hxv⟩ := yes_fixed hK3 hd h p hyin
  set df : Bool := (lineDefines L).isSome with hdf
  set bitc : ℕ → Bool := fun c => lbit L (cidx c) with hbitc
  have hxb' : ∀ c, |(K.norm TM.Look.A10.n2 h p c).val| ≤ 2 ^ 10 := by
    intro c
    have hq := xrho_le (eps := 1 / 1000000) (by norm_num) (h p) c
    have h2 := (hn c).2
    have h3 : |(K.norm TM.Look.A10.n2 h p c).val| ≤ |(h p c).val / rho (1 / 1000000) (h p)| +
        (|(h p c).val / rho (1 / 1000000) (h p)| / 200 + (2:ℝ) ^ (-134:ℤ)) := by
      have := abs_sub_abs_le_abs_sub (K.norm TM.Look.A10.n2 h p c).val ((h p c).val / rho (1 / 1000000) (h p))
      linarith
    have h4 : (2:ℝ) ^ (-134:ℤ) ≤ 1 := by norm_num [zpow_neg]
    linarith
  have hR : RecRegime (K.norm TM.Look.A10.n2 h p) df bitc := by
    obtain ⟨-, h154, h161⟩ := chk_idx
    refine ⟨fun c => (hn c).1, hxb', hx1, hx10, hx17, hxv, ?_, ?_, fun c hc => ?_, fun hdf0 c hc => ?_⟩
    · have e : (154 : Fin 2560) = ⟨Q4.colCopy.getD 0 0, copy_lt 0 (by norm_num)⟩ :=
        Fin.ext (by show (154 : ℕ) = Q4.colCopy.getD 0 0; rw [h154])
      rw [e]; apply hn43; rw [(hcv 0 (by norm_num)).1, if_pos rfl]
    · have e : (161 : Fin 2560) = ⟨Q4.colCopy.getD 1 0, copy_lt 1 (by norm_num)⟩ :=
        Fin.ext (by show (161 : ℕ) = Q4.colCopy.getD 1 0; rw [h161])
      rw [e]
      have hv := (hcv 1 (by norm_num)).1
      rw [if_neg (by norm_num)] at hv
      have hl1 : lbit L 1 = df := by unfold lbit; rw [if_pos rfl]
      rw [hl1] at hv
      cases hdf' : df
      · rw [hdf'] at hv; simp only [Bool.false_eq_true, if_false] at hv ⊢; exact hnz _ hv
      · rw [hdf'] at hv; simp only [if_true] at hv ⊢; exact hn49 _ hv
    · obtain ⟨k, hk2, hk60, hke⟩ := drop2_idx hc
      have hce : c = ⟨Q4.colCopy.getD k 0, copy_lt k hk60⟩ := Fin.ext hke.symm
      have hb : bitc c.val = lbit L k := by
        show lbit L (cidx c.val) = lbit L k
        rw [← hke, cidx_of k hk60]
      rw [hb, hce]
      have hv := (hcv k hk60).1
      rw [if_neg (by omega)] at hv
      cases hlb : lbit L k
      · rw [hlb] at hv; simp only [Bool.false_eq_true, if_false] at hv ⊢; exact hnz _ hv
      · rw [hlb] at hv; simp only [if_true] at hv ⊢; exact hn49 _ hv
    · obtain ⟨k, hk2, hk60, hke⟩ := drop2_idx hc
      show lbit L (cidx c) = false
      rw [← hke, cidx_of k hk60]
      have hnone : lineDefines L = none := by
        cases hld : lineDefines L with
        | none => rfl
        | some _ => rw [hdf, hld] at hdf0; simp at hdf0
      unfold lbit
      rw [if_neg (by omega), hnone]
      split_ifs <;> rfl
  -- the MLP's outputs
  have hout := fun c => out_yes hK3 hB.sg hB.sd hB.g hB.gb hB.ub hB.u hB.dn (K.norm TM.Look.A10.n2 h) p hR c
  have hlayer : K.layer host.grp TM.Look.A10 x p = K.res h (K.mlpPart TM.Look.A10 h) p := rfl
  rw [hlayer]
  have hres : ∀ c : Fin 2560, IsRound ((h p c).val + (K.mlpPart TM.Look.A10 h p c).val) (K.res h (K.mlpPart TM.Look.A10 h) p c) := by
    intro c
    have hof := (hout c).1
    have hb1 : |(h p c).val| ≤ 2 ^ 20 := yesIn_bd hyin c
    have hb2 : |(K.mlpPart TM.Look.A10 h p c).val| ≤ 1 := by
      by_cases hcc : c.val ∈ Q4.colCopy
      · obtain ⟨k, hk, hke⟩ := index_of_mem hcc
        have hk60 : k < 60 := by have := chk_o.2.2; omega
        show |(K.lin TM.Look.A10.dn (K.hidden TM.Look.A10 (K.norm TM.Look.A10.n2 h)) p c).val| ≤ 1
        rw [(hout c).2.1 k hk60 hke.symm]
        unfold expectOut
        split_ifs <;> norm_num [zpow_neg]
      · show |(K.lin TM.Look.A10.dn (K.hidden TM.Look.A10 (K.norm TM.Look.A10.n2 h)) p c).val| ≤ 1
        rw [(hout c).2.2 hcc]; norm_num
    exact hK3.add_ok (fun i : Fin T × Fin dq => h i.1 i.2) (fun i => K.mlpPart TM.Look.A10 h i.1 i.2) (p, c)
      (hfin c) hof (by
        show |(h p c).val + (K.mlpPart TM.Look.A10 h p c).val| ≤ _
        have := abs_add_le (h p c).val (K.mlpPart TM.Look.A10 h p c).val
        have : (2:ℝ) ^ 20 + 1 ≤ (2:ℝ) ^ (120:ℤ) := by norm_num
        linarith)
  have hmv : ∀ (k : ℕ) (hk : k < 60), (K.mlpPart TM.Look.A10 h p ⟨Q4.colCopy.getD k 0, copy_lt k hk⟩).val =
      ((5 * expectOut k df (if k < 2 then false else lbit L k) : ℤ) : ℝ) * (2:ℝ) ^ (-12:ℤ) := by
    intro k hk
    have := (hout ⟨Q4.colCopy.getD k 0, copy_lt k hk⟩).2.1 k hk rfl
    have hb : (if k < 2 then false else bitc (Q4.colCopy.getD k 0)) = (if k < 2 then false else lbit L k) := by
      split_ifs
      · rfl
      · show lbit L (cidx (Q4.colCopy.getD k 0)) = lbit L k; rw [cidx_of k hk]
    rw [hb] at this
    exact this
  -- the copy columns after the layer
  have hfinal : ∀ (k : ℕ) (hk : k < 60),
      (K.res h (K.mlpPart TM.Look.A10 h) p ⟨Q4.colCopy.getD k 0, copy_lt k hk⟩).val =
        (match lineDefines L with
          | some (n, v) => recCopyVal n v k
          | none => if k = 0 then (2:ℝ) ^ (-43:ℤ) else 0) ∧
      ((K.res h (K.mlpPart TM.Look.A10 h) p ⟨Q4.colCopy.getD k 0, copy_lt k hk⟩).val = 0 →
        K.res h (K.mlpPart TM.Look.A10 h) p ⟨Q4.colCopy.getD k 0, copy_lt k hk⟩ = 0#16) := by
    intro k hk
    set c : Fin 2560 := ⟨Q4.colCopy.getD k 0, copy_lt k hk⟩ with hcd
    obtain ⟨hhv, hhpz⟩ := hcv k hk
    have hmvk := hmv k hk
    have hr := hres c
    have hof := (hout c).1
    -- when the output is 0, the copy stays
    have hstay : (K.mlpPart TM.Look.A10 h p c).val = 0 →
        (K.res h (K.mlpPart TM.Look.A10 h) p c).val = (h p c).val ∧
        ((K.res h (K.mlpPart TM.Look.A10 h) p c).val = 0 → K.res h (K.mlpPart TM.Look.A10 h) p c = 0#16) := by
      intro h0
      have hv := hr.exact (hfin c) (by rw [h0, add_zero])
      refine ⟨hv, fun hz => ?_⟩
      have hpz := hhpz (by rw [← hv]; exact hz)
      exact hK3.add_pz (fun i : Fin T × Fin dq => h i.1 i.2) (fun i => K.mlpPart TM.Look.A10 h i.1 i.2) (p, c) hpz hof h0
    have hsmall : |(h p c).val| ≤ (2:ℝ) ^ (-43:ℤ) := by
      rw [hhv]
      split_ifs
      · rw [abs_of_pos (by positivity)]
      · rw [abs_of_pos (by positivity)]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      · rw [abs_zero]; positivity
    have hnz5 : ∀ s : ℝ, (s = 5 / 4096 ∨ s = -(5 / 4096)) → (K.mlpPart TM.Look.A10 h p c).val = s →
        (K.res h (K.mlpPart TM.Look.A10 h) p c).val = s := by
      intro s hs hms
      rw [hms] at hr
      exact round_5 hr hsmall hs
    cases hld : lineDefines L with
    | none =>
      have hdf0 : df = false := by rw [hdf, hld]; rfl
      have hlb : ∀ k', 1 ≤ k' → lbit L k' = false := by
        intro k' hk'; unfold lbit; rw [hld]; split_ifs <;> rfl
      have hout0 : (K.mlpPart TM.Look.A10 h p c).val = 0 := by
        rw [hmvk, hdf0]
        by_cases hk0 : k = 0
        · rw [hk0, eo0]; simp
        · by_cases hk1 : k = 1
          · rw [hk1, eo1]; simp
          · by_cases hk24 : k < 24
            · rw [eoN (by omega) hk24]; simp
            · rw [eoV (by omega)]; simp
      obtain ⟨h1, h2⟩ := hstay hout0
      refine ⟨?_, h2⟩
      simp only
      rw [h1, hhv]
      by_cases hk0 : k = 0
      · rw [if_pos hk0, if_pos hk0]
      · rw [if_neg hk0, if_neg hk0, hlb k (by omega)]; simp
    | some nv =>
      obtain ⟨n, v⟩ := nv
      have hdf1 : df = true := by rw [hdf, hld]; rfl
      simp only
      by_cases hk0 : k = 0
      · subst hk0
        have hm5 : (K.mlpPart TM.Look.A10 h p c).val = 5 / 4096 := by
          rw [hmvk, hdf1, eo0]; norm_num [zpow_neg]
        have := hnz5 (5 / 4096) (Or.inl rfl) hm5
        refine ⟨by rw [this, rc0], fun hz => by rw [this] at hz; norm_num at hz⟩
      · by_cases hk1 : k = 1
        · subst hk1
          have hout0 : (K.mlpPart TM.Look.A10 h p c).val = 0 := by rw [hmvk, eo1]; simp
          obtain ⟨h1, h2⟩ := hstay hout0
          have hl1 : lbit L 1 = true := by unfold lbit; rw [if_pos rfl, hld]; rfl
          refine ⟨?_, h2⟩
          rw [h1, hhv, if_neg (by norm_num), hl1, rc1]; simp
        · by_cases hk24 : k < 24
          · have hlb : lbit L k = codeBitN n (k - 2) := by unfold lbit; rw [if_neg hk1, if_pos hk24, hld]
            have hbsel : (if k < 2 then false else lbit L k) = codeBitN n (k - 2) := by rw [if_neg (by omega), hlb]
            cases hcb : codeBitN n (k - 2) with
            | true =>
              have hm5 : (K.mlpPart TM.Look.A10 h p c).val = 5 / 4096 := by
                rw [hmvk, hdf1, hbsel, hcb, eoN (by omega) hk24]; norm_num [zpow_neg]
              have hres5 := hnz5 _ (Or.inl rfl) hm5
              refine ⟨by rw [hres5, rcN n v (by omega) hk24, hcb]; simp, fun hz => by rw [hres5] at hz; norm_num at hz⟩
            | false =>
              have hm5 : (K.mlpPart TM.Look.A10 h p c).val = -(5 / 4096) := by
                rw [hmvk, hdf1, hbsel, hcb, eoN (by omega) hk24]; norm_num [zpow_neg]
              have hres5 := hnz5 _ (Or.inr rfl) hm5
              refine ⟨by rw [hres5, rcN n v (by omega) hk24, hcb]; simp, fun hz => by rw [hres5] at hz; norm_num at hz⟩
          · have hlb : lbit L k = bcdN v ((k - 24) / 4) ((k - 24) % 4) := by
              unfold lbit; rw [if_neg hk1, if_neg hk24, hld]
            have hbsel : (if k < 2 then false else lbit L k) = bcdN v ((k - 24) / 4) ((k - 24) % 4) := by
              rw [if_neg (by omega), hlb]
            cases hbit : bcdN v ((k - 24) / 4) ((k - 24) % 4) with
            | true =>
              have hm5 : (K.mlpPart TM.Look.A10 h p c).val = 5 / 4096 := by
                rw [hmvk, hdf1, hbsel, hbit, eoV (by omega)]; norm_num [zpow_neg]
              have hres5 := hnz5 _ (Or.inl rfl) hm5
              refine ⟨by rw [hres5, rcV n v (by omega) hk, hbit]; simp, fun hz => by rw [hres5] at hz; norm_num at hz⟩
            | false =>
              have hout0 : (K.mlpPart TM.Look.A10 h p c).val = 0 := by
                rw [hmvk, hdf1, hbsel, hbit, eoV (by omega)]; simp
              obtain ⟨h1, h2⟩ := hstay hout0
              refine ⟨?_, h2⟩
              rw [h1, hhv, if_neg hk0, hlb, hbit, rcV n v (by omega) hk, hbit]; simp
  -- Yes10
  have hcopy_at : ∀ (i : ℕ) (hi : i < 60), at' (K.res h (K.mlpPart TM.Look.A10 h) p) (cCopy i) =
      (K.res h (K.mlpPart TM.Look.A10 h) p ⟨Q4.colCopy.getD i 0, copy_lt i hi⟩).val := by
    intro i hi
    unfold cCopy
    exact at'_eq _ ⟨Q4.colCopy.getD i 0, copy_lt i hi⟩
  refine ⟨fun c hc => ?_, fun c => (hres c).1, fun c hc h0 => ?_, fun c hc => ?_, ?_⟩
  · -- outside the copy columns: bit for bit
    have hmo : (K.mlpPart TM.Look.A10 h p c).fin ∧ (K.mlpPart TM.Look.A10 h p c).val = 0 :=
      ⟨(hout c).1, (hout c).2.2 hc⟩
    have hhx : h p c = x p c := hkeep c hc
    have hx0 : (h p c).val ≠ 0 ∨ h p c = 0#16 := by
      rw [hhx]
      have hnm : ts p ≠ q4.MARK := by rcases hpy with h' | h' <;> rw [h'] <;> decide
      have hp' := hH.plain (ts p) hnm
      rw [← hx.others p hnm] at hp'
      exact hp'.zero c
    rw [← hhx]
    exact keep_bits hK3.toOk2 (fun i : Fin T × Fin dq => h i.1 i.2) (fun i => K.mlpPart TM.Look.A10 h i.1 i.2) (p, c)
      (hfin c) hmo.1 hmo.2 hx0 (yesIn_bd hyin c)
  · obtain ⟨k, hk, hke⟩ := index_of_mem hc
    have hk60 : k < 60 := by have := chk_o.2.2; omega
    have hce : c = ⟨Q4.colCopy.getD k 0, copy_lt k hk60⟩ := Fin.ext hke.symm
    rw [hce] at h0 ⊢
    exact (hfinal k hk60).2 h0
  · obtain ⟨k, hk, hke⟩ := index_of_mem hc
    have hk60 : k < 60 := by have := chk_o.2.2; omega
    have hce : c = ⟨Q4.colCopy.getD k 0, copy_lt k hk60⟩ := Fin.ext hke.symm
    rw [hce, (hfinal k hk60).1]
    cases lineDefines L with
    | none =>
      simp only
      split_ifs
      · right; rw [abs_of_pos (by positivity)]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      · left; rfl
    | some nv =>
      obtain ⟨n, v⟩ := nv
      simp only
      unfold recCopyVal
      split_ifs <;> first | (left; rfl) | (right; norm_num [zpow_neg])
  · cases hld : lineDefines L with
    | none =>
      simp only
      refine ⟨fun i hi => ?_, fun b hb => ?_⟩
      · rw [hcopy_at i hi, (hfinal i hi).1, hld]
        simp only
        split_ifs
        · rw [abs_of_pos (by positivity)]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        · rw [abs_zero]; positivity
      · rw [hcopy_at (2 + b) (by omega), (hfinal (2 + b) (by omega)).1, hld]
        simp only
        rw [if_neg (by omega), abs_zero]; positivity
    | some nv =>
      obtain ⟨n, v⟩ := nv
      simp only
      intro i hi
      rw [hcopy_at i hi, (hfinal i hi).1, hld]

end TM.Look.P10A
