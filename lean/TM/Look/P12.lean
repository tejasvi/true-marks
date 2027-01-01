/-
TM.Look.P12: part P12 of the look-up lemma (TM.Look.Inner), layer 12 of the true-marks file (the conversion).
* Every row but a MARK's stays as it is (the joint paper's `layer_quiet2`): the rows of ordinary tokens are the host's plain rows;
  the rows of YES and GIVEN after layer 10 are the zeroed verdict row PYES with the record copies in the 60 copy columns, and they
  are plain too: the copies sit off the veto's support and off the thresholds (reserved columns), and they add at most
  60 (5/4096)^2 to the squares, so the full veto's margin 39,000 at PYES still covers Kv = Kn / 2^65 (`plain_yes10`).
* At a MARK the row after layer 11 is in integer form with the shifts s12 (TM.Look.P12Row), the integer model of layer 12 runs
  in its regime (TM.Look.P12Step), so the real layer computes it (TM.Look.MarkE3.layer_intE), and the new row is the `LookRow`
  of the line (TM.Look.P12Sem).
`p12`: P12 for the file's layer 12 and the weights of the file's layer 11.
-/
import TM.Look.P12Sem
import TM.Look.P12ChkA
import TM.Look.Chk.L12
import TM.Parse.MarkChain

set_option maxRecDepth 100000

open scoped BigOperators
open B16 NetSem NetSem2 TM.System1

namespace TM.Look.P12

open Cert TM.Parse

/-- layer 12 of the file -/
abbrev A12f : Layer dq Hq Gq mq Fq := layerOf TM.Look.Data.L12.B Models.Qwen3_4B.vq 2560 32 8 64 9728

/-! ## 1. The rows of YES and GIVEN after layer 10 are plain -/

theorem copy_chk : Q4.colCopy.length = 60 ∧ Q4.colCopy.all (fun c => decide (c < 2560) && fld Models.Qwen3_4B.vq c == 0 &&
    fld Q4.tqZ c == 0 && fld TM.Parse.PYES c == 0) = true := by decide +kernel

theorem copy_card' : (Finset.univ.filter (fun c : Fin 2560 => copyM.testBit c.val = true)).card = 60 := by decide +kernel

theorem copy_card : (Finset.univ.filter (fun c : Fin 2560 => c.val ∈ Q4.colCopy)).card = 60 := by
  rw [Finset.filter_congr (fun c _ => (testBit_maskOf Q4.colCopy c.val).symm)]
  exact copy_card'

theorem copy_facts {c : ℕ} (hc : c ∈ Q4.colCopy) : c < 2560 ∧ fld Models.Qwen3_4B.vq c = 0 ∧ fld Q4.tqZ c = 0 ∧
    fld TM.Parse.PYES c = 0 := by
  have h := List.all_eq_true.mp copy_chk.2 c hc
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem recCopyVal_abs (n : Nm) (v i : ℕ) : |recCopyVal n v i| ≤ 5 / 4096 := by
  unfold recCopyVal
  have h49 : (2:ℝ) ^ (-49:ℤ) ≤ 5 / 4096 := by norm_num
  have h49p : (0:ℝ) < (2:ℝ) ^ (-49:ℤ) := by positivity
  split_ifs
  · rw [abs_of_pos (by norm_num)]
  · rw [abs_of_pos h49p]; exact h49
  · rw [abs_of_pos (by norm_num)]
  · rw [abs_neg, abs_of_pos (by norm_num)]
  · rw [abs_of_pos (by norm_num)]
  · norm_num
  · norm_num

theorem yes10_small {rec : Option (Nm × ℕ)} {e r : Fin dq → B16} (h : Yes10 rec e r) (c : Fin dq)
    (hc : c.val ∈ Q4.colCopy) : |(r c).val| ≤ 5 / 4096 := by
  obtain ⟨i, hi, hci⟩ := getD_of_mem hc
  rw [copy_chk.1] at hi
  have ha : at' r (cCopy i) = (r c).val := by
    unfold cCopy; rw [hci, at'_eq]
  have hcp := h.copy
  cases rec with
  | some nv =>
    obtain ⟨n, v⟩ := nv
    simp only at hcp
    rw [← ha, hcp i hi]; exact recCopyVal_abs n v i
  | none =>
    simp only at hcp
    have := hcp.1 i hi
    rw [ha] at this
    exact this.trans (by norm_num)

theorem vetoFull_copy {c : Fin dq} (hc : c.val ∈ Q4.colCopy) : vetoFull c = 0 := by
  unfold vetoFull vecV vdec
  rw [(copy_facts hc).2.1]; simp

theorem thrZ_copy {c : Fin dq} (hc : c.val ∈ Q4.colCopy) : (thrZ c).val = 0 := by
  unfold thrZ Cert.rowE
  rw [(copy_facts hc).2.2.1]
  exact val_zero16

theorem Kv_le : Kv ≤ 25000 := by unfold Kv Models.Qwen3_4B.Kn; norm_num

theorem Kv_pos : 0 < Kv := by unfold Kv Models.Qwen3_4B.Kn; norm_num

/-- **the row of YES or GIVEN after layer 10 is plain** -/
theorem plain_yes10 {rec : Option (Nm × ℕ)} {e r : Fin dq → B16} (h : Yes10 rec e r) (hp : PlainRow e)
    (hy : VetoMargin vetoFull Kyes e) (he0 : ∀ c : Fin dq, c.val ∈ Q4.colCopy → (e c).val = 0) : PlainRow r := by
  refine ⟨h.fin, fun c => ?_, fun c => ?_, fun c => ?_, ?_, fun c => ?_⟩
  · by_cases hc : c.val ∈ Q4.colCopy
    · exact (yes10_small h c hc).trans (by norm_num)
    · rw [h.keep c hc]; exact hp.size c
  · by_cases hc : c.val ∈ Q4.colCopy
    · by_cases h0 : (r c).val = 0
      · right; exact h.pz c hc h0
      · left; exact h0
    · rw [h.keep c hc]; exact hp.zero c
  · by_cases hc : c.val ∈ Q4.colCopy
    · exact h.normal c hc
    · rw [h.keep c hc]; exact hp.normal c
  · -- the veto: the same sums, a slightly larger norm
    have hterm : ∀ c, vetoFull c * (r c).val = vetoFull c * (e c).val := by
      intro c
      by_cases hc : c.val ∈ Q4.colCopy
      · rw [vetoFull_copy hc]; ring
      · rw [h.keep c hc]
    unfold VetoMargin at hy ⊢
    simp only [hterm]
    refine hy.trans ?_
    -- Kv rho(r) <= Kyes rho(e)
    have hsq : ∀ c, (r c).val ^ 2 ≤ (e c).val ^ 2 + (if c.val ∈ Q4.colCopy then (5 / 4096 : ℝ) ^ 2 else 0) := by
      intro c
      by_cases hc : c.val ∈ Q4.colCopy
      · rw [if_pos hc, he0 c hc]
        have := yes10_small h c hc
        have h2 : (r c).val ^ 2 ≤ (5 / 4096) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
        linarith
      · rw [if_neg hc, h.keep c hc]; simp
    have hS : ∑ c, (r c).val ^ 2 ≤ ∑ c, (e c).val ^ 2 + 60 * (5 / 4096) ^ 2 := by
      calc ∑ c, (r c).val ^ 2 ≤ ∑ c, ((e c).val ^ 2 + (if c.val ∈ Q4.colCopy then (5 / 4096 : ℝ) ^ 2 else 0)) :=
            Finset.sum_le_sum fun c _ => hsq c
        _ = ∑ c, (e c).val ^ 2 + 60 * (5 / 4096) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, copy_card]
          simp
    unfold rho
    rw [Fintype.card_fin]
    set Ae := (∑ c, (e c).val ^ 2) / (2560 : ℕ) + 1 / 1000000 with hAe
    set Ar := (∑ c, (r c).val ^ 2) / (2560 : ℕ) + 1 / 1000000 with hAr
    have hSe : 0 ≤ ∑ c, (e c).val ^ 2 := Finset.sum_nonneg fun c _ => sq_nonneg _
    have hAe1 : 1 / 1000000 ≤ Ae := by
      rw [hAe]
      have : (0:ℝ) ≤ (∑ c, (e c).val ^ 2) / (2560 : ℕ) := by positivity
      linarith
    have hArle : Ar ≤ Ae + 60 * (5 / 4096) ^ 2 / 2560 := by
      rw [hAr, hAe]; push_cast
      have := div_le_div_of_nonneg_right hS (by norm_num : (0:ℝ) ≤ 2560)
      rw [add_div] at this
      linarith
    have hKv := Kv_le
    have hKv0 := Kv_pos
    have hmain : Kv ^ 2 * Ar ≤ Kyes ^ 2 * Ae := by
      unfold Kyes
      have h1 : Kv ^ 2 * Ar ≤ 25000 ^ 2 * (Ae + 60 * (5 / 4096) ^ 2 / 2560) := by
        have : Kv ^ 2 ≤ 25000 ^ 2 := pow_le_pow_left₀ hKv0.le hKv 2
        have hAr0 : 0 ≤ Ar := by rw [hAr]; positivity
        calc Kv ^ 2 * Ar ≤ 25000 ^ 2 * Ar := by gcongr
          _ ≤ 25000 ^ 2 * (Ae + 60 * (5 / 4096) ^ 2 / 2560) := by gcongr
      nlinarith
    have hsqrt : Kv * Real.sqrt Ar ≤ Kyes * Real.sqrt Ae := by
      have hy0 : (0:ℝ) ≤ Kyes := by unfold Kyes; norm_num
      rw [← Real.sqrt_sq hKv0.le, ← Real.sqrt_sq hy0, ← Real.sqrt_mul (sq_nonneg _), ← Real.sqrt_mul (sq_nonneg _)]
      exact Real.sqrt_le_sqrt hmain
    linarith
  · by_cases hc : c.val ∈ Q4.colCopy
    · rw [thrZ_copy hc]; simp
    · rw [h.keep c hc]; exact hp.thr c

/-! ## 2. Layer 12 is silent at every row but a MARK's -/

theorem tqZ_eq : Q4.tqZ = TM.Parse.tqZ := by decide

theorem two_Kh' : (TM.Parse.Kh : ℝ) / 2 ^ 64 = Kv := by
  unfold Kv
  have h := TM.Parse.two_Kh
  have h2 : ((2 * TM.Parse.Kh : ℕ) : ℝ) = (Models.Qwen3_4B.Kn : ℝ) := by exact_mod_cast h
  push_cast at h2
  rw [← h2]; ring

/-- the table conditions of the block check for rows that are plain -/
theorem tableOK_of_plain {E : Fin Vq → Fin dq → B16} {ord : Fin Vq → Prop} (h : ∀ t, ord t → PlainRow (E t)) :
    TableOK E ord (1 / 1000000) (vecV Models.Qwen3_4B.vq 2560) ((TM.Parse.Kh : ℝ) / 2 ^ 64) (Cert.rowE TM.Parse.tqZ 2560) := by
  refine ⟨fun t ht c => ?_, fun t ht => ?_⟩
  · have hp := h t ht
    refine ⟨hp.fin c, hp.zero c, hp.size c, ?_⟩
    have := hp.thr c
    unfold thrZ at this; rw [tqZ_eq] at this; exact this
  · have hv := (h t ht).veto
    unfold VetoMargin vetoFull at hv
    rw [two_Kh']
    exact hv

/-- a shape of the host's matrices -/
theorem sh2_of' {ι κ : Type} [Fintype ι] [Fintype κ] {a b : ℕ} (hi : Fintype.card ι = a) (hk : Fintype.card κ = b)
    (hb : b ≤ 131072) (hm : (a, b) ∈ shapes Vq dq Hq Gq mq Fq) : Sh2 (shapes Vq dq Hq Gq mq Fq) ι κ := by
  unfold Sh2; rw [hi, hk]; exact ⟨hb, hm⟩

/-- the block conditions of layer 12 for the host's shapes -/
theorem block12 : BlockOK (shapes Vq dq Hq Gq mq Fq) (normLens dq mq) A12f
    ((TM.Look.Data.L12.B.bN : ℝ) / TM.Look.Data.L12.B.bD) (vecV Models.Qwen3_4B.vq 2560) ((TM.Parse.Kh : ℝ) / 2 ^ 64)
    (Cert.rowE TM.Parse.tqZ 2560) :=
  TM.Look.Chk.L12.block_ok (by unfold Sz2 normLens; decide) (by unfold Sz2 normLens; decide)
    (sh2_of' (a := 4096) (b := 2560) (by simp [HD]) (by simp) (by norm_num) (by decide))
    (sh2_of' (a := 1024) (b := 2560) (by simp [HD]) (by simp) (by norm_num) (by decide))
    (sh2_of' (a := 2560) (b := 4096) (by simp) (by simp [HD]) (by norm_num) (by decide))
    (sh2_of' (a := 9728) (b := 2560) (by simp) (by simp) (by norm_num) (by decide))
    (sh2_of' (a := 2560) (b := 9728) (by simp) (by simp) (by norm_num) (by decide))

/-- **layer 12 is silent** at a row of a token other than MARK whose row is plain, when every other token's input row is
plain -/
theorem quiet12 {host : Net Vq dq Hq Gq mq Fq} {rowE : Fin Vq → Fin dq → B16} {K : Kernel}
    (hK : KernelRules K 1000000 host) {T : ℕ} {ts : Fin T → Fin Vq} (hsh : Shape q4 ts) (z : Fin T → Fin dq → B16)
    (hall : ∀ j c, (z j c).fin ∧ |(z j c).val| ≤ 2 ^ 20) (j : Fin T) (hj : ts j ≠ q4.MARK) (hpz : PlainRow (z j))
    (hplain : ∀ t, t ≠ q4.MARK → PlainRow (inRow host rowE t)) :
    K.layer host.grp A12f z j = z j := by
  let E : Fin Vq → Fin dq → B16 := Function.update (inRow host rowE) (ts j) (z j)
  have hE : ∀ t, t ≠ q4.MARK → PlainRow (E t) := by
    intro t ht
    by_cases h : t = ts j
    · subst h; simp only [E, Function.update_self]; exact hpz
    · simp only [E, Function.update_of_ne h]; exact hplain t ht
  have hQ := quiet_of_ok (by norm_num) (tableOK_of_plain hE) block12
  show K.layerG true host.grp A12f z j = z j
  exact layer_quiet2 hK.1.toOk2 (by norm_num) hQ z (ts j) j hsh.1 hall (by simp [E]) hj

/-! ## 3. Part P12 -/

theorem yes_ne_mark : q4.YES ≠ q4.MARK := by decide
theorem given_ne_mark : q4.GIVEN ≠ q4.MARK := by decide

/-- every entry of a MARK row in integer form with the shifts s12 is at most 1 in size -/
theorem intRowE_bound {y : Fin 2560 → B16} {z : Fin 2560 → ℤ} (h : IntRowE y z s12) (c : Fin 2560) :
    (y c).fin ∧ |(y c).val| ≤ 1 := by
  refine ⟨h.fin c, ?_⟩
  by_cases hc : c.val ∈ anc
  · rw [h.at_anc c hc]; norm_num
  · rw [h.at_code c hc, abs_mul, abs_of_pos (by positivity : (0:ℝ) < (2:ℝ) ^ (-14 - (s12 c.val : ℤ)))]
    have hz : |(z c : ℝ)| ≤ 256 := by exact_mod_cast h.small c
    have h2 : (2:ℝ) ^ (-14 - (s12 c.val : ℤ)) ≤ (2:ℝ) ^ (-14:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    calc |(z c : ℝ)| * (2:ℝ) ^ (-14 - (s12 c.val : ℤ)) ≤ 256 * (2:ℝ) ^ (-14:ℤ) := by gcongr
      _ ≤ 1 := by norm_num

/-- what the streams say at a MARK -/
theorem mark_data {host : Net Vq dq Hq Gq mq Fq} {rowE : Fin Vq → Fin dq → B16} {Env : Type}
    {parse : List (Fin Vq) → Option (Line Nm)} {R : RuleSystem Vq Nm ℕ Env} {T : ℕ} {ts : Fin T → Fin Vq}
    {x y z : Fin T → Fin dq → B16} (hx : ParseOK host parse rowE ts x) (hy : Stream10 parse ts x y)
    (hz : Stream11 parse R ts (llW A11f) x y z) (j : Fin T) (hj : ts j = q4.MARK) :
    ∃ lk, ParseRow (okParse parse (lineAt q4 ts j.val)) (x j) ∧ Mark10 (x j) (y j) ∧
      Mark11 (y j) (z j) (llTarget (llW A11f) lk) ∧
      LkOK (okParse parse (lineAt q4 ts j.val)) lk (lookupsAt parse R ts j.val) (x j) := by
  have hx' := hx.marks j hj
  have h10 := hy.mark j hj
  have hm := hz.mark j hj
  have hla : lookupsAt parse R ts j.val = match okParse parse (lineAt q4 ts j.val) with
      | some L => lookups R (recordsBefore q4 ts j.val) L
      | none => fun _ => none := rfl
  generalize okParse parse (lineAt q4 ts j.val) = pl at hx' hm hla ⊢
  cases pl with
  | some L =>
    simp only at hla
    obtain ⟨h11, hsm⟩ := hm
    refine ⟨lookupsAt parse R ts j.val, hx', h10, h11, rfl, fun s => ?_, hsm⟩
    rw [hla]
    unfold lookups
    cases lineSlot L s with
    | none => simp
    | some o => cases o <;> simp
  | none =>
    simp only at hla
    obtain ⟨lk, hname, h11⟩ := hm
    exact ⟨lk, hx', h10, h11, hname, fun s => by rw [hla]⟩

/-- **P12** for the file's layer 12 and the weights of the file's layer 11 -/
theorem p12 : P12 A12f (llW A11f) := by
  intro host rowE hHF hY K hK Env parse R T ts hsh hheld x hx y hy z hz
  -- the rows of tokens other than MARK after layer 11 are plain
  have hzplain : ∀ j, ts j ≠ q4.MARK → PlainRow (z j) := by
    intro j hj
    rw [hz.ord j hj]
    by_cases hv : ts j = q4.YES ∨ ts j = q4.GIVEN
    · have hy10 := hy.verd j hv
      rw [hx.others j hj] at hy10
      refine plain_yes10 hy10 (hHF.plain _ hj) (hHF.yes _ hv) (fun c hc => ?_)
      have hnew : q4.isNew (ts j) := by
        unfold Format.isNew; rcases hv with h | h
        · right; left; exact h
        · right; right; right; exact h
      unfold inRow
      rw [if_pos hnew]
      have hrow : rowE (ts j) = Cert.rowE TM.Parse.PYES dq := by
        rcases hv with h | h
        · rw [h]; exact hY.1
        · rw [h]; exact hY.2
      rw [hrow]
      unfold Cert.rowE
      rw [(copy_facts hc).2.2.2]
      exact val_zero16
    · push Not at hv
      rw [hy.ord j hj hv.1 hv.2, hx.others j hj]
      exact hHF.plain _ hj
  -- every row is small
  have hall : ∀ j c, (z j c).fin ∧ |(z j c).val| ≤ 2 ^ 20 := by
    intro j c
    by_cases hj : ts j = q4.MARK
    · obtain ⟨lk, hx', h10, h11, -⟩ := mark_data hx hy hz j hj
      obtain ⟨hint, -⟩ := in_row hx' h10 h11
      obtain ⟨h1, h2⟩ := intRowE_bound hint c
      exact ⟨h1, h2.trans (by norm_num)⟩
    · have hp := hzplain j hj
      exact ⟨hp.fin c, hp.size c⟩
  have hall56 : ∀ j c, (z j c).fin ∧ |(z j c).val| ≤ (2:ℝ) ^ (56:ℤ) := fun j c =>
    ⟨(hall j c).1, (hall j c).2.trans (by norm_num)⟩
  have hq : ∀ j, ts j ≠ q4.MARK → K.layer host.grp A12f z j = z j := fun j hj =>
    quiet12 hK hsh z hall j hj (hzplain j hj) hHF.plain
  refine ⟨fun j hj => ?_, fun j h1 h2 h3 => ?_, fun j hv c => ?_, fun j hj => ?_⟩
  · -- a MARK row: the integer model of layer 12 in its regime, and the LookRow of the line
    obtain ⟨lk, hx', h10, h11, hlk⟩ := mark_data hx hy hz j hj
    obtain ⟨hint, hin⟩ := in_row hx' h10 h11
    have hreg : RegimeE s12 TM.Look.Data.L12.B Models.Qwen3_4B.vq (zN (fun c : Fin 2560 => zOf (z j) c.val))
        (outZ (zOf (z j))) := by
      rw [zN_eq hin.wide]; exact regime hin
    have hrow := layer_intE hK.1 rfl block12 s12_ok data_ok vq_anc host.grp hsh.1 z hall56 j hint
      (fun c hc => hin.veto c.val hc) hreg
    exact look_row hx' h10 h11 hlk hin hrow
  · -- the rows of ordinary tokens
    rw [hq j h1, hz.ord j h1, hy.ord j h1 h2 h3, hx.others j h1]
  · -- the rows of YES and GIVEN
    have hj : ts j ≠ q4.MARK := by
      rcases hv with h | h
      · rw [h]; exact yes_ne_mark
      · rw [h]; exact given_ne_mark
    rw [hq j hj, hz.ord j hj]
    have hy10 := hy.verd j hv
    rw [hx.others j hj] at hy10
    exact ⟨fun hc => hy10.keep c hc, fun hc => ⟨hy10.fin c, (yes10_small hy10 c hc).trans (by norm_num)⟩⟩
  · -- every row but a MARK's is plain
    rw [hq j hj]; exact hzplain j hj

end TM.Look.P12

#print axioms TM.Look.P12.p12
