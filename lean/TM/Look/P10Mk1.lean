/-
TM.Look.P10Mk1: the values that layer 10's copy head reads at the position before a MARK, YES or GIVEN row.
At every position, the normalised entry of each of the 60 source columns (column 17, DF, DB, DV) is 0 or between 2^-46 and 51
in size (`GoodV`, `src_good`):
* at a MARK after the parse: 16 at column 17, and 0 or 1/4 in the payload (TM.Look.P10Pick.norm_mark);
* at any other position the row is plain: every entry is at least its column's threshold in size (PlainRow.thr; the
  thresholds of the payload are at least 2^-25), column 17 is 0 at YES and GIVEN (PYES) and at least the joint certificate's
  threshold (at least 2^-25) at every other token (HostFacts.thrOrd); with rho <= 2^20 + 1 the normalised entry is then at
  least 2^-46; and every normalised entry is at most 50.6 (1 + 1/200) + 2^-134 <= 51.
-/
import TM.Look.P10Pick

set_option maxRecDepth 100000

open scoped BigOperators
open B16 NetSem NetSem2 TM.System1

namespace TM.Look.P10A

open Cert NetSem2.M3 TM.Look.P10C Models.Qwen3_4B TM.Look.Data.PY

/-- the copy columns hold 0 in a MARK row after the parse: they are off the anchors, the interface and the parse's columns -/
theorem chk_copy0 : Q4.colCopy.all (fun c => decide (c ∉ Q4.anchors) && decide (c ∉ ifaceCols) && decide (c ∉ parseOnlyCols)) =
    true := by decide +kernel

/-- the thresholds of the payload columns (thrZ) and of column 17 (the joint certificate's tq) are at least 2^-25 -/
theorem chk_thr : payloadCols.all (fun c => decide ((2:ℤ) ^ 108 ≤ |iv (fld Q4.tqZ c)|)) = true ∧
    decide ((2:ℤ) ^ 108 ≤ |iv (fld Models.Qwen3_4B.tq 17)|) = true := by decide +kernel

theorem payload_lt {c : ℕ} (hc : c ∈ payloadCols) : c < 2560 := by
  have := List.all_eq_true.mp erCols_lt c (by unfold erCols; exact List.mem_append_right _ hc)
  simpa using this

theorem abs_bv_ge {b : ℕ} (h : (2:ℤ) ^ 108 ≤ |iv b|) : (2:ℝ) ^ (-25:ℤ) ≤ |(bv b).val| := by
  rw [val_iv, abs_mul, abs_of_pos (by positivity : (0:ℝ) < (2:ℝ) ^ (-133:ℤ))]
  have h1 : (2:ℝ) ^ 108 ≤ |(iv b : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast h
  have e : (2:ℝ) ^ (-25:ℤ) = (2:ℝ) ^ 108 * (2:ℝ) ^ (-133:ℤ) := by
    rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]; norm_num
  rw [e]; exact mul_le_mul_of_nonneg_right h1 (by positivity)

/-- the scale of a row of entries at most 2^20 in size -/
theorem rho_le (x : Fin 2560 → B16) (hx : ∀ c, |(x c).val| ≤ 2 ^ 20) : rho (1 / 1000000) x ≤ 2 ^ 20 + 1 := by
  unfold rho
  rw [Real.sqrt_le_left (by positivity)]
  have hs : ∑ c, (x c).val ^ 2 ≤ ∑ _c : Fin 2560, ((2:ℝ) ^ 20) ^ 2 := by
    refine Finset.sum_le_sum fun c _ => ?_
    have := hx c
    have h0 : 0 ≤ |(x c).val| := abs_nonneg _
    calc (x c).val ^ 2 = |(x c).val| ^ 2 := (sq_abs _).symm
      _ ≤ ((2:ℝ) ^ 20) ^ 2 := pow_le_pow_left₀ h0 this 2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  rw [Fintype.card_fin]
  have : (∑ c, (x c).val ^ 2) / ((2560 : ℕ) : ℝ) ≤ ((2:ℝ) ^ 20) ^ 2 := by
    rw [div_le_iff₀ (by norm_num)]; push_cast at hs ⊢; linarith
  nlinarith

/-- a normalised entry (weight 1) of a row of entries at most 2^20 in size, whose own size is at least 2^-25: at least 2^-46 -/
theorem norm_lo {K : Kernel} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ} (hK : K.Ok2 (1 / 1000000) 64 4096 Ws Ns) (hd : Sz2 Ns 2560)
    {T : ℕ} (x : Fin T → Fin 2560 → B16) (j : Fin T) (hxb : ∀ c, (x j c).fin ∧ |(x j c).val| ≤ 2 ^ 20) (c : Fin 2560)
    (hlo : (2:ℝ) ^ (-25:ℤ) ≤ |(x j c).val|) : (2:ℝ) ^ (-46:ℤ) ≤ |(K.norm TM.Look.A10.n1 x j c).val| := by
  have h := ord_norm2 hK (by norm_num) (w := TM.Look.A10.n1) (fun c => Cert.bv_one) (by norm_num) hd x j hxb c
  have hρ := rho_le (x j) (fun c => (hxb c).2)
  have hρ0 : 0 < rho (1 / 1000000) (x j) := rho_pos (by norm_num) (x j)
  set q := (x j c).val / rho (1 / 1000000) (x j) with hq
  have hqlo : (2:ℝ) ^ (-25:ℤ) / (2 ^ 20 + 1) ≤ |q| := by
    rw [hq, abs_div, abs_of_pos hρ0]
    exact div_le_div₀ (abs_nonneg _) hlo hρ0 hρ |>.trans (le_refl _) |> fun h => by
      calc (2:ℝ) ^ (-25:ℤ) / (2 ^ 20 + 1) ≤ |(x j c).val| / (2 ^ 20 + 1) := div_le_div_of_nonneg_right hlo (by positivity)
        _ ≤ |(x j c).val| / rho (1 / 1000000) (x j) := div_le_div_of_nonneg_left (abs_nonneg _) hρ0 hρ
  have h2 := h.2.2
  have h3 : |q| - |(K.norm TM.Look.A10.n1 x j c).val| ≤ |q| / 200 + (2:ℝ) ^ (-134:ℤ) := by
    have := abs_sub_abs_le_abs_sub q (K.norm TM.Look.A10.n1 x j c).val
    rw [abs_sub_comm] at h2
    linarith
  have h4 : (2:ℝ) ^ (-46:ℤ) + (2:ℝ) ^ (-134:ℤ) ≤ (199 / 200) * ((2:ℝ) ^ (-25:ℤ) / (2 ^ 20 + 1)) := by
    norm_num [zpow_neg]
  set L : ℝ := (2:ℝ) ^ (-25:ℤ) / (2 ^ 20 + 1) with hL
  have h5 : (199 / 200) * L ≤ (199 / 200) * |q| := mul_le_mul_of_nonneg_left hqlo (by norm_num)
  have h6 : (199 / 200) * |q| - (2:ℝ) ^ (-134:ℤ) ≤ |(K.norm TM.Look.A10.n1 x j c).val| := by linarith
  calc (2:ℝ) ^ (-46:ℤ) = ((2:ℝ) ^ (-46:ℤ) + (2:ℝ) ^ (-134:ℤ)) - (2:ℝ) ^ (-134:ℤ) := by ring
    _ ≤ (199 / 200) * L - (2:ℝ) ^ (-134:ℤ) := sub_le_sub_right h4 _
    _ ≤ (199 / 200) * |q| - (2:ℝ) ^ (-134:ℤ) := sub_le_sub_right h5 _
    _ ≤ |(K.norm TM.Look.A10.n1 x j c).val| := h6

/-- every normalised entry (weight 1) of a row of entries at most 2^20 in size is at most 51 in size -/
theorem norm_hi {K : Kernel} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ} (hK : K.Ok2 (1 / 1000000) 64 4096 Ws Ns) (hd : Sz2 Ns 2560)
    {T : ℕ} (x : Fin T → Fin 2560 → B16) (j : Fin T) (hxb : ∀ c, (x j c).fin ∧ |(x j c).val| ≤ 2 ^ 20) (c : Fin 2560) :
    |(K.norm TM.Look.A10.n1 x j c).val| ≤ 51 := by
  have h := ord_norm2 hK (by norm_num) (w := TM.Look.A10.n1) (fun c => Cert.bv_one) (by norm_num) hd x j hxb c
  have hq := xrho_le (eps := 1 / 1000000) (by norm_num) (x j) c
  have h2 := h.2.2
  have h3 : |(K.norm TM.Look.A10.n1 x j c).val| ≤ |(x j c).val / rho (1 / 1000000) (x j)| +
      (|(x j c).val / rho (1 / 1000000) (x j)| / 200 + (2:ℝ) ^ (-134:ℤ)) := by
    have := abs_sub_abs_le_abs_sub (K.norm TM.Look.A10.n1 x j c).val ((x j c).val / rho (1 / 1000000) (x j))
    linarith
  have h4 : (2:ℝ) ^ (-134:ℤ) ≤ 1 / 100 := by norm_num [zpow_neg]
  linarith

/-- a value the copy head may read: 0, or between 2^-46 and 51 in size -/
def GoodV (z : ℝ) : Prop := z = 0 ∨ ((2:ℝ) ^ (-46:ℤ) ≤ |z| ∧ |z| ≤ 51)

theorem goodV_ex {b : B16} (h : GoodV b.val) : b.val = 0 ∨ 8 ≤ b.ex := by
  rcases h with h0 | ⟨h1, _⟩
  · exact Or.inl h0
  · right
    have := ex_ge b 81 (by norm_num) (by rw [show ((81:ℕ):ℤ) - 127 = -46 by norm_num]; exact h1)
    omega

/-- the payload of a MARK row after the parse holds 0 or 2^-6 -/
theorem payload_mark {pl : Option (Line Nm)} {r : Fin dq → B16} (hr : ParseRow pl r) (c : Fin dq) (hc : c.val ∈ payloadCols) :
    (r c).val = 0 ∨ (r c).val = (2:ℝ) ^ (-6:ℤ) := by
  have hp := hr.payload
  have hpv : ∀ b : Bool, pv b = 0 ∨ pv b = (2:ℝ) ^ (-6:ℤ) := fun b => by unfold pv; split_ifs <;> simp
  rw [← at'_eq r c]
  unfold payloadCols at hc
  rcases pl with _ | L
  · exact hp c.val hc
  · obtain ⟨hdf, hdb, hdv⟩ := hp
    simp only [List.mem_append, List.mem_singleton] at hc
    rcases hc with (h | h) | h
    · rw [h]; have := hdf; unfold cDF at this; rw [this]; exact hpv _
    · obtain ⟨t, ht, hte⟩ := index_of_mem h
      have hlen : Q4.colDB.length = 22 := by decide
      have := hdb ⟨t, by omega⟩
      unfold cDB at this
      simp only at this
      rw [hte] at this; rw [this]; exact hpv _
    · obtain ⟨t, ht, hte⟩ := index_of_mem h
      have hlen : Q4.colDV.length = 36 := by decide
      have := hdv ⟨t / 4, by omega⟩ ⟨t % 4, by omega⟩
      unfold cDV at this
      simp only at this
      rw [show 4 * (t / 4) + t % 4 = t by omega, hte] at this; rw [this]; exact hpv _

/-- **the values the copy head reads**: at every position j, the normalised entry of each source column is `GoodV` -/
theorem src_good (host : Net Vq dq Hq Gq mq Fq) (rowE : Fin Vq → Fin dq → B16) (hH : HostFacts host rowE)
    (hY : YesRows rowE) (K : Kernel) (hK : KernelRules K 1000000 host) (parse : List (Fin Vq) → Option (Line Nm)) {T : ℕ}
    (ts : Fin T → Fin Vq) (x : Fin T → Fin dq → B16) (hx : ParseOK host parse rowE ts x) (j : Fin T)
    (c : Fin dq) (hc : c.val ∈ srcL) : GoodV (K.norm TM.Look.A10.n1 x j c).val := by
  have hK3 : K.Ok3 (1 / 1000000) 1000000 64 4096 4096 (shapes Vq dq Hq Gq mq Fq) (normLens dq mq) := hK.1
  have hd : Sz2 (normLens dq mq) 2560 := by unfold Sz2 normLens; decide
  have hxb : ∀ j c, (x j c).fin ∧ |(x j c).val| ≤ 2 ^ 20 := fun j c => parseOK_small hH hx j c
  have hlo := fun c h => norm_lo hK3.toOk2 hd x j (hxb j) c h
  have hhi := norm_hi hK3.toOk2 hd x j (hxb j) c
  obtain ⟨hthrP, hthr17⟩ := chk_thr
  by_cases hjm : ts j = q4.MARK
  · have hr := hx.marks j hjm
    obtain ⟨hanc, hzero, h4⟩ := norm_mark hK3 hd x j hr
    unfold srcL at hc
    rcases List.mem_cons.mp hc with h17 | hpay
    · right
      have : c = 17 := Fin.ext h17
      rw [this, hanc 17 (by decide)]; norm_num [zpow_neg]
    · rcases payload_mark hr c hpay with h0 | h6
      · left; exact hzero c h0
      · right; rw [h4 c h6]; norm_num [zpow_neg]
  · have hxj := hx.others j hjm
    have hp := hH.plain (ts j) hjm
    rw [← hxj] at hp
    unfold srcL at hc
    rcases List.mem_cons.mp hc with h17 | hpay
    · have hc17 : c = 17 := Fin.ext h17
      subst hc17
      by_cases hjy : ts j = q4.YES ∨ ts j = q4.GIVEN
      · left
        apply norm_zero_entry hK3.toOk2 (by norm_num) hd x j (hxb j) 17
        have hnm : ts j ≠ q4.MARK := hjm
        rw [hxj]
        unfold inRow
        obtain ⟨-, -, h17b, -, -, -⟩ := TM.Look.P10Y.pyes_hat_chk
        have hrow : rowE (ts j) = Cert.rowE TM.Parse.PYES 2560 := by
          rcases hjy with h | h
          · rw [h]; exact hY.1
          · rw [h]; exact hY.2
        have hnew : q4.isNew (ts j) := by rcases hjy with h | h <;> rw [h] <;> decide
        rw [if_pos hnew, hrow, TM.Look.P10Y.pyes_row]
        show (bv (pyesBits.getD 17 0)).val = 0
        rw [h17b, bv_zero, NetSem2.val_zero16]
      · push_neg at hjy
        right
        refine ⟨hlo 17 ?_, hhi⟩
        have h1 := hH.thrOrd (ts j) hjm hjy.1 hjy.2 17
        rw [← hxj] at h1
        exact (abs_bv_ge (of_decide_eq_true hthr17)).trans h1
    · right
      refine ⟨hlo c ?_, hhi⟩
      have h1 := hp.thr c
      have h2 : (2:ℝ) ^ (-25:ℤ) ≤ |(thrZ c).val| := by
        have := List.all_eq_true.mp hthrP c.val hpay
        simp only [decide_eq_true_eq] at this
        exact abs_bv_ge this
      exact h2.trans h1

end TM.Look.P10A
