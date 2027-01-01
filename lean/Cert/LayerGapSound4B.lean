/-
Cert.LayerGapSound4B (true-marks): the gap check `CertL4B.pG4` is sound.  If every row of the stored head passes `pG4`, the
final norm weight passes and Q holds that weight and the mark vector u, then the stored head and fnorm meet the range conditions
`NetSem2.HeadOK2`, and every row t other than the verdict's row R0 satisfies, as real numbers,
  C0 2^-266 <= 5000 (L_R0 - L_t) - 100 (D_R0 + D_t) - (n1 / 2^40) (W_R0 + W_t)
with L_t = sum_c head_t[c] fnorm_c u_c, D_t = sum_c |head_t[c] fnorm_c u_c|, W_t = sum_c |head_t[c] fnorm_c| (`gap_sound4`).
The same proof as the joint paper's `head_sound4` for `pH4`; only the verdict of a row differs.
-/
import Cert.LayerHeadSound4B
import Cert.LayerGap4B
import TM.VerdictGap

open scoped BigOperators
open B16 NetSem NetSem2

namespace CertL4B

open Cert CertL

theorem pG4_spec {R0 Pv Nv Wv Wm C0 n1 Q b P : Nat} (h : pG4 R0 Pv Nv Wv Wm C0 n1 Q b P = true) :
    (∀ c < 2560, CertL.ex (fw 16 P c) ≤ 140) ∧
    (∑ c ∈ Finset.range 2560, magOf (fw 16 P c)) ≤ 2 ^ 153 ∧
    (∑ c ∈ Finset.range 2560, magOf (fw 16 P c) * magOf (fw 32 Q c % 65536)) ≤ Wm ∧
    (b = R0 → (∑ c ∈ Finset.range 2560, hPos (fw 16 P c) (fw 32 Q c % 65536) (fw 32 Q c / 65536 % 65536)) = Pv ∧
      (∑ c ∈ Finset.range 2560, hNeg (fw 16 P c) (fw 32 Q c % 65536) (fw 32 Q c / 65536 % 65536)) = Nv ∧
      (∑ c ∈ Finset.range 2560, magOf (fw 16 P c) * magOf (fw 32 Q c % 65536)) = Wv) ∧
    (b ≠ R0 → 2 ^ 40 * C0 + n1 * (Wv + (∑ c ∈ Finset.range 2560, magOf (fw 16 P c) * magOf (fw 32 Q c % 65536))) +
        2 ^ 40 * (5000 * (Nv + (∑ c ∈ Finset.range 2560, hPos (fw 16 P c) (fw 32 Q c % 65536) (fw 32 Q c / 65536 % 65536))) +
          100 * (Pv + Nv + (∑ c ∈ Finset.range 2560, hPos (fw 16 P c) (fw 32 Q c % 65536) (fw 32 Q c / 65536 % 65536)) +
            (∑ c ∈ Finset.range 2560, hNeg (fw 16 P c) (fw 32 Q c % 65536) (fw 32 Q c / 65536 % 65536)))) ≤
      2 ^ 40 * (5000 * (Pv + (∑ c ∈ Finset.range 2560, hNeg (fw 16 P c) (fw 32 Q c % 65536) (fw 32 Q c / 65536 % 65536))))) := by
  unfold pG4 verG at h
  rw [cs_eq, show 256 * 10 = 2560 from rfl] at h
  have hsplit : ∑ c ∈ Finset.range 2560, lH (fw 16 P c) (fw 32 Q c) =
      (∑ c ∈ Finset.range 2560, (if CertL.ex (fw 16 P c) ≤ 140 then 0 else 1)) + 2 ^ 512 *
        ((∑ c ∈ Finset.range 2560, magOf (fw 16 P c)) + 2 ^ 512 *
          ((∑ c ∈ Finset.range 2560, magOf (fw 16 P c) * magOf (fw 32 Q c % 65536)) + 2 ^ 512 *
            ((∑ c ∈ Finset.range 2560, hPos (fw 16 P c) (fw 32 Q c % 65536) (fw 32 Q c / 65536 % 65536)) + 2 ^ 512 *
              (∑ c ∈ Finset.range 2560, hNeg (fw 16 P c) (fw 32 Q c % 65536) (fw 32 Q c / 65536 % 65536))))) := by
    unfold lH
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsplit] at h
  generalize hBs : ∑ c ∈ Finset.range 2560, (if CertL.ex (fw 16 P c) ≤ 140 then 0 else 1) = Bs at h
  generalize hAs : ∑ c ∈ Finset.range 2560, magOf (fw 16 P c) = As at h ⊢
  generalize hWs : ∑ c ∈ Finset.range 2560, magOf (fw 16 P c) * magOf (fw 32 Q c % 65536) = Ws at h ⊢
  generalize hPs : ∑ c ∈ Finset.range 2560, hPos (fw 16 P c) (fw 32 Q c % 65536) (fw 32 Q c / 65536 % 65536) = Ps at h ⊢
  generalize hNs : ∑ c ∈ Finset.range 2560, hNeg (fw 16 P c) (fw 32 Q c % 65536) (fw 32 Q c / 65536 % 65536) = Ns at h ⊢
  have hB1 : Bs < 2 ^ 512 := by
    rw [← hBs]; refine lt_of_le_of_lt sum_ite_le ?_
    calc (2560:ℕ) < 2 ^ 12 := by norm_num
      _ < 2 ^ 512 := Nat.pow_lt_pow_right (by norm_num) (by norm_num)
  have p1 : (Bs + 2 ^ 512 * (As + 2 ^ 512 * (Ws + 2 ^ 512 * (Ps + 2 ^ 512 * Ns)))) % 2 ^ 512 = Bs := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hB1]
  rw [p1] at h
  have h0 : Bs = 0 := by
    have h' := h
    unfold verG2 at h'
    simp only [Bool.and_eq_true, Nat.beq_eq] at h'
    exact h'.1.1.1
  have hsmall : ∀ c < 2560, CertL.ex (fw 16 P c) ≤ 140 := by
    intro c hc
    rw [h0] at hBs
    exact ite_zero (Finset.sum_eq_zero_iff.mp hBs c (Finset.mem_range.mpr hc))
  have hm : ∀ c ∈ Finset.range 2560, magOf (fw 16 P c) ≤ 2 ^ 147 := fun c hc =>
    (lt_of_lt_of_le (magOf_lt_ex _) (Nat.pow_le_pow_right (by norm_num) (by have := hsmall c (Finset.mem_range.mp hc); omega))).le
  have e12 : (2560:ℕ) ≤ 2 ^ 12 := by norm_num
  have hA1 : As < 2 ^ 512 := by
    rw [← hAs]; refine sum_lt_of_le hm ?_
    calc 2560 * 2 ^ 147 ≤ 2 ^ 12 * 2 ^ 147 := Nat.mul_le_mul_right _ e12
      _ = 2 ^ 159 := by rw [← pow_add]
      _ < 2 ^ 512 := Nat.pow_lt_pow_right (by norm_num) (by norm_num)
  have hW1 : Ws < 2 ^ 512 := by
    rw [← hWs]
    refine sum_lt_of_le (B := 2 ^ 147 * 2 ^ 262) (fun c hc => Nat.mul_le_mul (hm c hc) (magOf_lt _).le) ?_
    calc 2560 * (2 ^ 147 * 2 ^ 262) ≤ 2 ^ 12 * (2 ^ 147 * 2 ^ 262) := Nat.mul_le_mul_right _ e12
      _ = 2 ^ 421 := by rw [← pow_add, ← pow_add]
      _ < 2 ^ 512 := Nat.pow_lt_pow_right (by norm_num) (by norm_num)
  have hP1 : Ps < 2 ^ 512 := by
    rw [← hPs]
    refine sum_lt_of_le (B := 2 ^ 147 * 2 ^ 262 * 2 ^ 15) (fun c hc => ?_) ?_
    · unfold hPos; split_ifs
      · refine Nat.mul_le_mul (Nat.mul_le_mul (hm c hc) (magOf_lt _).le) ?_
        have := Nat.mod_lt (fw 32 Q c / 65536 % 65536) (show 32768 > 0 by norm_num)
        exact this.le.trans (by norm_num)
      · exact Nat.zero_le _
    · calc 2560 * (2 ^ 147 * 2 ^ 262 * 2 ^ 15) ≤ 2 ^ 12 * (2 ^ 147 * 2 ^ 262 * 2 ^ 15) := Nat.mul_le_mul_right _ e12
        _ = 2 ^ 436 := by rw [← pow_add, ← pow_add, ← pow_add]
        _ < 2 ^ 512 := Nat.pow_lt_pow_right (by norm_num) (by norm_num)
  have q1 : ∀ Y Z : Nat, Y < 2 ^ 512 → (Y + 2 ^ 512 * Z) / 2 ^ 512 = Z := fun Y Z hY => by
    rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hY, zero_add]
  have q2 : ∀ Y Z : Nat, Y < 2 ^ 512 → (Y + 2 ^ 512 * Z) % 2 ^ 512 = Y := fun Y Z hY => by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hY]
  have e1024 : (2:ℕ) ^ 1024 = 2 ^ 512 * 2 ^ 512 := by rw [← pow_add]
  have e1536 : (2:ℕ) ^ 1536 = 2 ^ 512 * 2 ^ 512 * 2 ^ 512 := by rw [← pow_add, ← pow_add]
  have e2048 : (2:ℕ) ^ 2048 = 2 ^ 512 * 2 ^ 512 * 2 ^ 512 * 2 ^ 512 := by rw [← pow_add, ← pow_add, ← pow_add]
  have hB0 : Bs < 2 ^ 512 := hB1
  have r1 : (Bs + 2 ^ 512 * (As + 2 ^ 512 * (Ws + 2 ^ 512 * (Ps + 2 ^ 512 * Ns)))) / 2 ^ 512 % 2 ^ 512 = As := by
    rw [q1 _ _ hB0, q2 _ _ hA1]
  have r2 : (Bs + 2 ^ 512 * (As + 2 ^ 512 * (Ws + 2 ^ 512 * (Ps + 2 ^ 512 * Ns)))) / 2 ^ 1024 % 2 ^ 512 = Ws := by
    rw [e1024, ← Nat.div_div_eq_div_mul, q1 _ _ hB0, q1 _ _ hA1, q2 _ _ hW1]
  have r3 : (Bs + 2 ^ 512 * (As + 2 ^ 512 * (Ws + 2 ^ 512 * (Ps + 2 ^ 512 * Ns)))) / 2 ^ 1536 % 2 ^ 512 = Ps := by
    rw [e1536, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, q1 _ _ hB0, q1 _ _ hA1, q1 _ _ hW1, q2 _ _ hP1]
  have r4 : (Bs + 2 ^ 512 * (As + 2 ^ 512 * (Ws + 2 ^ 512 * (Ps + 2 ^ 512 * Ns)))) / 2 ^ 2048 = Ns := by
    rw [e2048, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, q1 _ _ hB0, q1 _ _ hA1,
      q1 _ _ hW1, q1 _ _ hP1]
  rw [r1, r2, r3, r4] at h
  unfold verG2 at h
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨-, hA⟩, hW⟩, hlast⟩ := h
  refine ⟨hsmall, hA, hW, fun hb => ?_, fun hb => ?_⟩
  · rw [if_pos hb] at hlast; simpa only [Bool.and_eq_true, Nat.beq_eq, and_assoc] using hlast
  · rw [if_neg hb] at hlast; simpa only [Nat.ble_eq] using hlast

/-- **The gap check is sound.** -/
theorem gap_sound4 {R0 Pv Nv Wv Wm C0 n1 FN Q : Nat} {HC : List (List Nat)} (hV : 151936 ≤ 128 * HC.length)
    (hH : AllIdx (fun k L => allIx (pG4 R0 Pv Nv Wv Wm C0 n1 Q) (128 * k) L = true ∧ min 128 (151936 - 128 * k) ≤ L.length) 0 HC)
    (hF : vecOkC 136 10 FN = true) (hQ : qOk FN Q 2560 = true) (hR : R0 < 151936) :
    HeadOK2 (headOf4 HC) (fnOf4 FN) ∧
    (∀ t : Fin 151936, ∑ c, |(headOf4 HC t c).val * (fnOf4 FN c).val| ≤ (Wm : ℝ) * (2:ℝ) ^ (-266:ℤ)) ∧
    ∀ t : Fin 151936, t ≠ ⟨R0, hR⟩ →
      (C0 : ℝ) * (2:ℝ) ^ (-266:ℤ) ≤
        5000 * ((∑ c, (headOf4 HC ⟨R0, hR⟩ c).val * (fnOf4 FN c).val * (uOf4 Q c : ℝ)) -
          (∑ c, (headOf4 HC t c).val * (fnOf4 FN c).val * (uOf4 Q c : ℝ))) -
        100 * ((∑ c, |(headOf4 HC ⟨R0, hR⟩ c).val * (fnOf4 FN c).val * (uOf4 Q c : ℝ)|) +
          (∑ c, |(headOf4 HC t c).val * (fnOf4 FN c).val * (uOf4 Q c : ℝ)|)) -
        (n1 : ℝ) / 2 ^ 40 * ((∑ c, |(headOf4 HC ⟨R0, hR⟩ c).val * (fnOf4 FN c).val|) +
          (∑ c, |(headOf4 HC t c).val * (fnOf4 FN c).val|)) := by
  have rH := fun t (ht : t < 151936) => pG4_spec (tblIx_ok (p := pG4 R0 Pv Nv Wv Wm C0 n1 Q) (by norm_num) hV hH t ht)
  have hq := fun c (hc : c < 2560) => (qOk_spec 2560 hQ c hc).1
  have eF := vecOkC_spec hF
  refine ⟨⟨fun t c => ?_, fun t => ?_, fun c => ?_⟩, fun t => ?_, fun t ht => ?_⟩
  · exact fin_of_ex ((rH t.val t.isLt).1 c.val c.isLt) (by norm_num)
  · show ∑ c : Fin 2560, |(ent (tblRow HC 128 t.val) c.val).val| ≤ 2 ^ 20
    rw [(row_sums4 (tblRow HC 128 t.val) FN Q hq).1]
    have h1 : ((∑ c ∈ Finset.range 2560, magOf (fw 16 (tblRow HC 128 t.val) c) : ℕ) : ℝ) ≤ 2 ^ 153 := by
      exact_mod_cast (rH t.val t.isLt).2.1
    have e2 : (2:ℝ) ^ 153 * (2:ℝ) ^ (-133:ℤ) = 2 ^ 20 := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]; norm_num
    rw [← e2]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
  · have := eF c.val (by have := c.isLt; omega)
    exact ⟨fin_of_ex this (by norm_num), abs_ent_le this (by norm_num)⟩
  · show ∑ c : Fin 2560, |(ent (tblRow HC 128 t.val) c.val).val * (ent FN c.val).val| ≤ (Wm : ℝ) * (2:ℝ) ^ (-266:ℤ)
    rw [(row_sums4 (tblRow HC 128 t.val) FN Q hq).2.1]
    have h1 : ((∑ c ∈ Finset.range 2560, magOf (fw 16 (tblRow HC 128 t.val) c) * magOf (fw 32 Q c % 65536) : ℕ) : ℝ) ≤ Wm := by
      exact_mod_cast (rH t.val t.isLt).2.2.1
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  · have htR : t.val ≠ R0 := fun h => ht (Fin.ext h)
    obtain ⟨hPv, hNv, hWv⟩ := (rH R0 hR).2.2.2.1 rfl
    have hwin := (rH t.val t.isLt).2.2.2.2 htR
    show (C0 : ℝ) * (2:ℝ) ^ (-266:ℤ) ≤
        5000 * ((∑ c : Fin 2560, (ent (tblRow HC 128 R0) c.val).val * (ent FN c.val).val * (uOf4 Q c : ℝ)) -
          (∑ c : Fin 2560, (ent (tblRow HC 128 t.val) c.val).val * (ent FN c.val).val * (uOf4 Q c : ℝ))) -
        100 * ((∑ c : Fin 2560, |(ent (tblRow HC 128 R0) c.val).val * (ent FN c.val).val * (uOf4 Q c : ℝ)|) +
          (∑ c : Fin 2560, |(ent (tblRow HC 128 t.val) c.val).val * (ent FN c.val).val * (uOf4 Q c : ℝ)|)) -
        (n1 : ℝ) / 2 ^ 40 * ((∑ c : Fin 2560, |(ent (tblRow HC 128 R0) c.val).val * (ent FN c.val).val|) +
          (∑ c : Fin 2560, |(ent (tblRow HC 128 t.val) c.val).val * (ent FN c.val).val|))
    obtain ⟨-, sr2, sr3, sr4⟩ := row_sums4 (tblRow HC 128 R0) FN Q hq
    obtain ⟨-, st2, st3, st4⟩ := row_sums4 (tblRow HC 128 t.val) FN Q hq
    rw [sr2, sr3, sr4, st2, st3, st4, hPv, hNv, hWv]
    generalize (∑ c ∈ Finset.range 2560, hPos (fw 16 (tblRow HC 128 t.val) c) (fw 32 Q c % 65536) (fw 32 Q c / 65536 % 65536)) = Pt at hwin ⊢
    generalize (∑ c ∈ Finset.range 2560, hNeg (fw 16 (tblRow HC 128 t.val) c) (fw 32 Q c % 65536) (fw 32 Q c / 65536 % 65536)) = Nt at hwin ⊢
    generalize (∑ c ∈ Finset.range 2560, magOf (fw 16 (tblRow HC 128 t.val) c) * magOf (fw 32 Q c % 65536)) = Wt at hwin ⊢
    have h1 : ((2 ^ 40 * C0 + n1 * (Wv + Wt) + 2 ^ 40 * (5000 * (Nv + Pt) + 100 * (Pv + Nv + Pt + Nt)) : ℕ) : ℝ) ≤
        ((2 ^ 40 * (5000 * (Pv + Nt)) : ℕ) : ℝ) := by exact_mod_cast hwin
    push_cast at h1
    have hu : (2:ℝ) ^ (-266:ℤ) = ((2:ℝ) ^ 266)⁻¹ := by
      rw [show (-266:ℤ) = -((266:ℕ):ℤ) by norm_num, zpow_neg, zpow_natCast]
    rw [hu]
    have hw : (0:ℝ) < (2:ℝ) ^ 266 := by positivity
    have h40 : (0:ℝ) < (2:ℝ) ^ 40 := by positivity
    rw [← sub_nonneg]
    have e : 5000 * (((Pv : ℝ) - Nv) * ((2:ℝ) ^ 266)⁻¹ - ((Pt : ℝ) - Nt) * ((2:ℝ) ^ 266)⁻¹) -
        100 * (((Pv : ℝ) + Nv) * ((2:ℝ) ^ 266)⁻¹ + ((Pt : ℝ) + Nt) * ((2:ℝ) ^ 266)⁻¹) -
        (n1 : ℝ) / 2 ^ 40 * ((Wv : ℝ) * ((2:ℝ) ^ 266)⁻¹ + (Wt : ℝ) * ((2:ℝ) ^ 266)⁻¹) - (C0 : ℝ) * ((2:ℝ) ^ 266)⁻¹ =
        (2 ^ 40 * (5000 * ((Pv : ℝ) + Nt)) -
          (2 ^ 40 * (C0 : ℝ) + n1 * ((Wv : ℝ) + Wt) + 2 ^ 40 * (5000 * ((Nv : ℝ) + Pt) + 100 * ((Pv : ℝ) + Nv + Pt + Nt)))) /
          (2 ^ 40 * 2 ^ 266) := by
      field_simp; ring
    rw [e]
    exact div_nonneg (by linarith) (by positivity)

end CertL4B
