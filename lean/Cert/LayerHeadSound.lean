/-
Cert.LayerHeadSound: what the kernel check of `Cert.LayerHead` means.  If every head row passes, the final norm weight passes and Q
holds that weight and an answer vector with |u_c| <= 256, then the stored head (151936 x 1024; Qwen3-0.6B ties it to the embedding),
the stored final norm weight and u meet `NetSem2.AnsSpec2` for the target r, the margin mn 2^-ms and every noise kappa with
kappa * Wm 2^-266 <= mu / 8 (`head_sound`).
-/
import Cert.LayerSound
import Cert.LayerHead
import NetSem2.Answer2

open scoped BigOperators
open B16 NetSem NetSem2

namespace CertL

open Cert

/-- the stored head -/
def headOf (HC : List (List Nat)) : Fin 151936 → Fin 1024 → B16 := fun t c => ent (tblRow HC 128 t.val) c.val
/-- the stored final norm weight -/
def fnOf (FN : Nat) : Fin 1024 → B16 := fun c => ent FN c.val
/-- an entry of u from its field: |u_c| + 32768 * (1 if u_c < 0) -/
def udec (uf : Nat) : ℤ := if sg uf = 0 then ((uf % 32768 : ℕ) : ℤ) else -((uf % 32768 : ℕ) : ℤ)
/-- the answer vector stored in the high halves of the fields of Q -/
def uOf (Q : Nat) : Fin 1024 → ℤ := fun c => udec (fw 32 Q c.val / 65536 % 65536)

theorem sg_lt (b : Nat) : sg b < 2 := Nat.mod_lt _ (by norm_num)

theorem val_ent (P i : Nat) : (ent P i).val =
    (if sg (fw 16 P i) = 0 then (magOf (fw 16 P i) : ℝ) else -(magOf (fw 16 P i) : ℝ)) * (2:ℝ) ^ (-133:ℤ) := by
  unfold B16.val B16.ival
  rw [mag_ent]
  have hb : fw 16 P i < 65536 := by have := fw_lt 16 P i; norm_num at this; exact this
  have hneg : (ent P i).neg = decide (32768 ≤ fw 16 P i) := by unfold B16.neg; rw [toNat_ent]
  rw [hneg]
  unfold sg
  by_cases h : 32768 ≤ fw 16 P i
  · have h1 : fw 16 P i / 32768 % 2 = 1 := by omega
    simp [h, h1]
  · have h1 : fw 16 P i / 32768 % 2 = 0 := by omega
    simp [h, h1]

/-- one product head * fnorm * u, from the leaf's parts -/
theorem entry3 (P FN i uf : Nat) :
    (ent P i).val * (ent FN i).val * (udec uf : ℝ) =
      ((hPos (fw 16 P i) (fw 16 FN i) uf : ℝ) - (hNeg (fw 16 P i) (fw 16 FN i) uf : ℝ)) * (2:ℝ) ^ (-266:ℤ) ∧
    |(ent P i).val * (ent FN i).val * (udec uf : ℝ)| =
      ((hPos (fw 16 P i) (fw 16 FN i) uf : ℝ) + (hNeg (fw 16 P i) (fw 16 FN i) uf : ℝ)) * (2:ℝ) ^ (-266:ℤ) := by
  rw [val_ent, val_ent]
  have e : (2:ℝ) ^ (-266:ℤ) = (2:ℝ) ^ (-133:ℤ) * (2:ℝ) ^ (-133:ℤ) := by
    rw [← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]; norm_num
  rw [e]
  unfold hPos hNeg udec
  have hu : (0:ℝ) < (2:ℝ) ^ (-133:ℤ) := by positivity
  generalize (2:ℝ) ^ (-133:ℤ) = q at hu ⊢
  have h1 := sg_lt (fw 16 P i); have h2 := sg_lt (fw 16 FN i); have h3 := sg_lt uf
  generalize uf % 32768 = au
  generalize magOf (fw 16 P i) = m1
  generalize magOf (fw 16 FN i) = m2
  rcases (by omega : sg (fw 16 P i) = 0 ∨ sg (fw 16 P i) = 1) with s1 | s1 <;>
  rcases (by omega : sg (fw 16 FN i) = 0 ∨ sg (fw 16 FN i) = 1) with s2 | s2 <;>
  rcases (by omega : sg uf = 0 ∨ sg uf = 1) with s3 | s3 <;>
  simp [s1, s2, s3, abs_mul, abs_of_pos hu] <;> ring

/-! ### one head row -/

theorem sum_lt_of_le {n B : Nat} {f : Nat → Nat} (h : ∀ c ∈ Finset.range n, f c ≤ B) (hn : n * B < 2 ^ 512) :
    ∑ c ∈ Finset.range n, f c < 2 ^ 512 := by
  calc ∑ c ∈ Finset.range n, f c ≤ ∑ _c ∈ Finset.range n, B := Finset.sum_le_sum h
    _ = n * B := by simp
    _ < 2 ^ 512 := hn

theorem pH_spec {R0 Pr Nr Wm mn ms Q b P : Nat} (h : pH R0 Pr Nr Wm mn ms Q b P = true) :
    (∀ c < 1024, ex (fw 16 P c) ≤ 140) ∧
    (∑ c ∈ Finset.range 1024, magOf (fw 16 P c)) ≤ 2 ^ 153 ∧
    (∑ c ∈ Finset.range 1024, magOf (fw 16 P c) * magOf (fw 32 Q c % 65536)) ≤ Wm ∧
    (b = R0 → (∑ c ∈ Finset.range 1024, hPos (fw 16 P c) (fw 32 Q c % 65536) (fw 32 Q c / 65536 % 65536)) = Pr ∧
      (∑ c ∈ Finset.range 1024, hNeg (fw 16 P c) (fw 32 Q c % 65536) (fw 32 Q c / 65536 % 65536)) = Nr) ∧
    (b ≠ R0 → (Pr + Nr + (∑ c ∈ Finset.range 1024, hPos (fw 16 P c) (fw 32 Q c % 65536) (fw 32 Q c / 65536 % 65536)) +
        (∑ c ∈ Finset.range 1024, hNeg (fw 16 P c) (fw 32 Q c % 65536) (fw 32 Q c / 65536 % 65536))) * 2 ^ ms +
        32 * mn * 2 ^ 266 + 32 * 2 ^ ms * (Nr + (∑ c ∈ Finset.range 1024, hPos (fw 16 P c) (fw 32 Q c % 65536) (fw 32 Q c / 65536 % 65536))) ≤
      32 * 2 ^ ms * (Pr + (∑ c ∈ Finset.range 1024, hNeg (fw 16 P c) (fw 32 Q c % 65536) (fw 32 Q c / 65536 % 65536)))) := by
  unfold pH verH at h
  rw [cs_eq, show 256 * 4 = 1024 from rfl] at h
  have hsplit : ∑ c ∈ Finset.range 1024, lH (fw 16 P c) (fw 32 Q c) =
      (∑ c ∈ Finset.range 1024, (if ex (fw 16 P c) ≤ 140 then 0 else 1)) + 2 ^ 512 *
        ((∑ c ∈ Finset.range 1024, magOf (fw 16 P c)) + 2 ^ 512 *
          ((∑ c ∈ Finset.range 1024, magOf (fw 16 P c) * magOf (fw 32 Q c % 65536)) + 2 ^ 512 *
            ((∑ c ∈ Finset.range 1024, hPos (fw 16 P c) (fw 32 Q c % 65536) (fw 32 Q c / 65536 % 65536)) + 2 ^ 512 *
              (∑ c ∈ Finset.range 1024, hNeg (fw 16 P c) (fw 32 Q c % 65536) (fw 32 Q c / 65536 % 65536))))) := by
    unfold lH
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsplit] at h
  generalize hBs : ∑ c ∈ Finset.range 1024, (if ex (fw 16 P c) ≤ 140 then 0 else 1) = Bs at h
  generalize hAs : ∑ c ∈ Finset.range 1024, magOf (fw 16 P c) = As at h ⊢
  generalize hWs : ∑ c ∈ Finset.range 1024, magOf (fw 16 P c) * magOf (fw 32 Q c % 65536) = Ws at h ⊢
  generalize hPs : ∑ c ∈ Finset.range 1024, hPos (fw 16 P c) (fw 32 Q c % 65536) (fw 32 Q c / 65536 % 65536) = Ps at h ⊢
  generalize hNs : ∑ c ∈ Finset.range 1024, hNeg (fw 16 P c) (fw 32 Q c % 65536) (fw 32 Q c / 65536 % 65536) = Ns at h ⊢
  have hB1 : Bs < 2 ^ 512 := by
    rw [← hBs]; refine lt_of_le_of_lt sum_ite_le ?_
    calc (1024:ℕ) = 2 ^ 10 := by norm_num
      _ < 2 ^ 512 := Nat.pow_lt_pow_right (by norm_num) (by norm_num)
  have p1 : (Bs + 2 ^ 512 * (As + 2 ^ 512 * (Ws + 2 ^ 512 * (Ps + 2 ^ 512 * Ns)))) % 2 ^ 512 = Bs := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hB1]
  rw [p1] at h
  have h0 : Bs = 0 := by
    have h' := h
    unfold verH2 at h'
    simp only [Bool.and_eq_true, Nat.beq_eq] at h'
    exact h'.1.1.1
  -- every entry is below 2^14
  have hsmall : ∀ c < 1024, ex (fw 16 P c) ≤ 140 := by
    intro c hc
    rw [h0] at hBs
    exact ite_zero (Finset.sum_eq_zero_iff.mp hBs c (Finset.mem_range.mpr hc))
  have hm : ∀ c ∈ Finset.range 1024, magOf (fw 16 P c) ≤ 2 ^ 147 := fun c hc =>
    (lt_of_lt_of_le (magOf_lt_ex _) (Nat.pow_le_pow_right (by norm_num) (by have := hsmall c (Finset.mem_range.mp hc); omega))).le
  have hA1 : As < 2 ^ 512 := by
    rw [← hAs]; refine sum_lt_of_le hm ?_
    calc 1024 * 2 ^ 147 = 2 ^ 157 := by norm_num
      _ < 2 ^ 512 := Nat.pow_lt_pow_right (by norm_num) (by norm_num)
  have hW1 : Ws < 2 ^ 512 := by
    rw [← hWs]
    refine sum_lt_of_le (B := 2 ^ 147 * 2 ^ 262) (fun c hc => Nat.mul_le_mul (hm c hc) (magOf_lt _).le) ?_
    calc 1024 * (2 ^ 147 * 2 ^ 262) = 2 ^ 419 := by rw [show (1024:ℕ) = 2 ^ 10 by norm_num, ← pow_add, ← pow_add]
      _ < 2 ^ 512 := Nat.pow_lt_pow_right (by norm_num) (by norm_num)
  have hP1 : Ps < 2 ^ 512 := by
    rw [← hPs]
    refine sum_lt_of_le (B := 2 ^ 147 * 2 ^ 262 * 2 ^ 15) (fun c hc => ?_) ?_
    · unfold hPos; split_ifs
      · refine Nat.mul_le_mul (Nat.mul_le_mul (hm c hc) (magOf_lt _).le) ?_
        have := Nat.mod_lt (fw 32 Q c / 65536 % 65536) (show 32768 > 0 by norm_num)
        exact this.le.trans (by norm_num)
      · exact Nat.zero_le _
    · calc 1024 * (2 ^ 147 * 2 ^ 262 * 2 ^ 15) = 2 ^ 434 := by
            rw [show (1024:ℕ) = 2 ^ 10 by norm_num, ← pow_add, ← pow_add, ← pow_add]
        _ < 2 ^ 512 := Nat.pow_lt_pow_right (by norm_num) (by norm_num)
  -- the other parts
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
  unfold verH2 at h
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨-, hA⟩, hW⟩, hlast⟩ := h
  refine ⟨hsmall, hA, hW, fun hb => ?_, fun hb => ?_⟩
  · rw [if_pos hb] at hlast; simpa only [Bool.and_eq_true, Nat.beq_eq] using hlast
  · rw [if_neg hb] at hlast; simpa only [Nat.ble_eq] using hlast

theorem qOk_spec {FN Q : Nat} : ∀ n, qOk FN Q n = true → ∀ c < n,
    fw 32 Q c % 65536 = fw 16 FN c ∧ fw 32 Q c / 65536 % 32768 ≤ 256
  | 0, _, c, hc => absurd hc (by omega)
  | n + 1, h, c, hc => by
    simp only [qOk, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hc | hc
    · exact qOk_spec n h3 c hc
    · rw [hc]; exact ⟨h1, h2⟩

/-- the answer vector has entries of size at most 256 -/
theorem u_bound {FN Q : Nat} (hQ : qOk FN Q 1024 = true) : ∀ c, |uOf Q c| ≤ 256 := by
  intro c
  have h := (qOk_spec 1024 hQ c.val c.isLt).2
  have e : fw 32 Q c.val / 65536 % 65536 % 32768 = fw 32 Q c.val / 65536 % 32768 := Nat.mod_mod_of_dvd _ (by norm_num)
  have h' : ((fw 32 Q c.val / 65536 % 65536 % 32768 : ℕ) : ℤ) ≤ 256 := by rw [e]; exact_mod_cast h
  unfold uOf udec
  split_ifs
  · rw [abs_of_nonneg (by positivity)]; exact h'
  · rw [abs_neg, abs_of_nonneg (by positivity)]; exact h'

/-- the four sums of one head row, as real numbers -/
theorem row_sums (P FN Q : Nat) (hq : ∀ c < 1024, fw 32 Q c % 65536 = fw 16 FN c) :
    ∑ c : Fin 1024, |(ent P c.val).val| = ((∑ c ∈ Finset.range 1024, magOf (fw 16 P c) : ℕ) : ℝ) * (2:ℝ) ^ (-133:ℤ) ∧
    ∑ c : Fin 1024, |(ent P c.val).val * (ent FN c.val).val| =
      ((∑ c ∈ Finset.range 1024, magOf (fw 16 P c) * magOf (fw 32 Q c % 65536) : ℕ) : ℝ) * (2:ℝ) ^ (-266:ℤ) ∧
    ∑ c : Fin 1024, (ent P c.val).val * (ent FN c.val).val * (uOf Q c : ℝ) =
      (((∑ c ∈ Finset.range 1024, hPos (fw 16 P c) (fw 32 Q c % 65536) (fw 32 Q c / 65536 % 65536) : ℕ) : ℝ) -
        ((∑ c ∈ Finset.range 1024, hNeg (fw 16 P c) (fw 32 Q c % 65536) (fw 32 Q c / 65536 % 65536) : ℕ) : ℝ)) *
        (2:ℝ) ^ (-266:ℤ) ∧
    ∑ c : Fin 1024, |(ent P c.val).val * (ent FN c.val).val * (uOf Q c : ℝ)| =
      (((∑ c ∈ Finset.range 1024, hPos (fw 16 P c) (fw 32 Q c % 65536) (fw 32 Q c / 65536 % 65536) : ℕ) : ℝ) +
        ((∑ c ∈ Finset.range 1024, hNeg (fw 16 P c) (fw 32 Q c % 65536) (fw 32 Q c / 65536 % 65536) : ℕ) : ℝ)) *
        (2:ℝ) ^ (-266:ℤ) := by
  have e266 : (2:ℝ) ^ (-266:ℤ) = (2:ℝ) ^ (-133:ℤ) * (2:ℝ) ^ (-133:ℤ) := by
    rw [← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]; norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Finset.sum_congr rfl fun c _ => abs_val_ent P c.val,
      Fin.sum_univ_eq_sum_range (fun c => (magOf (fw 16 P c) : ℝ) * (2:ℝ) ^ (-133:ℤ)) 1024, ← Finset.sum_mul, Nat.cast_sum]
  · have e : ∀ c : Fin 1024, |(ent P c.val).val * (ent FN c.val).val| =
        (fun c => ((magOf (fw 16 P c) * magOf (fw 32 Q c % 65536) : ℕ) : ℝ) * (2:ℝ) ^ (-266:ℤ)) c.val := by
      intro c
      show |(ent P c.val).val * (ent FN c.val).val| = ((magOf (fw 16 P c.val) * magOf (fw 32 Q c.val % 65536) : ℕ) : ℝ) * (2:ℝ) ^ (-266:ℤ)
      rw [abs_mul, abs_val_ent, abs_val_ent, hq c.val c.isLt, e266]; push_cast; ring
    rw [Finset.sum_congr rfl fun c _ => e c,
      Fin.sum_univ_eq_sum_range (fun c => ((magOf (fw 16 P c) * magOf (fw 32 Q c % 65536) : ℕ) : ℝ) * (2:ℝ) ^ (-266:ℤ)) 1024,
      ← Finset.sum_mul, Nat.cast_sum]
  · have e : ∀ c : Fin 1024, (ent P c.val).val * (ent FN c.val).val * (uOf Q c : ℝ) =
        (fun c => (((hPos (fw 16 P c) (fw 32 Q c % 65536) (fw 32 Q c / 65536 % 65536) : ℕ) : ℝ) -
          ((hNeg (fw 16 P c) (fw 32 Q c % 65536) (fw 32 Q c / 65536 % 65536) : ℕ) : ℝ)) * (2:ℝ) ^ (-266:ℤ)) c.val := by
      intro c
      show _ = (((hPos (fw 16 P c.val) (fw 32 Q c.val % 65536) (fw 32 Q c.val / 65536 % 65536) : ℕ) : ℝ) -
          ((hNeg (fw 16 P c.val) (fw 32 Q c.val % 65536) (fw 32 Q c.val / 65536 % 65536) : ℕ) : ℝ)) * (2:ℝ) ^ (-266:ℤ)
      rw [hq c.val c.isLt]
      exact (entry3 P FN c.val _).1
    rw [Finset.sum_congr rfl fun c _ => e c, Fin.sum_univ_eq_sum_range
      (fun c => (((hPos (fw 16 P c) (fw 32 Q c % 65536) (fw 32 Q c / 65536 % 65536) : ℕ) : ℝ) -
        ((hNeg (fw 16 P c) (fw 32 Q c % 65536) (fw 32 Q c / 65536 % 65536) : ℕ) : ℝ)) * (2:ℝ) ^ (-266:ℤ)) 1024,
      ← Finset.sum_mul, Finset.sum_sub_distrib, Nat.cast_sum, Nat.cast_sum]
  · have e : ∀ c : Fin 1024, |(ent P c.val).val * (ent FN c.val).val * (uOf Q c : ℝ)| =
        (fun c => (((hPos (fw 16 P c) (fw 32 Q c % 65536) (fw 32 Q c / 65536 % 65536) : ℕ) : ℝ) +
          ((hNeg (fw 16 P c) (fw 32 Q c % 65536) (fw 32 Q c / 65536 % 65536) : ℕ) : ℝ)) * (2:ℝ) ^ (-266:ℤ)) c.val := by
      intro c
      show _ = (((hPos (fw 16 P c.val) (fw 32 Q c.val % 65536) (fw 32 Q c.val / 65536 % 65536) : ℕ) : ℝ) +
          ((hNeg (fw 16 P c.val) (fw 32 Q c.val % 65536) (fw 32 Q c.val / 65536 % 65536) : ℕ) : ℝ)) * (2:ℝ) ^ (-266:ℤ)
      rw [hq c.val c.isLt]
      exact (entry3 P FN c.val _).2
    rw [Finset.sum_congr rfl fun c _ => e c, Fin.sum_univ_eq_sum_range
      (fun c => (((hPos (fw 16 P c) (fw 32 Q c % 65536) (fw 32 Q c / 65536 % 65536) : ℕ) : ℝ) +
        ((hNeg (fw 16 P c) (fw 32 Q c % 65536) (fw 32 Q c / 65536 % 65536) : ℕ) : ℝ)) * (2:ℝ) ^ (-266:ℤ)) 1024,
      ← Finset.sum_mul, Finset.sum_add_distrib, Nat.cast_sum, Nat.cast_sum]

/-- **The head certificate is sound.** -/
theorem head_sound {R0 Pr Nr Wm mn ms FN Q : Nat} {HC : List (List Nat)} (hV : 151936 ≤ 128 * HC.length)
    (hH : AllIdx (fun k L => allIx (pH R0 Pr Nr Wm mn ms Q) (128 * k) L = true ∧ min 128 (151936 - 128 * k) ≤ L.length) 0 HC)
    (hF : vecOkC 136 4 FN = true) (hQ : qOk FN Q 1024 = true) (hR : R0 < 151936) (hmu : 2 ^ ms ≤ mn * 2 ^ 40)
    (κ : ℝ) (hκ0 : 0 ≤ κ) (hκ : κ * ((Wm : ℝ) * (2:ℝ) ^ (-266:ℤ)) ≤ (mn : ℝ) / 2 ^ ms / 8) :
    AnsSpec2 (headOf HC) (fnOf FN) (uOf Q) ⟨R0, hR⟩ κ ((mn : ℝ) / 2 ^ ms) := by
  have rH := fun t (ht : t < 151936) => pH_spec (tblIx_ok (p := pH R0 Pr Nr Wm mn ms Q) (by norm_num) hV hH t ht)
  have hq := fun c (hc : c < 1024) => (qOk_spec 1024 hQ c hc).1
  have eF := vecOkC_spec hF
  have hu0 : (0:ℝ) < (2:ℝ) ^ (-266:ℤ) := by positivity
  refine ⟨fun t c => ?_, fun t => ?_, fun c => ?_, ?_, fun t => ?_, fun t ht => ?_⟩
  · exact fin_of_ex ((rH t.val t.isLt).1 c.val c.isLt) (by norm_num)
  · show ∑ c : Fin 1024, |(ent (tblRow HC 128 t.val) c.val).val| ≤ 2 ^ 20
    rw [(row_sums (tblRow HC 128 t.val) FN Q hq).1]
    have h1 : ((∑ c ∈ Finset.range 1024, magOf (fw 16 (tblRow HC 128 t.val) c) : ℕ) : ℝ) ≤ 2 ^ 153 := by
      exact_mod_cast (rH t.val t.isLt).2.1
    have e2 : (2:ℝ) ^ 153 * (2:ℝ) ^ (-133:ℤ) = 2 ^ 20 := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]; norm_num
    rw [← e2]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
  · have := eF c.val (by have := c.isLt; omega)
    exact ⟨fin_of_ex this (by norm_num), abs_ent_le this (by norm_num)⟩
  · have h1 : ((2 ^ ms : ℕ) : ℝ) ≤ ((mn * 2 ^ 40 : ℕ) : ℝ) := by exact_mod_cast hmu
    push_cast at h1
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  · show κ * ∑ c : Fin 1024, |(ent (tblRow HC 128 t.val) c.val).val * (ent FN c.val).val| ≤ (mn : ℝ) / 2 ^ ms / 8
    rw [(row_sums (tblRow HC 128 t.val) FN Q hq).2.1]
    have h1 : ((∑ c ∈ Finset.range 1024, magOf (fw 16 (tblRow HC 128 t.val) c) * magOf (fw 32 Q c % 65536) : ℕ) : ℝ) ≤ Wm := by
      exact_mod_cast (rH t.val t.isLt).2.2.1
    refine le_trans ?_ hκ
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hu0.le) hκ0
  · have htR : t.val ≠ R0 := fun h => ht (Fin.ext h)
    obtain ⟨hPr, hNr⟩ := (rH R0 hR).2.2.2.1 rfl
    have hwin := (rH t.val t.isLt).2.2.2.2 htR
    show (∑ c : Fin 1024, |(ent (tblRow HC 128 R0) c.val).val * (ent FN c.val).val * (uOf Q c : ℝ)| +
        ∑ c : Fin 1024, |(ent (tblRow HC 128 t.val) c.val).val * (ent FN c.val).val * (uOf Q c : ℝ)|) / 32 + (mn : ℝ) / 2 ^ ms ≤
      ∑ c : Fin 1024, (ent (tblRow HC 128 R0) c.val).val * (ent FN c.val).val * (uOf Q c : ℝ) -
        ∑ c : Fin 1024, (ent (tblRow HC 128 t.val) c.val).val * (ent FN c.val).val * (uOf Q c : ℝ)
    obtain ⟨-, -, sr3, sr4⟩ := row_sums (tblRow HC 128 R0) FN Q hq
    obtain ⟨-, -, st3, st4⟩ := row_sums (tblRow HC 128 t.val) FN Q hq
    rw [sr3, sr4, st3, st4, hPr, hNr]
    generalize (∑ c ∈ Finset.range 1024, hPos (fw 16 (tblRow HC 128 t.val) c) (fw 32 Q c % 65536) (fw 32 Q c / 65536 % 65536)) = Pt at hwin ⊢
    generalize (∑ c ∈ Finset.range 1024, hNeg (fw 16 (tblRow HC 128 t.val) c) (fw 32 Q c % 65536) (fw 32 Q c / 65536 % 65536)) = Nt at hwin ⊢
    have h1 : (((Pr + Nr + Pt + Nt) * 2 ^ ms + 32 * mn * 2 ^ 266 + 32 * 2 ^ ms * (Nr + Pt) : ℕ) : ℝ) ≤
        ((32 * 2 ^ ms * (Pr + Nt) : ℕ) : ℝ) := by exact_mod_cast hwin
    push_cast at h1
    have hu : (2:ℝ) ^ (-266:ℤ) = ((2:ℝ) ^ 266)⁻¹ := by
      rw [show (-266:ℤ) = -((266:ℕ):ℤ) by norm_num, zpow_neg, zpow_natCast]
    rw [hu]
    have hw : (0:ℝ) < (2:ℝ) ^ 266 := by positivity
    have hs : (0:ℝ) < 2 ^ ms := by positivity
    rw [← sub_nonneg]
    have e : ((Pr : ℝ) - Nr) * ((2:ℝ) ^ 266)⁻¹ - ((Pt : ℝ) - Nt) * ((2:ℝ) ^ 266)⁻¹ -
        ((((Pr : ℝ) + Nr) * ((2:ℝ) ^ 266)⁻¹ + ((Pt : ℝ) + Nt) * ((2:ℝ) ^ 266)⁻¹) / 32 + (mn : ℝ) / 2 ^ ms) =
        (32 * 2 ^ ms * ((Pr : ℝ) + Nt) - (((Pr : ℝ) + Nr + Pt + Nt) * 2 ^ ms + 32 * mn * 2 ^ 266 + 32 * 2 ^ ms * ((Nr : ℝ) + Pt))) /
          (32 * 2 ^ 266 * 2 ^ ms) := by
      field_simp; ring
    rw [e]
    exact div_nonneg (by linarith) (by positivity)

end CertL
