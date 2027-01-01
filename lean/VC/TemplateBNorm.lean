/-
VC.TemplateBNorm: lemma M1 of the general theorem (plan L3, uniform bound 1), the norm is exact at a mark (`norm_at_mark'`).  A row
with 1 at each of its A anchor columns, whole numbers z c 2^-14 (|z c| <= 255, Σ z c^2 <= 2^19) outside the anchors and a set S, and
small entries on S (Σ σ c^2 <= 2^-20), has its scale rho within 2^-sig (1 + 1/625) of 2^-sig when d = A 4^sig and sig <= 5 (eps =
10^-6); the stored normalised row is then exactly 2^sig at every anchor and z c 2^(sig-14) outside the anchors and S: rms_tight gives
the exact quotient within 2^-16, and a value within 1/512 of a normal bf16 number rounds to it (`round_near`, from NetSem.Bridge
`round_known`).  For 0.6B (A = 1, sig = 5): 32 and z 2^-9; for 4B (A = 10, sig = 4): 16 and z 2^-10.
-/
import NetSem.Bridge
import NetSem2.Contract3
import Cert.BlockChk

open NetSem NetSem2 B16

namespace VC.TB

/-! ## Rounding near a known bf16 number -/

/-- the magnitude of a normal number is at most 256 of its smallest gaps -/
theorem mag_le_lgap (b : B16) (hex : 2 ≤ b.ex) : (b.mag : ℤ) ≤ 256 * lgap b := by
  have hfr := b.fr_lt
  obtain ⟨k, hk⟩ : ∃ k, b.ex = k + 2 := ⟨b.ex - 2, by omega⟩
  have hmag : (b.mag : ℤ) = (128 + (b.fr : ℤ)) * 2 ^ (k + 1) := by
    unfold B16.mag
    rw [if_neg (by omega), hk, show k + 2 - 1 = k + 1 by omega]
    push_cast
    ring
  have hp : (0:ℤ) < 2 ^ k := by positivity
  have hfr' : (b.fr : ℤ) ≤ 127 := by exact_mod_cast (show b.fr ≤ 127 by omega)
  unfold lgap
  rw [hk, hmag, show k + 2 - 2 = k by omega, show k + 2 - 1 = k + 1 by omega]
  split_ifs with h0
  · rw [h0, pow_succ]
    push_cast
    nlinarith
  · rw [pow_succ]
    nlinarith

/-- a number of size at least 2^-120 has an exponent field of at least 2 -/
theorem ex_ge_two_of_big (b : B16) (hbig : (2:ℝ) ^ (-120:ℤ) ≤ |b.val|) : 2 ≤ b.ex := by
  by_contra h
  push_neg at h
  have hfr := b.fr_lt
  have hm : b.mag ≤ 255 := by
    unfold B16.mag
    rcases (show b.ex = 0 ∨ b.ex = 1 by omega) with h0 | h0
    · rw [h0]
      simp
      omega
    · rw [h0]
      simp
      omega
  have habs : |b.val| = (b.mag : ℝ) * (2:ℝ) ^ (-133:ℤ) := by
    unfold B16.val
    rw [abs_mul, abs_of_pos unit_pos]
    have : |(b.ival : ℝ)| = (b.mag : ℝ) := by exact_mod_cast abs_ival b
    rw [this]
  have hm' : (b.mag : ℝ) ≤ 255 := by exact_mod_cast hm
  have h1 : (b.mag : ℝ) * (2:ℝ) ^ (-133:ℤ) ≤ 255 * (2:ℝ) ^ (-133:ℤ) := mul_le_mul_of_nonneg_right hm' unit_pos.le
  have h2 : (255:ℝ) * (2:ℝ) ^ (-133:ℤ) < (2:ℝ) ^ (-120:ℤ) := by
    rw [show (-120:ℤ) = 13 + (-133) by norm_num, zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
    have := unit_pos
    norm_num
  linarith

/-- **a value within 1/512 of a normal bf16 number rounds to it** -/
theorem round_near (b r : B16) (s : ℝ) (hb : b.fin) (hbig : (2:ℝ) ^ (-120:ℤ) ≤ |b.val|) (hr : IsRound s r)
    (h : 512 * |s - b.val| < |b.val|) : r.val = b.val := by
  have hex := ex_ge_two_of_big b hbig
  apply round_known hb hex hr
  have h1 : (b.mag : ℝ) ≤ 256 * (lgap b : ℝ) := by exact_mod_cast mag_le_lgap b hex
  have habs : |b.val| = (b.mag : ℝ) * (2:ℝ) ^ (-133:ℤ) := by
    unfold B16.val
    rw [abs_mul, abs_of_pos unit_pos]
    have : |(b.ival : ℝ)| = (b.mag : ℝ) := by exact_mod_cast abs_ival b
    rw [this]
  have hu := unit_pos
  have h2 : |b.val| ≤ 256 * ((lgap b : ℝ) * (2:ℝ) ^ (-133:ℤ)) := by
    rw [habs]
    nlinarith
  linarith

/-! ## M1 -/

/-- **(M1) the norm is exact at a mark**: the statement of VC.Lemmas `norm_at_mark` with sig <= 5 (for sig >= 6 the eps of the norm
alone moves the scale by more than the rounding allows: 10^-6 4^6 > 2^-9) -/
theorem norm_at_mark_full {K : Kernel} {eps base : ℝ} {m Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ} {d : ℕ}
    (hK : K.Ok3 eps base m Tmax Pmax Ws Ns) (heps : eps = 1 / 1000000) (hd : Sz2 Ns d) {I : Type}
    (x : I → Fin d → B16) (i : I) (anchors S : Finset (Fin d)) (sig : ℕ) (hscale : d = anchors.card * 4 ^ sig)
    (hsig : sig ≤ 5)
    (z : Fin d → ℤ) (σ : Fin d → ℝ) (ha : ∀ a ∈ anchors, x i a = Cert.bv 16256) (haS : ∀ a ∈ anchors, a ∉ S)
    (hc : ∀ c, c ∉ anchors → c ∉ S → (x i c).fin ∧ (x i c).val = (z c : ℝ) * (2:ℝ) ^ (-14:ℤ))
    (hz : ∀ c, |z c| ≤ 255) (hz2 : ∑ c, (z c) ^ 2 ≤ 2 ^ 19)
    (hs : ∀ c ∈ S, (x i c).fin ∧ |(x i c).val| ≤ σ c) (hσ : ∑ c ∈ S, σ c ^ 2 ≤ (2:ℝ) ^ (-20:ℤ)) :
    (∀ a ∈ anchors, (K.rms x i a).fin ∧ (K.rms x i a).val = (2:ℝ) ^ (sig : ℤ)) ∧
      (∀ c, c ∉ anchors → c ∉ S → (K.rms x i c).fin ∧ (K.rms x i c).val = (z c : ℝ) * (2:ℝ) ^ ((sig : ℤ) - 14)) ∧
      ∀ c ∈ S, ∀ b : B16, b.fin → (2:ℝ) ^ (-120:ℤ) ≤ |b.val| → b.val = (2:ℝ) ^ (sig : ℤ) * (x i c).val →
        (K.rms x i c).fin ∧ (K.rms x i c).val = b.val := by
  subst heps
  -- no anchor: no column
  by_cases hA0 : anchors.card = 0
  · have hd0 : d = 0 := by rw [hscale, hA0, zero_mul]
    subst hd0
    exact ⟨fun a _ => a.elim0, fun c => c.elim0, fun c => c.elim0⟩
  have hA1 : (1:ℝ) ≤ (anchors.card : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hA0
  set A : ℝ := (anchors.card : ℝ) with hAdef
  set T : ℝ := (2:ℝ) ^ sig with hTdef
  have hT : (0:ℝ) < T := by positivity
  have hT32 : T ≤ 32 := by
    have : (2:ℝ) ^ sig ≤ (2:ℝ) ^ 5 := pow_le_pow_right₀ (by norm_num) hsig
    rw [hTdef]
    linarith [show (2:ℝ) ^ 5 = 32 by norm_num]
  have hdR : (d : ℝ) = A * T ^ 2 := by
    have hd' : (d : ℝ) = (anchors.card : ℝ) * (4:ℝ) ^ sig := by exact_mod_cast hscale
    rw [hd', hAdef, hTdef, ← pow_mul, mul_comm sig 2, pow_mul]
    norm_num
  -- every entry finite and small
  have hσc : ∀ c ∈ S, σ c ^ 2 ≤ (2:ℝ) ^ (-20:ℤ) := fun c hcS =>
    (Finset.single_le_sum (fun j _ => sq_nonneg (σ j)) hcS).trans hσ
  have hfin : ∀ c, (x i c).fin := by
    intro c
    by_cases hca : c ∈ anchors
    · rw [ha c hca]
      exact Cert.bv_one.1
    · by_cases hcS : c ∈ S
      · exact (hs c hcS).1
      · exact (hc c hca hcS).1
  have hbnd : ∀ c, |(x i c).val| ≤ (2:ℝ) ^ (56:ℤ) := by
    intro c
    have h56 : (1:ℝ) ≤ (2:ℝ) ^ (56:ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
    by_cases hca : c ∈ anchors
    · rw [ha c hca, Cert.bv_one.2]
      simpa using h56
    · by_cases hcS : c ∈ S
      · have h1 := (hs c hcS).2
        have h2 := hσc c hcS
        have h3 : (2:ℝ) ^ (-20:ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
        have h4 : |(x i c).val| ≤ 1 := by
          by_contra hgt
          push_neg at hgt
          have : (1:ℝ) < σ c := lt_of_lt_of_le hgt h1
          nlinarith
        linarith
      · rw [(hc c hca hcS).2, abs_mul, abs_of_pos (by positivity : (0:ℝ) < (2:ℝ) ^ (-14:ℤ))]
        have hz' : |(z c : ℝ)| ≤ 255 := by exact_mod_cast hz c
        have h14 : (2:ℝ) ^ (-14:ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
        have : |(z c : ℝ)| * (2:ℝ) ^ (-14:ℤ) ≤ 255 * 1 :=
          mul_le_mul hz' h14 (by positivity) (by norm_num)
        have h255 : (255:ℝ) ≤ (2:ℝ) ^ (56:ℤ) := by norm_num
        linarith
  -- the sum of squares
  set Q : ℝ := ∑ c, (x i c).val ^ 2 with hQdef
  have hpt_lo : ∀ c, (if c ∈ anchors then (1:ℝ) else 0) ≤ (x i c).val ^ 2 := by
    intro c
    split_ifs with hca
    · rw [ha c hca, Cert.bv_one.2]
      norm_num
    · positivity
  have h28 : ((2:ℝ) ^ (-14:ℤ)) ^ 2 = (2:ℝ) ^ (-28:ℤ) := by
    rw [← zpow_natCast, ← zpow_mul]
    norm_num
  have hpt_hi : ∀ c, (x i c).val ^ 2 ≤
      (if c ∈ anchors then (1:ℝ) else 0) + (if c ∈ S then σ c ^ 2 else 0) + (z c : ℝ) ^ 2 * (2:ℝ) ^ (-28:ℤ) := by
    intro c
    have hz0 := sq_nonneg (z c : ℝ)
    have hp28 : (0:ℝ) < (2:ℝ) ^ (-28:ℤ) := by positivity
    by_cases hca : c ∈ anchors
    · rw [if_pos hca, if_neg (haS c hca), ha c hca, Cert.bv_one.2]
      nlinarith
    · rw [if_neg hca]
      by_cases hcS : c ∈ S
      · rw [if_pos hcS]
        have h2 := (hs c hcS).2
        have hx2 : (x i c).val ^ 2 ≤ σ c ^ 2 := by
          calc (x i c).val ^ 2 = |(x i c).val| ^ 2 := (sq_abs _).symm
            _ ≤ σ c ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
        nlinarith
      · rw [if_neg hcS, (hc c hca hcS).2, mul_pow, h28]
        linarith
  have hQlo : A ≤ Q := by
    calc A = ∑ c, (if c ∈ anchors then (1:ℝ) else 0) := by
            rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one, hAdef]
      _ ≤ Q := Finset.sum_le_sum (fun c _ => hpt_lo c)
  have hz2R : ∑ c, (z c : ℝ) ^ 2 ≤ 2 ^ 19 := by exact_mod_cast hz2
  have hQhi : Q ≤ A + (2:ℝ) ^ (-20:ℤ) + (2:ℝ) ^ (-9:ℤ) := by
    have e1 : ∑ c, ((if c ∈ anchors then (1:ℝ) else 0) + (if c ∈ S then σ c ^ 2 else 0) +
        (z c : ℝ) ^ 2 * (2:ℝ) ^ (-28:ℤ)) = A + ∑ c ∈ S, σ c ^ 2 + (∑ c, (z c : ℝ) ^ 2) * (2:ℝ) ^ (-28:ℤ) := by
      simp only [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one,
        Finset.sum_mul]
      rw [hAdef]
    have e2 : (2:ℝ) ^ 19 * (2:ℝ) ^ (-28:ℤ) = (2:ℝ) ^ (-9:ℤ) := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
      norm_num
    have hp28 : (0:ℝ) < (2:ℝ) ^ (-28:ℤ) := by positivity
    calc Q ≤ _ := Finset.sum_le_sum (fun c _ => hpt_hi c)
      _ = A + ∑ c ∈ S, σ c ^ 2 + (∑ c, (z c : ℝ) ^ 2) * (2:ℝ) ^ (-28:ℤ) := e1
      _ ≤ A + (2:ℝ) ^ (-20:ℤ) + (2:ℝ) ^ 19 * (2:ℝ) ^ (-28:ℤ) := by
          have := mul_le_mul_of_nonneg_right hz2R hp28.le
          linarith
      _ = A + (2:ℝ) ^ (-20:ℤ) + (2:ℝ) ^ (-9:ℤ) := by rw [e2]
  -- the scale: 1 <= rho T <= 1 + 1/625
  set ρ : ℝ := rho (1 / 1000000) (x i) with hρdef
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg (fun c _ => sq_nonneg _)
  have hρsq : ρ ^ 2 = Q / d + 1 / 1000000 := by
    rw [hρdef]
    unfold rho
    rw [Real.sq_sqrt (by positivity), Fintype.card_fin]
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρT2 : (ρ * T) ^ 2 = Q / A + 1 / 1000000 * T ^ 2 := by
    rw [mul_pow, hρsq, hdR]
    field_simp
  have hA0' : (0:ℝ) < A := by linarith
  have hQA1 : 1 ≤ Q / A := by rw [le_div_iff₀ hA0']; linarith
  have hQA2 : Q / A ≤ 1 + (2:ℝ) ^ (-20:ℤ) + (2:ℝ) ^ (-9:ℤ) := by
    rw [div_le_iff₀ hA0']
    have h20 : (0:ℝ) ≤ (2:ℝ) ^ (-20:ℤ) := by positivity
    have h9 : (0:ℝ) ≤ (2:ℝ) ^ (-9:ℤ) := by positivity
    nlinarith
  have hT2 : T ^ 2 ≤ 1024 := by nlinarith
  have hlo2 : 1 ≤ (ρ * T) ^ 2 := by
    rw [hρT2]
    have : 0 ≤ 1 / 1000000 * T ^ 2 := by positivity
    linarith
  have hhi2 : (ρ * T) ^ 2 ≤ (1 + 1 / 625) ^ 2 := by
    rw [hρT2]
    have e20 : (2:ℝ) ^ (-20:ℤ) ≤ 1 / 1000000 := by norm_num
    have e9 : (2:ℝ) ^ (-9:ℤ) ≤ 1954 / 1000000 := by norm_num
    nlinarith
  have hρT0 : 0 ≤ ρ * T := mul_nonneg hρ0 hT.le
  have hρT1 : 1 ≤ ρ * T := by
    by_contra hlt
    push_neg at hlt
    nlinarith
  have hρThi : ρ * T ≤ 1 + 1 / 625 := by
    by_contra hgt
    push_neg at hgt
    nlinarith
  have hρpos : 0 < ρ := by
    by_contra hle
    push_neg at hle
    have : ρ = 0 := le_antisymm hle hρ0
    rw [this, zero_mul] at hρT1
    linarith
  -- the factor 1 / (rho T) is within 1/625 of 1
  have hρTpos : 0 < ρ * T := by linarith
  have hf1 : 1 / (ρ * T) ≤ 1 := by rw [div_le_one hρTpos]; exact hρT1
  have hf2 : 624 / 625 ≤ 1 / (ρ * T) := by
    rw [le_div_iff₀ hρTpos]
    nlinarith
  have hf : |1 / (ρ * T) - 1| ≤ 1 / 625 := by
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  -- an entry v of the row with v / rho = b (1 / (rho T)), b a normal bf16 number: the stored result is b
  have key : ∀ (c : Fin d) (b : B16), b.fin → (2:ℝ) ^ (-120:ℤ) ≤ |b.val| →
      (x i c).val / ρ = b.val * (1 / (ρ * T)) → (K.rms x i c).fin ∧ (K.rms x i c).val = b.val := by
    intro c b hb hbig hq
    have hb0 : 0 < |b.val| := lt_of_lt_of_le (by positivity) hbig
    have hqabs : |(x i c).val / ρ| ≤ |b.val| := by
      rw [hq, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / (ρ * T))]
      exact mul_le_of_le_one_right hb0.le hf1
    have hqlow : |b.val| * (624 / 625) ≤ |(x i c).val / ρ| := by
      rw [hq, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / (ρ * T))]
      exact mul_le_mul_of_nonneg_left hf2 hb0.le
    have hnormal : (2:ℝ) ^ (-126:ℤ) ≤ |(x i c).val / ρ| := by
      have h126 : (2:ℝ) ^ (-126:ℤ) ≤ (2:ℝ) ^ (-120:ℤ) * (624 / 625) := by norm_num
      have h2 := mul_le_mul_of_nonneg_right hbig (show (0:ℝ) ≤ 624 / 625 by norm_num)
      linarith
    obtain ⟨t, ht, hr⟩ := hK.rms_tight x i (by rw [Fintype.card_fin]; exact hd) hfin hbnd c hnormal
    refine ⟨hr.fin, round_near b _ t hb hbig hr ?_⟩
    have hdist : |(x i c).val / ρ - b.val| ≤ |b.val| / 625 := by
      rw [hq, show b.val * (1 / (ρ * T)) - b.val = b.val * (1 / (ρ * T) - 1) by ring, abs_mul]
      have := mul_le_mul_of_nonneg_left hf (abs_nonneg b.val)
      linarith
    have h16 : (2:ℝ) ^ (-16:ℤ) = 1 / 65536 := by norm_num
    rw [h16] at ht
    have htri := abs_sub_le t ((x i c).val / ρ) b.val
    have : |t - (x i c).val / ρ| ≤ |b.val| / 65536 := by
      have := mul_le_mul_of_nonneg_left hqabs (show (0:ℝ) ≤ 1 / 65536 by norm_num)
      linarith
    linarith
  refine ⟨fun a hcA => ?_, fun c hca hcS => ?_, fun c hcS b hb hbig hbv => ?_⟩
  · -- an anchor: 1 / rho = 2^sig (1 / (rho T))
    obtain ⟨b, hb, hbv⟩ := exists_val 1 sig (by norm_num) (by omega) (by omega)
    have hbv' : b.val = T := by rw [hbv, hTdef]; push_cast; rw [zpow_natCast]; ring
    have hbig : (2:ℝ) ^ (-120:ℤ) ≤ |b.val| := by
      rw [hbv', abs_of_pos hT]
      have : (1:ℝ) ≤ T := one_le_pow₀ (by norm_num)
      have h120 : (2:ℝ) ^ (-120:ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
      linarith
    have hq : (x i a).val / ρ = b.val * (1 / (ρ * T)) := by
      rw [ha a hcA, Cert.bv_one.2, hbv']
      field_simp
    obtain ⟨h1, h2⟩ := key a b hb hbig hq
    refine ⟨h1, ?_⟩
    rw [h2, hbv', hTdef, zpow_natCast]
  · by_cases hz0 : z c = 0
    · -- a zero entry: the stored result is 0
      have hx0 : (x i c).val = 0 := by rw [(hc c hca hcS).2, hz0]; simp
      obtain ⟨t, ht, hr⟩ := hK.rms_ok x i (by rw [Fintype.card_fin]; exact hd) hfin hbnd c
      rw [hx0, zero_div, abs_zero, mul_zero, sub_zero] at ht
      have ht0 : t = 0 := abs_nonpos_iff.mp ht
      rw [ht0] at hr
      refine ⟨hr.fin, ?_⟩
      rw [hr.zero, hz0]
      simp
    · obtain ⟨b, hb, hbv⟩ := exists_val (z c) ((sig : ℤ) - 14) (by linarith [hz c]) (by omega) (by omega)
      have hzR : (1:ℝ) ≤ |(z c : ℝ)| := by exact_mod_cast Int.one_le_abs hz0
      have hbig : (2:ℝ) ^ (-120:ℤ) ≤ |b.val| := by
        rw [hbv, abs_mul, abs_of_pos (by positivity : (0:ℝ) < (2:ℝ) ^ ((sig : ℤ) - 14))]
        have h1 : (2:ℝ) ^ (-120:ℤ) ≤ (2:ℝ) ^ ((sig : ℤ) - 14) := zpow_le_zpow_right₀ (by norm_num) (by omega)
        nlinarith [show (0:ℝ) < (2:ℝ) ^ ((sig : ℤ) - 14) by positivity]
      have hq : (x i c).val / ρ = b.val * (1 / (ρ * T)) := by
        rw [(hc c hca hcS).2, hbv, hTdef, zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0), zpow_natCast]
        have h14 : (2:ℝ) ^ (14:ℤ) * (2:ℝ) ^ (-14:ℤ) = 1 := by
          rw [← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
          norm_num
        field_simp
      obtain ⟨h1, h2⟩ := key c b hb hbig hq
      exact ⟨h1, by rw [h2, hbv]⟩
  · -- a small entry v on S with 2^sig v = b a normal bf16 number: v / rho = b (1 / (rho T))
    have hq : (x i c).val / ρ = b.val * (1 / (ρ * T)) := by
      rw [hbv, hTdef, zpow_natCast]
      field_simp
    exact key c b hb hbig hq

/-- **(M1) the norm is exact at a mark**: the statement of VC.Lemmas `norm_at_mark` with sig <= 5 (for sig >= 6 the eps of the norm
alone moves the scale by more than the rounding allows: 10^-6 4^6 > 2^-9) -/
theorem norm_at_mark' {K : Kernel} {eps base : ℝ} {m Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ} {d : ℕ}
    (hK : K.Ok3 eps base m Tmax Pmax Ws Ns) (heps : eps = 1 / 1000000) (hd : Sz2 Ns d) {I : Type}
    (x : I → Fin d → B16) (i : I) (anchors S : Finset (Fin d)) (sig : ℕ) (hscale : d = anchors.card * 4 ^ sig)
    (hsig : sig ≤ 5)
    (z : Fin d → ℤ) (σ : Fin d → ℝ) (ha : ∀ a ∈ anchors, x i a = Cert.bv 16256) (haS : ∀ a ∈ anchors, a ∉ S)
    (hc : ∀ c, c ∉ anchors → c ∉ S → (x i c).fin ∧ (x i c).val = (z c : ℝ) * (2:ℝ) ^ (-14:ℤ))
    (hz : ∀ c, |z c| ≤ 255) (hz2 : ∑ c, (z c) ^ 2 ≤ 2 ^ 19)
    (hs : ∀ c ∈ S, (x i c).fin ∧ |(x i c).val| ≤ σ c) (hσ : ∑ c ∈ S, σ c ^ 2 ≤ (2:ℝ) ^ (-20:ℤ)) :
    (∀ a ∈ anchors, (K.rms x i a).fin ∧ (K.rms x i a).val = (2:ℝ) ^ (sig : ℤ)) ∧
      ∀ c, c ∉ anchors → c ∉ S → (K.rms x i c).fin ∧ (K.rms x i c).val = (z c : ℝ) * (2:ℝ) ^ ((sig : ℤ) - 14) :=
  let h := norm_at_mark_full hK heps hd x i anchors S sig hscale hsig z σ ha haS hc hz hz2 hs hσ
  ⟨h.1, h.2.1⟩

end VC.TB
