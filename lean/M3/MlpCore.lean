/-
M3.MlpCore: generic facts about the MLP of an added layer at a position whose normalised row is known.
* `round_pow2`, `norm_pow2`, `norm_le`: a row whose scale rho is 2^r within 2^-12 normalises every entry that is 0 or a normal power of
  two (times 2^r) to exactly that number (contract v2's norm clause, 2^-10, is enough); any other entry to at most its size times
  2^-r (1 + 2^-7).
* `gate_exact`: products that are whole numbers with sizes adding up to at most 2^24 are summed exactly (contract v3, `lin_exact24`).
* `hidden_on`, `hidden_off`: gate 128 n (1 <= n <= 256) and up 2^-7 give the hidden value n; gate 0 or <= -128 gives 0.
* `lin_exact_val`, `lin_single`: exact down projections.
* `lin_le_of_bound`: a gate whose exact sum is far below -128 stays <= -128 with the 2^-8 error of contract v2 (robust bound).
* `lin_snap24`: 24-bit accumulation (`lin_fp32`) lands exactly on a bf16 number when the exact sum is close enough to it.
* residual additions: `res_exact`, `res_absorb`, `res_pz`.
No data of any model here.
-/
import NetSem2.Contract3
import NetSem2.Bounds2
import NetSem.Bridge

open scoped BigOperators
open B16 NetSem NetSem2

namespace M3

variable {K : Kernel} {eps base : ℝ} {m0 Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}

/-! ### normal powers of two -/

/-- size of a bf16 number whose fraction field is 0 -/
theorem abs_val_pow2 {b : B16} (hfr : b.fr = 0) (hex : 2 ≤ b.ex) :
    |b.val| = 256 * (2:ℝ) ^ (b.ex - 2) * (2:ℝ) ^ (-133:ℤ) := by
  have hm : (b.mag : ℝ) = 256 * (2:ℝ) ^ (b.ex - 2) := by
    unfold B16.mag
    rw [if_neg (by omega), hfr]
    have e : b.ex - 1 = (b.ex - 2) + 1 := by omega
    rw [e, pow_succ]; push_cast; ring
  unfold B16.val
  rw [abs_mul, abs_of_pos unit_pos]
  have h1 : |((b.ival : ℤ) : ℝ)| = (b.mag : ℝ) := by rw [← Int.cast_abs, abs_ival, Int.cast_natCast]
  rw [h1, hm]

theorem val_pow2_ne {b : B16} (hfr : b.fr = 0) (hex : 2 ≤ b.ex) : b.val ≠ 0 := by
  intro h
  have := abs_val_pow2 hfr hex
  rw [h, abs_zero] at this
  have : (0:ℝ) < 256 * (2:ℝ) ^ (b.ex - 2) * (2:ℝ) ^ (-133:ℤ) := by positivity
  linarith

/-- a normal power of two (fraction field 0) is the rounding of every number within 2^-9 of it, relatively -/
theorem round_pow2 {b r : B16} {t : ℝ} (hb : b.fin) (hfr : b.fr = 0) (hex : 2 ≤ b.ex) (hr : IsRound t r)
    (h : |t - b.val| < |b.val| / 512) : r.val = b.val := by
  apply round_known hb hex hr
  have hl : (lgap b : ℝ) = (2:ℝ) ^ (b.ex - 2) := by
    unfold lgap; rw [if_pos hfr]; push_cast; ring
  rw [hl]; rw [abs_val_pow2 hfr hex] at h
  have e : 256 * (2:ℝ) ^ (b.ex - 2) * (2:ℝ) ^ (-133:ℤ) / 512 = ((2:ℝ) ^ (b.ex - 2) * (2:ℝ) ^ (-133:ℤ)) / 2 := by ring
  rw [e] at h
  generalize (2:ℝ) ^ (b.ex - 2) * (2:ℝ) ^ (-133:ℤ) = X at h ⊢
  linarith

/-- the norm of a row whose scale is 2^r within 2^-12: an entry that is 0 or a normal power of two b times 2^r normalises to b -/
theorem norm_pow2 (hK : K.Ok2 eps m0 Tmax Ws Ns) (heps : 0 < eps) {I κ : Type} [Fintype κ] (w : κ → B16) (x : I → κ → B16)
    (i : I) (c : κ) (hw : (w c).fin ∧ (w c).val = 1) (hx : ∀ c, (x i c).fin) (hxb : ∀ c, |(x i c).val| ≤ (2:ℝ) ^ (56:ℤ))
    (hn : Sz2 Ns (Fintype.card κ)) (r : ℤ) (hr : |rho eps (x i) * (2:ℝ) ^ (-r) - 1| ≤ (2:ℝ) ^ (-12:ℤ)) {b : B16}
    (hb : b = 0#16 ∨ (b.fin ∧ b.fr = 0 ∧ 2 ≤ b.ex)) (hxv : (x i c).val = b.val * (2:ℝ) ^ r) :
    (K.norm w x i c).fin ∧ (K.norm w x i c).val = b.val := by
  obtain ⟨h1, h2, -⟩ := norm_one2 hK heps w x i c hw hx hxb hn
  refine ⟨h1, ?_⟩
  rw [h2]
  obtain ⟨t, ht, hrt⟩ := hK.rms_ok x i hn hx hxb c
  have hρ0 : 0 < rho eps (x i) := rho_pos heps (x i)
  have hpr : (0:ℝ) < (2:ℝ) ^ r := by positivity
  have h12 : (2:ℝ) ^ (-12:ℤ) = 1 / 4096 := by norm_num [zpow_neg]
  rw [h12] at hr
  have hρne : rho eps (x i) ≠ 0 := hρ0.ne'
  have h2r : (2:ℝ) ^ r ≠ 0 := hpr.ne'
  set u := rho eps (x i) * (2:ℝ) ^ (-r) with hu
  have hu1 := abs_le.mp hr
  have hupos : 0 < u := by linarith
  have hX : (x i c).val / rho eps (x i) = b.val / u := by
    rw [hxv, hu, zpow_neg]
    field_simp
  rw [hX] at ht
  rcases hb with hb0 | ⟨hbf, hfr, hex⟩
  · have hbv : b.val = 0 := by rw [hb0]; exact val_zero16
    rw [hbv, zero_div, abs_zero, mul_zero, sub_zero] at ht
    have ht0 : t = 0 := abs_nonpos_iff.mp ht
    rw [ht0] at hrt; rw [hbv]; exact hrt.zero
  · apply round_pow2 hbf hfr hex hrt
    have h10 : (2:ℝ) ^ (-10:ℤ) = 1 / 1024 := by norm_num [zpow_neg]
    rw [h10] at ht
    have hb0 : 0 < |b.val| := abs_pos.mpr (val_pow2_ne hfr hex)
    have e1 : |b.val / u - b.val| = |b.val| * |1 - u| / u := by
      rw [show b.val / u - b.val = b.val * (1 - u) / u by field_simp]
      rw [abs_div, abs_mul, abs_of_pos hupos]
    have e2 : |b.val / u| = |b.val| / u := by rw [abs_div, abs_of_pos hupos]
    have h3 : |1 - u| ≤ 1 / 4096 := by rw [abs_sub_comm]; exact hr
    have h4 : |t - b.val / u| ≤ 1 / 1024 * (|b.val| / u) := by rw [← e2]; exact ht
    have h5 : |b.val / u - b.val| ≤ |b.val| * (1 / 4096) / u := by
      rw [e1]; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hb0.le) hupos.le
    have h6 : 1 / 1024 * (|b.val| / u) + |b.val| * (1 / 4096) / u < |b.val| / 512 := by
      have e3 : 1 / 1024 * (|b.val| / u) + |b.val| * (1 / 4096) / u = |b.val| * (5 / 4096) / u := by ring
      have e4 : |b.val| * (5 / 4096) / u ≤ |b.val| * (5 / 4095) := by
        rw [div_le_iff₀ hupos]; nlinarith
      rw [e3]; linarith
    calc |t - b.val| ≤ |t - b.val / u| + |b.val / u - b.val| := abs_sub_le _ _ _
      _ < |b.val| / 512 := by linarith

/-- the norm of a row whose scale is 2^r within 2^-12: every entry normalises to at most its size times 2^-r (1 + 2^-7) -/
theorem norm_le (hK : K.Ok2 eps m0 Tmax Ws Ns) (heps : 0 < eps) {I κ : Type} [Fintype κ] (w : κ → B16) (x : I → κ → B16)
    (i : I) (c : κ) (hw : (w c).fin ∧ (w c).val = 1) (hx : ∀ c, (x i c).fin) (hxb : ∀ c, |(x i c).val| ≤ (2:ℝ) ^ (56:ℤ))
    (hn : Sz2 Ns (Fintype.card κ)) (r : ℤ) (hr : |rho eps (x i) * (2:ℝ) ^ (-r) - 1| ≤ (2:ℝ) ^ (-12:ℤ)) :
    (K.norm w x i c).fin ∧ |(K.norm w x i c).val| ≤ |(x i c).val| * (2:ℝ) ^ (-r) * (1 + 1 / 128) + (2:ℝ) ^ (-134:ℤ) := by
  obtain ⟨h1, h2, -⟩ := norm_one2 hK heps w x i c hw hx hxb hn
  refine ⟨h1, ?_⟩
  rw [h2]
  obtain ⟨t, ht, hrt⟩ := hK.rms_ok x i hn hx hxb c
  have hρ0 : 0 < rho eps (x i) := rho_pos heps (x i)
  have h12 : (2:ℝ) ^ (-12:ℤ) = 1 / 4096 := by norm_num [zpow_neg]
  rw [h12] at hr
  have hpr : (0:ℝ) < (2:ℝ) ^ (-r) := by positivity
  set u := rho eps (x i) * (2:ℝ) ^ (-r) with hu
  have hu1 := abs_le.mp hr
  have hupos : 0 < u := by linarith
  set A := |(x i c).val| * (2:ℝ) ^ (-r) with hAdef
  have hA : 0 ≤ A := by positivity
  have hX : |(x i c).val / rho eps (x i)| = A / u := by
    rw [abs_div, abs_of_pos hρ0, hu, hAdef]; field_simp
  have h10 : (2:ℝ) ^ (-10:ℤ) = 1 / 1024 := by norm_num [zpow_neg]
  rw [h10] at ht
  have htb : |t| ≤ A / u * (1 + 1 / 1024) := by
    have := abs_le_of_close ht; rw [hX] at this; linarith
  have h120 : |t| ≤ (2:ℝ) ^ (120:ℤ) := by
    have hX2 : |(x i c).val / rho eps (x i)| ≤ Fintype.card κ := div_rho_le heps (x i) c
    have hc : (Fintype.card κ : ℝ) ≤ 2 ^ 16 := hn.real
    have h4 := abs_le_of_close ht
    have e : (2:ℝ) ^ (120:ℤ) = 2 ^ 120 := by norm_num
    have h5 := abs_nonneg ((x i c).val / rho eps (x i))
    rw [e]; nlinarith
  have e1 := hrt.err h120
  have e2 := abs_le_of_close e1
  have h3 : A / u ≤ A * (4096 / 4095) := by
    rw [div_le_iff₀ hupos]; nlinarith
  have h4 : |t| ≤ A * (4096 / 4095) * (1 + 1 / 1024) := by
    have := mul_le_mul_of_nonneg_right h3 (show (0:ℝ) ≤ 1 + 1 / 1024 by norm_num)
    linarith
  have ht0 := abs_nonneg t
  calc |(K.rms x i c).val| ≤ |t| + (|t| / 256 + (2:ℝ) ^ (-134:ℤ)) := e2
    _ ≤ A * (1 + 1 / 128) + (2:ℝ) ^ (-134:ℤ) := by linarith

/-! ### exact sums -/

/-- products that are whole numbers whose sizes add up to at most 2^24: the rounding of their exact sum -/
theorem gate_exact (hK : K.Ok3 eps base m0 Tmax Pmax Ws Ns) {T : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] (w : ι → κ → B16)
    (x : Fin T → κ → B16) (p : Fin T) (i : ι) (hsh : Sh2 Ws ι κ) (hw : ∀ c, (w i c).fin) (hx : ∀ c, (x p c).fin) (z : κ → ℤ)
    (hz : ∀ c, (w i c).val * (x p c).val = z c) (hnrm : ∀ c, z c = 0 ∨ (Nrm (w i c) ∧ Nrm (x p c)))
    (hsz : ∑ c, |z c| ≤ 2 ^ 24) : IsRound ((∑ c, z c : ℤ) : ℝ) (K.lin w x p i) := by
  have hs : ∑ c, |(w i c).val * (x p c).val| = ((∑ c, |z c| : ℤ) : ℝ) := by
    push_cast; exact Finset.sum_congr rfl fun c _ => by rw [hz c]
  have hs2 : ((∑ c, |z c| : ℤ) : ℝ) ≤ 2 ^ 24 := by exact_mod_cast hsz
  have e24 : (2:ℝ) ^ (24:ℤ) * (2:ℝ) ^ (0:ℤ) = 2 ^ 24 := by norm_num
  have e120 : (2:ℝ) ^ (120:ℤ) = 2 ^ 120 := by norm_num
  have h := hK.lin_exact24 w x p i hsh hw hx 0 (by norm_num)
    (fun c => by
      rcases hnrm c with h | h
      · left; rw [hz c, h]; simp
      · right; exact h)
    (fun c => ⟨z c, by rw [hz c]; simp⟩)
    (by rw [hs, e24]; exact hs2)
    (by rw [hs, e120]; linarith)
  have e : ∑ c, (w i c).val * (x p c).val = ((∑ c, z c : ℤ) : ℝ) := by
    push_cast; exact Finset.sum_congr rfl fun c _ => hz c
  rwa [e] at h

/-- whole multiples of one power of two whose sizes add up to at most 2^24 units, with a representable sum: exact -/
theorem lin_exact_val (hK : K.Ok3 eps base m0 Tmax Pmax Ws Ns) {T : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
    (w : ι → κ → B16) (x : Fin T → κ → B16) (p : Fin T) (i : ι) (hsh : Sh2 Ws ι κ) (hw : ∀ c, (w i c).fin)
    (hx : ∀ c, (x p c).fin) (e : ℤ) (he : -126 ≤ e) (he2 : e ≤ 90) (z : κ → ℤ)
    (hz : ∀ c, (w i c).val * (x p c).val = z c * (2:ℝ) ^ e) (hnrm : ∀ c, z c = 0 ∨ (Nrm (w i c) ∧ Nrm (x p c)))
    (hsz : ∑ c, |z c| ≤ 2 ^ 24) (hrep : |∑ c, z c| ≤ 256) :
    (K.lin w x p i).fin ∧ (K.lin w x p i).val = ((∑ c, z c : ℤ) : ℝ) * (2:ℝ) ^ e := by
  have hp : (0:ℝ) < (2:ℝ) ^ e := by positivity
  have hs : ∑ c, |(w i c).val * (x p c).val| = ((∑ c, |z c| : ℤ) : ℝ) * (2:ℝ) ^ e := by
    push_cast; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun c _ => ?_
    rw [hz c, abs_mul, abs_of_pos hp]
  have hs2 : ((∑ c, |z c| : ℤ) : ℝ) ≤ 2 ^ 24 := by exact_mod_cast hsz
  have h3 : ∑ c, |(w i c).val * (x p c).val| ≤ (2:ℝ) ^ (24:ℤ) * (2:ℝ) ^ e := by
    rw [hs]; have := mul_le_mul_of_nonneg_right hs2 hp.le; norm_num at this ⊢; linarith
  have h4 : (2:ℝ) ^ (24:ℤ) * (2:ℝ) ^ e ≤ (2:ℝ) ^ (120:ℤ) := by
    rw [← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have h := hK.lin_exact24 w x p i hsh hw hx e he
    (fun c => by
      rcases hnrm c with h | h
      · left; rw [hz c, h]; simp
      · right; exact h)
    (fun c => ⟨z c, hz c⟩) h3 (h3.trans h4)
  have h6 : ∑ c, (w i c).val * (x p c).val = ((∑ c, z c : ℤ) : ℝ) * (2:ℝ) ^ e := by
    push_cast; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun c _ => hz c
  rw [h6] at h
  exact ⟨h.fin, h.of_int _ e hrep (by omega) (by omega) rfl⟩

/-- the signed mantissa of a bf16 number with exponent field at least 1 -/
def mantZ (b : B16) : ℤ := if b.neg then -((128 + b.fr : ℕ) : ℤ) else ((128 + b.fr : ℕ) : ℤ)

theorem abs_mantZ (b : B16) : |mantZ b| ≤ 255 := by
  have hfr := b.fr_lt
  unfold mantZ
  split_ifs
  · rw [abs_neg, abs_of_nonneg (by positivity)]; push_cast; omega
  · rw [abs_of_nonneg (by positivity)]; push_cast; omega

/-- the value of a bf16 number with exponent field at least 1, as mantissa times a power of two -/
theorem val_mant (b : B16) (h1 : 1 ≤ b.ex) : b.val = (mantZ b : ℝ) * (2:ℝ) ^ ((b.ex : ℤ) - 134) := by
  have hm : (b.mag : ℝ) = (128 + (b.fr : ℝ)) * (2:ℝ) ^ ((b.ex : ℤ) - 1) := by
    unfold B16.mag
    rw [if_neg (by omega)]
    push_cast
    rw [show ((b.ex : ℤ) - 1) = ((b.ex - 1 : ℕ) : ℤ) by omega, zpow_natCast]
  unfold B16.val B16.ival mantZ
  have e : (2:ℝ) ^ ((b.ex : ℤ) - 134) = (2:ℝ) ^ ((b.ex : ℤ) - 1) * (2:ℝ) ^ (-133:ℤ) := by
    rw [← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]; congr 1; ring
  split_ifs with hn
  · push_cast; rw [hm, e]; ring
  · push_cast; rw [hm, e]; ring

/-- a sum with one non-zero product, which is a normal bf16 number b (exponent field at least 8): exactly b -/
theorem lin_single (hK : K.Ok3 eps base m0 Tmax Pmax Ws Ns) {T : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (w : ι → κ → B16) (x : Fin T → κ → B16) (p : Fin T) (i : ι) (hsh : Sh2 Ws ι κ) (hw : ∀ c, (w i c).fin)
    (hx : ∀ c, (x p c).fin) (j0 : κ) (hz : ∀ c, c ≠ j0 → (w i c).val * (x p c).val = 0) {b : B16} (hb : b.fin)
    (hb8 : 8 ≤ b.ex) (hb200 : b.ex ≤ 200) (hprod : (w i j0).val * (x p j0).val = b.val) (hnrm : Nrm (w i j0) ∧ Nrm (x p j0)) :
    (K.lin w x p i).fin ∧ (K.lin w x p i).val = b.val := by
  have hex := b.ex_lt
  have hb255 : b.ex ≠ 255 := hb
  obtain ⟨zb, hv, hzb1⟩ : ∃ zb : ℤ, b.val = (zb : ℝ) * (2:ℝ) ^ ((b.ex : ℤ) - 134) ∧ |zb| ≤ 255 :=
    ⟨mantZ b, val_mant b (by omega), abs_mantZ b⟩
  have e1 : -126 ≤ (b.ex : ℤ) - 134 := by omega
  have hp : (0:ℝ) < (2:ℝ) ^ ((b.ex : ℤ) - 134) := by positivity
  have hzc : ∀ c, (w i c).val * (x p c).val = ((if c = j0 then zb else 0 : ℤ) : ℝ) * (2:ℝ) ^ ((b.ex : ℤ) - 134) := by
    intro c
    by_cases h : c = j0
    · rw [h, hprod, if_pos rfl, hv]
    · rw [hz c h, if_neg h]; simp
  have hsabs : ∑ c, |(if c = j0 then zb else 0 : ℤ)| = |zb| := by
    rw [Finset.sum_eq_single j0 (fun c _ hc => by simp [hc]) (by simp)]
    simp
  have hs : ∑ c, |(w i c).val * (x p c).val| = (|zb| : ℝ) * (2:ℝ) ^ ((b.ex : ℤ) - 134) := by
    have : ∑ c, |(w i c).val * (x p c).val| =
        ((∑ c, |(if c = j0 then zb else 0 : ℤ)| : ℤ) : ℝ) * (2:ℝ) ^ ((b.ex : ℤ) - 134) := by
      push_cast; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun c _ => ?_
      rw [hzc c, abs_mul, abs_of_pos hp]; push_cast; rfl
    rw [this, hsabs]; push_cast; ring
  have hzR : (|zb| : ℝ) ≤ 255 := by exact_mod_cast hzb1
  have h3 : ∑ c, |(w i c).val * (x p c).val| ≤ (2:ℝ) ^ (24:ℤ) * (2:ℝ) ^ ((b.ex : ℤ) - 134) := by
    rw [hs]; apply mul_le_mul_of_nonneg_right _ hp.le; norm_num; linarith
  have h4 : (2:ℝ) ^ (24:ℤ) * (2:ℝ) ^ ((b.ex : ℤ) - 134) ≤ (2:ℝ) ^ (120:ℤ) := by
    rw [← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]; exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have h := hK.lin_exact24 w x p i hsh hw hx ((b.ex : ℤ) - 134) e1
    (fun c => by
      by_cases h : c = j0
      · right; rw [h]; exact hnrm
      · left; exact hz c h)
    (fun c => ⟨if c = j0 then zb else 0, hzc c⟩) h3 (h3.trans h4)
  have h6 : ∑ c, (w i c).val * (x p c).val = b.val := by
    rw [Finset.sum_eq_single j0 (fun c _ hc => hz c hc) (by simp)]; exact hprod
  rw [h6] at h
  exact ⟨h.fin, h.exact hb rfl⟩

/-! ### hidden units -/

/-- gate exactly 128 n (1 <= n <= 256), up exactly 2^-7: the hidden value is n -/
theorem hidden_on (hK : K.Ok3 eps base m0 Tmax Pmax Ws Ns) {d H G m F T : ℕ} {L : Layer d H G m F}
    (hsg : Sh2 Ws (Fin F) (Fin d)) (b : Fin T → Fin d → B16) (p : Fin T) (j : Fin F) (hgf : ∀ c, (L.g j c).fin)
    (huf : ∀ c, (L.u j c).fin) (hbf : ∀ c, (b p c).fin) (z : Fin d → ℤ) (hz : ∀ c, (L.g j c).val * (b p c).val = z c)
    (hnrm : ∀ c, z c = 0 ∨ (Nrm (L.g j c) ∧ Nrm (b p c))) (hsz : ∑ c, |z c| ≤ 2 ^ 24) (n : ℤ) (hn1 : 1 ≤ n) (hn2 : n ≤ 256)
    (hS : ∑ c, z c = 128 * n) (zu : Fin d → ℤ) (hzu : ∀ c, (L.u j c).val * (b p c).val = zu c * (2:ℝ) ^ (-7:ℤ))
    (hnu : ∀ c, zu c = 0 ∨ (Nrm (L.u j c) ∧ Nrm (b p c))) (hsu : ∑ c, zu c = 1) (hsu2 : ∑ c, |zu c| ≤ 2 ^ 24) :
    (K.hidden L b p j).fin ∧ (K.hidden L b p j).val = n := by
  -- the gate
  have hg := gate_exact hK L.g b p j hsg hgf hbf z hz hnrm hsz
  rw [hS] at hg
  have hgv : (K.lin L.g b p j).val = (n : ℝ) * (2:ℝ) ^ (7:ℤ) := hg.of_int n 7 (by rw [abs_le]; omega) (by norm_num) (by norm_num)
    (by push_cast; rw [show (2:ℝ) ^ (7:ℤ) = 128 by norm_num]; ring)
  have h128 : (128:ℝ) ≤ (K.lin L.g b p j).val := by
    rw [hgv]; have : (1:ℝ) ≤ n := by exact_mod_cast hn1
    norm_num; linarith
  have hs := hK.silu_pos (fun i : Fin T × Fin F => K.lin L.g b i.1 i.2) (p, j) hg.fin h128
  -- the up factor
  have hu := lin_exact_val hK L.u b p j hsg huf hbf (-7) (by norm_num) (by norm_num) zu hzu hnu hsu2 (by rw [hsu]; norm_num)
  rw [hsu] at hu
  -- the product
  have hprod : (K.silu (fun i : Fin T × Fin F => K.lin L.g b i.1 i.2) (p, j)).val *
      (K.lin L.u b p j).val = (n : ℝ) * (2:ℝ) ^ (0:ℤ) := by
    rw [hs.2]; show (K.lin L.g b p j).val * (K.lin L.u b p j).val = _
    rw [hgv, hu.2]
    push_cast
    rw [show (2:ℝ) ^ (7:ℤ) = 128 by norm_num, show (2:ℝ) ^ (-7:ℤ) = 1 / 128 by norm_num [zpow_neg],
      show (2:ℝ) ^ (0:ℤ) = 1 by norm_num]
    ring
  have hm := hK.mul_ok (K.silu (fun i : Fin T × Fin F => K.lin L.g b i.1 i.2)) (fun i : Fin T × Fin F => K.lin L.u b i.1 i.2)
    (p, j) hs.1 hu.1 (by
      show |(K.silu (fun i : Fin T × Fin F => K.lin L.g b i.1 i.2) (p, j)).val * (K.lin L.u b p j).val| ≤ _
      rw [hprod]
      have : |(n:ℝ)| ≤ 256 := by exact_mod_cast (show |n| ≤ 256 by rw [abs_le]; omega)
      norm_num; linarith)
  have hm' : IsRound ((K.silu (fun i : Fin T × Fin F => K.lin L.g b i.1 i.2) (p, j)).val * (K.lin L.u b p j).val)
      (K.hidden L b p j) := hm
  rw [hprod] at hm'
  refine ⟨hm'.fin, ?_⟩
  rw [hm'.of_int n 0 (by rw [abs_le]; omega) (by norm_num) (by norm_num) rfl]; simp

/-- gate exactly 0 or at most -128, up finite: the hidden value is 0 -/
theorem hidden_off (hK : K.Ok2 eps m0 Tmax Ws Ns) {d H G m F T : ℕ} {L : Layer d H G m F} (b : Fin T → Fin d → B16)
    (p : Fin T) (j : Fin F) (hg : (K.lin L.g b p j).fin) (hg0 : (K.lin L.g b p j).val = 0 ∨ (K.lin L.g b p j).val ≤ -128)
    (hu : (K.lin L.u b p j).fin) : (K.hidden L b p j).fin ∧ (K.hidden L b p j).val = 0 := by
  have hs : (K.silu (fun i : Fin T × Fin F => K.lin L.g b i.1 i.2) (p, j)).fin ∧
      (K.silu (fun i : Fin T × Fin F => K.lin L.g b i.1 i.2) (p, j)).val = 0 := by
    rcases hg0 with h | h
    · exact hK.silu_zero (fun i : Fin T × Fin F => K.lin L.g b i.1 i.2) (p, j) hg h
    · exact hK.silu_neg (fun i : Fin T × Fin F => K.lin L.g b i.1 i.2) (p, j) hg h
  have hm := hK.mul_ok (K.silu (fun i : Fin T × Fin F => K.lin L.g b i.1 i.2)) (fun i : Fin T × Fin F => K.lin L.u b i.1 i.2)
    (p, j) hs.1 hu (by rw [hs.2, zero_mul, abs_zero]; positivity)
  have hm' : IsRound ((K.silu (fun i : Fin T × Fin F => K.lin L.g b i.1 i.2) (p, j)).val * (K.lin L.u b p j).val)
      (K.hidden L b p j) := hm
  rw [hs.2, zero_mul] at hm'
  exact ⟨hm'.fin, hm'.zero⟩

/-- the rounding of an exact sum that is 0 or at most -128 is 0 or at most -128 -/
theorem round_off {S : ℝ} {r : B16} (h : IsRound S r) (hS : S = 0 ∨ S ≤ -128) : r.fin ∧ (r.val = 0 ∨ r.val ≤ -128) := by
  refine ⟨h.fin, ?_⟩
  rcases hS with h0 | h0
  · left; rw [h0] at h; exact h.zero
  · right
    obtain ⟨b, hb1, hb2⟩ := exists_val (-128) 0 (by norm_num) (by norm_num) (by norm_num)
    have hb3 : b.val = -128 := by rw [hb2]; norm_num
    have := h.le hb1 (by rw [hb3]; exact h0)
    rwa [hb3] at this

/-! ### the robust bound and 24-bit accumulation -/

/-- a sum whose exact value is far below -128 is rounded to at most -128, whatever the order of the additions (contract v2) -/
theorem lin_le_of_bound (hK : K.Ok2 eps m0 Tmax Ws Ns) {T : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] (w : ι → κ → B16)
    (x : Fin T → κ → B16) (p : Fin T) (i : ι) (hsh : Sh2 Ws ι κ) (hw : ∀ c, (w i c).fin) (hx : ∀ c, (x p c).fin)
    {S A : ℝ} (hS : ∑ c, (w i c).val * (x p c).val ≤ S) (hA : ∑ c, |(w i c).val * (x p c).val| ≤ A) (hA2 : A ≤ 2 ^ 100)
    {s : ℤ} (hs : 0 ≤ s) (hsz : ∑ c, (|(w i c).val| + |(x p c).val|) ≤ (2:ℝ) ^ s)
    (hfin : S + A / 256 + (2:ℝ) ^ (s - 125) ≤ -128) : (K.lin w x p i).fin ∧ (K.lin w x p i).val ≤ -128 := by
  obtain ⟨t, hr, ht⟩ := lin_err2 hK w x p i hsh hw hx (hA.trans hA2) hs hsz
  have h8 : (2:ℝ) ^ (-8:ℤ) = 1 / 256 := by norm_num [zpow_neg]
  rw [h8] at ht
  have h1 := (abs_le.mp ht).2
  have hS0 : 0 ≤ ∑ c, |(w i c).val * (x p c).val| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have ht2 : t ≤ -128 := by linarith
  obtain ⟨b, hb1, hb2⟩ := exists_val (-128) 0 (by norm_num) (by norm_num) (by norm_num)
  have hb3 : b.val = -128 := by rw [hb2]; norm_num
  have := hr.le hb1 (by rw [hb3]; exact ht2)
  rw [hb3] at this
  exact ⟨hr.fin, this⟩

/-- 24-bit accumulation (contract v3, `lin_fp32`): an exact sum close enough to a non-zero bf16 number b is returned as b -/
theorem lin_snap24 (hK : K.Ok3 eps base m0 Tmax Pmax Ws Ns) {T : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] (w : ι → κ → B16)
    (x : Fin T → κ → B16) (p : Fin T) (i : ι) (hsh : Sh2 Ws ι κ) (hcard : Fintype.card κ ≤ 4096) (hw : ∀ c, (w i c).fin)
    (hx : ∀ c, (x p c).fin) (hA120 : ∑ c, |(w i c).val * (x p c).val| ≤ (2:ℝ) ^ (120:ℤ)) {b : B16} (hb : b.fin)
    (hb0 : b.val ≠ 0) {N A Z R : ℝ} (hN : (nnz (fun c => (w i c).val * (x p c).val) : ℝ) ≤ N)
    (hA : ∑ c, |(w i c).val * (x p c).val| ≤ A) (hZ : ∑ c, (|(w i c).val| + |(x p c).val|) ≤ Z)
    (hR : |∑ c, (w i c).val * (x p c).val - b.val| ≤ R)
    (herr : N * ((2:ℝ) ^ (-23:ℤ) * A + (2:ℝ) ^ (-123:ℤ)) + (2:ℝ) ^ (-126:ℤ) * Z + R ≤ |b.val| / 1024) :
    K.lin w x p i = b := by
  obtain ⟨t, ht, hr⟩ := hK.lin_fp32 w x p i hsh hcard hw hx hA120
  apply hr.snap hb hb0
  have h0 : (0:ℝ) ≤ (2:ℝ) ^ (-23:ℤ) * ∑ c, |(w i c).val * (x p c).val| + (2:ℝ) ^ (-123:ℤ) := by positivity
  have h1 : (nnz (fun c => (w i c).val * (x p c).val) : ℝ) * ((2:ℝ) ^ (-23:ℤ) * ∑ c, |(w i c).val * (x p c).val| +
      (2:ℝ) ^ (-123:ℤ)) ≤ N * ((2:ℝ) ^ (-23:ℤ) * A + (2:ℝ) ^ (-123:ℤ)) := by
    have hN0 : (0:ℝ) ≤ N := le_trans (by positivity) hN
    apply mul_le_mul hN _ h0 hN0
    have : (2:ℝ) ^ (-23:ℤ) * ∑ c, |(w i c).val * (x p c).val| ≤ (2:ℝ) ^ (-23:ℤ) * A :=
      mul_le_mul_of_nonneg_left hA (by positivity)
    linarith
  have h2 : (2:ℝ) ^ (-126:ℤ) * ∑ c, (|(w i c).val| + |(x p c).val|) ≤ (2:ℝ) ^ (-126:ℤ) * Z :=
    mul_le_mul_of_nonneg_left hZ (by positivity)
  have h3 : |t - ∑ c, (w i c).val * (x p c).val| ≤ N * ((2:ℝ) ^ (-23:ℤ) * A + (2:ℝ) ^ (-123:ℤ)) + (2:ℝ) ^ (-126:ℤ) * Z :=
    ht.trans (add_le_add h1 h2)
  calc |t - b.val| ≤ |t - ∑ c, (w i c).val * (x p c).val| + |∑ c, (w i c).val * (x p c).val - b.val| := abs_sub_le _ _ _
    _ ≤ (N * ((2:ℝ) ^ (-23:ℤ) * A + (2:ℝ) ^ (-123:ℤ)) + (2:ℝ) ^ (-126:ℤ) * Z) + R := add_le_add h3 hR
    _ ≤ |b.val| / 1024 := herr

/-! ### residual additions -/

/-- adding a value v to a finite entry a whose exact sum is the finite bf16 number b gives b -/
theorem res_exact (hK : K.Ok2 eps m0 Tmax Ws Ns) {T d : ℕ} (x y : Fin T → Fin d → B16) (p : Fin T) (c : Fin d)
    (hx : (x p c).fin) (hy : (y p c).fin) {b : B16} (hb : b.fin) (hsum : (x p c).val + (y p c).val = b.val)
    (h120 : |b.val| ≤ (2:ℝ) ^ (120:ℤ)) : (K.res x y p c).fin ∧ (K.res x y p c).val = b.val := by
  have h := hK.add_ok (fun i : Fin T × Fin d => x i.1 i.2) (fun i => y i.1 i.2) (p, c) hx hy (by
    show |(x p c).val + (y p c).val| ≤ _; rw [hsum]; exact h120)
  have h' : IsRound ((x p c).val + (y p c).val) (K.res x y p c) := h
  rw [hsum] at h'
  exact ⟨h'.fin, h'.exact hb rfl⟩

/-- adding something below the last bits of a non-zero entry gives the entry back, bit for bit -/
theorem res_absorb (hK : K.Ok2 eps m0 Tmax Ws Ns) {T d : ℕ} (x y : Fin T → Fin d → B16) (p : Fin T) (c : Fin d)
    (hx : (x p c).fin) (hy : (y p c).fin) (hx0 : (x p c).val ≠ 0) (hsmall : |(y p c).val| ≤ |(x p c).val| / 1024)
    (h120 : |(x p c).val| ≤ 2 ^ 100) : K.res x y p c = x p c := by
  have h := hK.add_ok (fun i : Fin T × Fin d => x i.1 i.2) (fun i => y i.1 i.2) (p, c) hx hy (by
    show |(x p c).val + (y p c).val| ≤ _
    have e : (2:ℝ) ^ (120:ℤ) = 2 ^ 120 := by norm_num
    rw [e]; refine (abs_add_le _ _).trans ?_
    have := abs_nonneg (x p c).val; nlinarith)
  have h' : IsRound ((x p c).val + (y p c).val) (K.res x y p c) := h
  exact h'.absorb hx rfl hx0 hsmall

/-- plus zero plus a zero value is plus zero -/
theorem res_pz (hK : K.Ok2 eps m0 Tmax Ws Ns) {T d : ℕ} (x y : Fin T → Fin d → B16) (p : Fin T) (c : Fin d)
    (hx : x p c = 0#16) (hy : (y p c).fin) (hy0 : (y p c).val = 0) : K.res x y p c = 0#16 :=
  hK.add_pz (fun i : Fin T × Fin d => x i.1 i.2) (fun i => y i.1 i.2) (p, c) hx hy hy0

end M3
