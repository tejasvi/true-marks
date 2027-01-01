/-
TM.Look.OrdKeys: the keys of layer 11 at an ordinary row (`OrdKeys` of TM.Look.P11Facts).
* `norm_near_const2`: the QK-norm of a vector whose entries lie within gamma |V| of one negative number V: every normalised
  entry is within 21/10 gamma + 1/200 (+ 2^-134) of -1 (a tighter form of TM.Look.norm_near_const);
* the key rows of layer 11 (groups 0-3): 2^6 v40 plus a rest of at most 16 in size (data facts checked by the kernel);
* `ordKeys`: at a row with PlainRow and the v40 margin K40, the common term 2^6 v40 . xhat is at most -64 K40 (about -702,000),
  every raw key entry lies within 1/160 of it (the rest, 24-bit accumulation and the last rounding), and the QK-normed
  entries lie within 1/50 of -1.
-/
import TM.Look.P11Facts
import TM.Look.L11Entry
import TM.Look.Keys

set_option maxRecDepth 100000

open scoped BigOperators
open NetSem NetSem2 B16

namespace TM.Look.L11

open Cert TM.Parse

section near

variable {K : Kernel} {eps : ℝ} {m0 Tmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}

/-- **the norm of a near-constant vector** (tighter): entries within gamma |V| of a negative V (gamma ≤ 1/100,
eps ≤ (gamma V)^2) are normalised with the weights 1 to entries within 21/10 gamma + 1/200 + 2^-134 of -1 -/
theorem norm_near_const2 (hK : K.Ok2 eps m0 Tmax Ws Ns) (heps : 0 < eps) {I κ : Type} [Fintype κ] [Nonempty κ]
    (w : κ → B16) (hw : ∀ c, (w c).fin ∧ (w c).val = 1) (y : I → κ → B16) (i : I) (hy : ∀ c, (y i c).fin)
    (hyb : ∀ c, |(y i c).val| ≤ (2:ℝ) ^ (56:ℤ)) (hn : Sz2 Ns (Fintype.card κ)) {V γ : ℝ} (hV : V < 0) (hγ : 0 ≤ γ)
    (hγ1 : γ ≤ 1 / 100) (hclose : ∀ c, |(y i c).val - V| ≤ γ * |V|) (heV : eps ≤ (γ * V) ^ 2) (c : κ) :
    |(K.norm w y i c).val + 1| ≤ 21 / 10 * γ + 1 / 200 + (2:ℝ) ^ (-134:ℤ) := by
  obtain ⟨_, _, h3⟩ := norm_one2 hK heps w y i c (hw c) hy hyb hn
  set ρ := rho eps (y i) with hρ
  have hρpos : 0 < ρ := rho_pos heps (y i)
  have hsq : ρ ^ 2 = (∑ c, (y i c).val ^ 2) / Fintype.card κ + eps := rho_sq heps (y i)
  have hcard : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  have habsV : |V| = -V := abs_of_neg hV
  have hlo : ∀ c, (1 + γ) * V ≤ (y i c).val := fun c => by
    have := (abs_le.mp (hclose c)).1; rw [habsV] at this; linarith
  have hhi : ∀ c, (y i c).val ≤ (1 - γ) * V := fun c => by
    have := (abs_le.mp (hclose c)).2; rw [habsV] at this; linarith
  have hsq_lo : ∀ c, (1 - γ) ^ 2 * V ^ 2 ≤ (y i c).val ^ 2 := fun c => by
    have a := hlo c; have b := hhi c
    have hb' : (y i c).val - (1 - γ) * V ≤ 0 := by linarith
    have hb'' : (y i c).val + (1 - γ) * V ≤ 0 := by nlinarith
    nlinarith [mul_nonneg_of_nonpos_of_nonpos hb' hb'']
  have hsq_hi : ∀ c, (y i c).val ^ 2 ≤ (1 + γ) ^ 2 * V ^ 2 := fun c => by
    have a := hlo c; have b := hhi c
    have ha' : 0 ≤ (y i c).val - (1 + γ) * V := by linarith
    have ha'' : (y i c).val + (1 + γ) * V ≤ 0 := by nlinarith
    nlinarith [mul_nonpos_of_nonneg_of_nonpos ha' ha'']
  have hmean_lo : (1 - γ) ^ 2 * V ^ 2 ≤ (∑ c, (y i c).val ^ 2) / Fintype.card κ := by
    rw [le_div_iff₀ hcard]
    have := Finset.sum_le_sum (fun c (_ : c ∈ Finset.univ) => hsq_lo c)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    linarith
  have hmean_hi : (∑ c, (y i c).val ^ 2) / Fintype.card κ ≤ (1 + γ) ^ 2 * V ^ 2 := by
    rw [div_le_iff₀ hcard]
    have := Finset.sum_le_sum (fun c (_ : c ∈ Finset.univ) => hsq_hi c)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    linarith
  have hVne : V ≠ 0 := hV.ne
  have h1γ : 1 - γ ≠ 0 := by linarith
  have h2γ : 1 + γ + γ ^ 2 ≠ 0 := by nlinarith
  have hρlo : (1 - γ) * (-V) ≤ ρ := by
    have h : ((1 - γ) * (-V)) ^ 2 ≤ ρ ^ 2 := by rw [hsq]; nlinarith
    have hpos : 0 ≤ (1 - γ) * (-V) := by nlinarith
    exact (pow_le_pow_iff_left₀ hpos hρpos.le two_ne_zero).1 h
  have hρhi : ρ ≤ (1 + γ + γ ^ 2) * (-V) := by
    have h : ρ ^ 2 ≤ ((1 + γ + γ ^ 2) * (-V)) ^ 2 := by
      rw [hsq]
      have h1 : eps ≤ γ ^ 2 * V ^ 2 := by nlinarith
      have h2 : (1 + γ) ^ 2 * V ^ 2 + γ ^ 2 * V ^ 2 ≤ ((1 + γ + γ ^ 2) * (-V)) ^ 2 := by
        have : 0 ≤ (γ ^ 2 + 2 * γ ^ 3 + γ ^ 4) * V ^ 2 := by positivity
        nlinarith
      linarith
    have hpos : 0 ≤ (1 + γ + γ ^ 2) * (-V) := by nlinarith
    exact (pow_le_pow_iff_left₀ hρpos.le hpos two_ne_zero).1 h
  have hx1 : |(y i c).val / ρ + 1| ≤ 2 * γ + 3 * γ ^ 2 := by
    have hρ1 : 0 < (1 - γ) * (-V) := by nlinarith
    rw [abs_le]
    constructor
    · have h1 : (1 + γ) * V / ρ ≤ (y i c).val / ρ := div_le_div_of_nonneg_right (hlo c) hρpos.le
      have h2 : (1 + γ) * V / ((1 - γ) * (-V)) ≤ (1 + γ) * V / ρ := by
        rw [div_le_div_iff₀ hρ1 hρpos]
        have hneg : (1 + γ) * V ≤ 0 := by nlinarith
        nlinarith
      have h3 : (1 + γ) * V / ((1 - γ) * (-V)) = -((1 + γ) / (1 - γ)) := by
        rw [neg_div', div_eq_div_iff (mul_ne_zero h1γ (neg_ne_zero.2 hVne)) h1γ]
        ring
      have h4 : (1 + γ) / (1 - γ) ≤ 1 + 2 * γ + 3 * γ ^ 2 := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      linarith
    · have h1 : (y i c).val / ρ ≤ (1 - γ) * V / ρ := div_le_div_of_nonneg_right (hhi c) hρpos.le
      have hpos2 : 0 < (1 + γ + γ ^ 2) * (-V) := by nlinarith
      have h2 : (1 - γ) * V / ρ ≤ (1 - γ) * V / ((1 + γ + γ ^ 2) * (-V)) := by
        rw [div_le_div_iff₀ hρpos hpos2]
        have hneg : (1 - γ) * V ≤ 0 := by nlinarith
        nlinarith
      have h3 : (1 - γ) * V / ((1 + γ + γ ^ 2) * (-V)) = -((1 - γ) / (1 + γ + γ ^ 2)) := by
        rw [neg_div', div_eq_div_iff (mul_ne_zero h2γ (neg_ne_zero.2 hVne)) h2γ]
        ring
      have h4 : 1 - 2 * γ - 3 * γ ^ 2 ≤ (1 - γ) / (1 + γ + γ ^ 2) := by
        rw [le_div_iff₀ (by nlinarith)]
        nlinarith [sq_nonneg γ, mul_nonneg hγ (sq_nonneg γ)]
      linarith
  have habs : |(y i c).val / ρ| ≤ 1 + 2 * γ + 3 * γ ^ 2 := by
    have := abs_le.mp hx1
    rw [abs_le]; constructor <;> linarith
  have hstore : |(K.norm w y i c).val - (y i c).val / ρ| ≤ (1 + 2 * γ + 3 * γ ^ 2) / 200 + (2:ℝ) ^ (-134:ℤ) := by
    calc |(K.norm w y i c).val - (y i c).val / ρ| ≤ |(y i c).val / ρ| / 200 + (2:ℝ) ^ (-134:ℤ) := h3
      _ ≤ (1 + 2 * γ + 3 * γ ^ 2) / 200 + (2:ℝ) ^ (-134:ℤ) := by
        have := div_le_div_of_nonneg_right habs (by norm_num : (0:ℝ) ≤ 200)
        linarith
  have hsum : |(K.norm w y i c).val + 1| ≤
      |(K.norm w y i c).val - (y i c).val / ρ| + |(y i c).val / ρ + 1| := by
    have := abs_add_le ((K.norm w y i c).val - (y i c).val / ρ) ((y i c).val / ρ + 1)
    rwa [show (K.norm w y i c).val - (y i c).val / ρ + ((y i c).val / ρ + 1) = (K.norm w y i c).val + 1 by ring]
      at this
  have hγ2 : 3 * γ ^ 2 + (2 * γ + 3 * γ ^ 2) / 200 ≤ γ / 10 := by nlinarith
  linarith


end near

/-! ## The key rows of groups 0-3 -/

section rows

/-- the rest of key row r at column c (0 on the columns of v40) -/
noncomputable def ke (r : ℕ) (c : Fin dq) : ℝ :=
  if fld TM.Look.vq40 c.val % 32768 = 0 then (bv (restAt (kSpec r) c.val)).val else 0

/-- the veto part 2^6 v40 of the key rows is a bf16 number at every column -/
theorem k_enc : (List.range 2560).all (fun c => encOk (vInt TM.Look.vq40 c) 6) = true := by decide +kernel

theorem kSpec_fin (r : ℕ) : ((kSpec r).all fun e => finB e.2) = true := by
  unfold kSpec
  split_ifs <;> simp only [List.all_cons, List.all_nil, Bool.and_true] <;> decide

theorem kSpec_len (r : ℕ) : (kSpec r).length ≤ 1 := by
  unfold kSpec; split_ifs <;> simp

/-- the rest of a key row is at most the size of the entry 16 (bits 16768), in units of 2^-300 -/
theorem restSum_kSpec (r : ℕ) : restSum (kSpec r) ≤ magU 16768 := by
  unfold kSpec
  split_ifs <;> simp only [restSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] <;>
    decide +kernel

theorem bv_16 : (bv 16768).val = 16 := by
  unfold bv B16.val B16.ival B16.mag B16.ex B16.fr B16.neg
  norm_num [BitVec.toNat_ofNat]

theorem ke_le (r : ℕ) (c : Fin dq) : |ke r c| ≤ |(bv (restAt (kSpec r) c.val)).val| := by
  unfold ke; split_ifs
  · exact le_rfl
  · rw [abs_zero]; exact abs_nonneg _

theorem restSum_real (r : ℕ) : (restSum (kSpec r) : ℝ) ≤ (magU 16768 : ℝ) := Nat.cast_le.mpr (restSum_kSpec r)

theorem magU16 : (magU 16768 : ℝ) * (2:ℝ) ^ (-300:ℤ) = 16 := by
  rw [← abs_val_bv 16768, bv_16]; norm_num

theorem ke_sum1 (r : ℕ) : ∑ c, |ke r c| ≤ ∑ c : Fin dq, |(bv (restAt (kSpec r) c.val)).val| :=
  Finset.sum_le_sum fun c _ => ke_le r c

theorem ke_sum2 (r : ℕ) : ∑ c : Fin dq, |(bv (restAt (kSpec r) c.val)).val| ≤ (restSum (kSpec r) : ℝ) * (2:ℝ) ^ (-300:ℤ) :=
  sum_restAt_le (kSpec r) dq Finset.univ

theorem ke_sum3 (r : ℕ) : (restSum (kSpec r) : ℝ) * (2:ℝ) ^ (-300:ℤ) ≤ 16 := by
  have h := mul_le_mul_of_nonneg_right (restSum_real r) (by positivity : (0:ℝ) ≤ (2:ℝ) ^ (-300:ℤ))
  linarith [magU16]

theorem ke_sum (r : ℕ) : ∑ c, |ke r c| ≤ 16 := (ke_sum1 r).trans ((ke_sum2 r).trans (ke_sum3 r))

/-- **the key rows of groups 0-3**: entry c is 2^6 v40_c plus the rest (0 on the columns of v40), a finite bf16 number -/
theorem key_val (g : Fin Gq) (d : HD mq) (hg : g.val < 4) (c : Fin dq) :
    (A11.k (g, d) c).fin ∧ (A11.k (g, d) c).val = 64 * veto40 c + ke (flatQ (g, d)) c := by
  have hr : flatQ (g, d) < 512 := by
    show g.val * (2 * 64) + d.1.val * 64 + d.2.val < 512
    have h1 : d.1.val < 2 := d.1.isLt
    have h2 : d.2.val < 64 := d.2.isLt
    omega
  show (bentry B.k TM.Look.vq40 (flatQ (g, d)) c.val).fin ∧
    (bentry B.k TM.Look.vq40 (flatQ (g, d)) c.val).val = 64 * veto40 c + ke (flatQ (g, d)) c
  unfold bentry ke
  rw [k_entry _ _ hr, ← TM.Look.V40.vecV_vq40 c]
  by_cases h0 : fld TM.Look.vq40 c.val % 32768 = 0
  · simp only [if_pos h0]
    have hvv : vecV TM.Look.vq40 dq c = 0 := by
      show vdec (fld TM.Look.vq40 c.val) = 0
      unfold vdec; rw [h0]; simp
    rw [hvv, mul_zero, zero_add]
    exact ⟨restAt_fin (kSpec_fin _) _, rfl⟩
  · simp only [if_neg h0, add_zero]
    have he := List.all_eq_true.mp k_enc c.val (List.mem_range.mpr c.isLt)
    obtain ⟨hfin, hval⟩ := encode_val (vInt TM.Look.vq40 c.val) 6 he
    rw [encB_eq_bv] at hfin hval
    refine ⟨hfin, ?_⟩
    rw [hval]
    show _ = 64 * vdec (fld TM.Look.vq40 c.val)
    rw [vdec_eq_vInt, show (2:ℝ) ^ (6:ℤ) = 64 by norm_num]
    ring

/-- off the columns of v40 and the column of the rest, a key entry is 0 -/
theorem key_zero (g : Fin Gq) (d : HD mq) (hg : g.val < 4) (c : Fin dq) (h1 : c.val ∉ Q4.v40Cols)
    (h2 : restAt (kSpec (flatQ (g, d))) c.val = 0) : (A11.k (g, d) c).val = 0 := by
  rw [(key_val g d hg c).2]
  have hf : fld TM.Look.vq40 c.val = 0 := by rw [TM.Look.V40.fld_vq40 c.val c.isLt, if_neg h1]
  have hv : veto40 c = 0 := by unfold veto40; rw [if_neg h1]
  unfold ke
  simp [hf, h2, hv, bv_zero, NetSem2.val_zero16]

theorem nnz_le_supp {κ : Type} [Fintype κ] (f : κ → ℝ) (S : Finset κ) (h : ∀ c, c ∉ S → f c = 0) : nnz f ≤ S.card := by
  classical
  unfold nnz
  apply Finset.card_le_card
  intro c hc
  by_contra hcS
  exact (Finset.mem_filter.mp hc).2 (h c hcS)

theorem card_v40 : (Finset.univ.filter fun c : Fin dq => c.val ∈ Q4.v40Cols).card ≤ 40 := by
  have h1 : (Finset.univ.filter fun c : Fin dq => c.val ∈ Q4.v40Cols).card ≤ Q4.v40Cols.toFinset.card := by
    apply Finset.card_le_card_of_injOn (fun c : Fin dq => c.val)
    · intro c hc
      have hc' : c.val ∈ Q4.v40Cols := by simpa using hc
      simpa using hc'
    · intro a _ b _ h
      exact Fin.ext h
  have h2 : Q4.v40Cols.toFinset.card ≤ Q4.v40Cols.length := List.toFinset_card_le _
  have h3 : Q4.v40Cols.length = 40 := by decide
  omega

theorem restAt_ne_zero_eq {l : List (ℕ × ℕ)} (hl : l.length ≤ 1) {a b : ℕ} (ha : restAt l a ≠ 0)
    (hb : restAt l b ≠ 0) : a = b := by
  match l, hl with
  | [], _ => simp [restAt] at ha
  | [e], _ =>
    simp only [restAt] at ha hb
    split_ifs at ha hb with h1 h2
    all_goals omega
  | _ :: _ :: _, h => simp at h

theorem card_rest (r : ℕ) : (Finset.univ.filter fun c : Fin dq => restAt (kSpec r) c.val ≠ 0).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  exact Fin.ext (restAt_ne_zero_eq (kSpec_len r) ha hb)

/-- **at most 41 nonzero products** in a key entry: the 40 columns of v40 and the one column of the rest -/
theorem nnz_key (g : Fin Gq) (d : HD mq) (hg : g.val < 4) (x : Fin dq → ℝ) :
    nnz (fun c => (A11.k (g, d) c).val * x c) ≤ 41 := by
  refine (nnz_le_supp _ ((Finset.univ.filter fun c : Fin dq => c.val ∈ Q4.v40Cols) ∪
    (Finset.univ.filter fun c : Fin dq => restAt (kSpec (flatQ (g, d))) c.val ≠ 0)) ?_).trans ?_
  · intro c hc
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or, ne_eq, not_not] at hc
    rw [key_zero g d hg c hc.1 hc.2, zero_mul]
  · have h1 := card_v40
    have h2 := card_rest (flatQ (g, d))
    exact (Finset.card_union_le _ _).trans (by omega)

theorem vsum_chk : decide (vSum TM.Look.vq40 12 ≤ 16777216) = true := by decide +kernel

/-- the sizes of v40 add up to at most 2^24 -/
theorem veto40_L1 : ∑ c : Fin dq, |veto40 c| ≤ 16777216 := by
  have h := sum_abs_vInt_le TM.Look.vq40 12 dq (by decide)
  have h2 : (vSum TM.Look.vq40 12 : ℝ) ≤ 16777216 := by exact_mod_cast (of_decide_eq_true vsum_chk)
  have e : ∀ c : Fin dq, veto40 c = (vInt TM.Look.vq40 c : ℝ) := fun c => by
    rw [← TM.Look.V40.vecV_vq40]
    show vdec (fld TM.Look.vq40 c.val) = _
    rw [vdec_eq_vInt]
  simp only [e]
  linarith

end rows

/-! ## The common term and the raw keys -/

section raw

variable {K : Kernel}

/-- the veto margin carried to the normalised row: with x within |u|/200 + tau of u, the common term stays below -K0 and its
size sum stays within 201/200 of the margin's -/
theorem veto_core {ι : Type} [Fintype ι] (v u x : ι → ℝ) {K0 τ L : ℝ} (hτ : 0 ≤ τ)
    (hm : ∑ c, v c * u c + (∑ c, |v c * u c|) / 100 ≤ -K0)
    (hx : ∀ c, |x c - u c| ≤ |u c| / 200 + τ) (hL : ∑ c, |v c| ≤ L) :
    ∑ c, v c * x c ≤ -K0 - (∑ c, |v c * u c|) / 200 + τ * L ∧
    ∑ c, |v c * x c| ≤ 201 / 200 * ∑ c, |v c * u c| + τ * L := by
  have hdiff : ∀ c, |v c * x c - v c * u c| ≤ |v c * u c| / 200 + τ * |v c| := fun c => by
    have e1 : v c * x c - v c * u c = v c * (x c - u c) := by ring
    rw [e1, abs_mul, abs_mul]
    have := mul_le_mul_of_nonneg_left (hx c) (abs_nonneg (v c))
    linarith
  have hs1 : ∑ c, v c * x c - ∑ c, v c * u c ≤ (∑ c, |v c * u c|) / 200 + τ * ∑ c, |v c| := by
    rw [← Finset.sum_sub_distrib, Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun c _ => (le_abs_self _).trans (hdiff c)
  have hs2 : ∑ c, |v c * x c| ≤ ∑ c, |v c * u c| + ((∑ c, |v c * u c|) / 200 + τ * ∑ c, |v c|) := by
    rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun c _ => ?_
    have h1 := abs_sub_abs_le_abs_sub (v c * x c) (v c * u c)
    linarith [hdiff c]
  have hτL : τ * ∑ c, |v c| ≤ τ * L := mul_le_mul_of_nonneg_left hL hτ
  constructor <;> linarith

/-- **the normalised ordinary row** (layer 11's norm, weight 1): finite, at most 52 in size, the common term v40 . xhat at most
-10972 (from the margin K40 = 10972.7), and the size sum of v40 . xhat at most 201 times its size plus 1 -/
theorem ord_norm_facts (hK : KR3 K) {T : ℕ} (y : Fin T → Fin dq → B16) (j : Fin T) (hP : PlainRow (y j))
    (hV : VetoMargin veto40 K40 (y j)) :
    (∀ c, (K.norm A11.n1 y j c).fin) ∧ (∀ c, |(K.norm A11.n1 y j c).val| ≤ 52) ∧
    ∑ c, veto40 c * (K.norm A11.n1 y j c).val ≤ -10972 ∧
    ∑ c, |veto40 c * (K.norm A11.n1 y j c).val| ≤ 201 * (-∑ c, veto40 c * (K.norm A11.n1 y j c).val) + 1 := by
  have heps : (0:ℝ) < 1 / 1000000 := by norm_num
  have hyf : ∀ c, (y j c).fin := hP.fin
  have hyb : ∀ c, |(y j c).val| ≤ (2:ℝ) ^ (56:ℤ) := fun c => (hP.size c).trans (by norm_num)
  set ρ := rho (1 / 1000000) (y j) with hρ
  have hρpos : 0 < ρ := rho_pos heps (y j)
  have hx1 : ∀ c, (K.norm A11.n1 y j c).fin ∧
      |(K.norm A11.n1 y j c).val - (y j c).val / ρ| ≤ |(y j c).val / ρ| / 200 + (2:ℝ) ^ (-134:ℤ) := fun c => by
    obtain ⟨h1, -, h3⟩ := norm_one2 hK.toOk2 heps A11.n1 y j c Cert.bv_one hyf hyb sz_d
    exact ⟨h1, h3⟩
  have hs51 : Real.sqrt (Fintype.card (Fin dq)) ≤ 51 := by
    rw [Fintype.card_fin]
    calc Real.sqrt (dq : ℝ) ≤ Real.sqrt (51 ^ 2) := Real.sqrt_le_sqrt (by norm_num [dq])
      _ = 51 := Real.sqrt_sq (by norm_num)
  have hu : ∀ c, |(y j c).val / ρ| ≤ 51 := fun c => (abs_div_rho_le_sqrt heps (y j) c).trans hs51
  have hτ : (2:ℝ) ^ (-134:ℤ) ≤ 1 / 10 ^ 40 := by norm_num
  have hτ0 : (0:ℝ) ≤ (2:ℝ) ^ (-134:ℤ) := by positivity
  have hxb : ∀ c, |(K.norm A11.n1 y j c).val| ≤ 52 := fun c => by
    have h1 := (hx1 c).2
    have h2 := hu c
    have h3 := abs_sub_abs_le_abs_sub (K.norm A11.n1 y j c).val ((y j c).val / ρ)
    linarith
  have hm : ∑ c, veto40 c * ((y j c).val / ρ) + (∑ c, |veto40 c * ((y j c).val / ρ)|) / 100 ≤ -K40 := by
    have e1 : ∑ c, veto40 c * ((y j c).val / ρ) = (∑ c, veto40 c * (y j c).val) / ρ := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun c _ => by ring
    have e2 : ∑ c, |veto40 c * ((y j c).val / ρ)| = (∑ c, |veto40 c * (y j c).val|) / ρ := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun c _ => by rw [← mul_div_assoc, abs_div, abs_of_pos hρpos]
    have e3 : (∑ c, veto40 c * (y j c).val) / ρ + (∑ c, |veto40 c * (y j c).val|) / ρ / 100 =
        ((∑ c, veto40 c * (y j c).val) + (∑ c, |veto40 c * (y j c).val|) / 100) / ρ := by ring
    rw [e1, e2, e3, div_le_iff₀ hρpos]
    exact hV
  obtain ⟨hc1, hc2⟩ := veto_core veto40 (fun c => (y j c).val / ρ) (fun c => (K.norm A11.n1 y j c).val) hτ0 hm
    (fun c => (hx1 c).2) veto40_L1
  beta_reduce at hc1 hc2
  have hK40 : K40 = 109727 / 10 := rfl
  have hB : 0 ≤ ∑ c, |veto40 c * ((y j c).val / ρ)| := Finset.sum_nonneg fun c _ => abs_nonneg _
  refine ⟨fun c => (hx1 c).1, hxb, ?_, ?_⟩
  · linarith
  · linarith

/-- **the raw keys** of groups 0-3 at a normalised ordinary row: each within 1/160 of the common term 2^6 v40 . xhat (the
rest: at most 16 * 52; the 24-bit accumulation of at most 41 products; the last rounding) -/
theorem raw_key (hK : KR3 K) {T : ℕ} (xs : Fin T → Fin dq → B16) (j : Fin T) (hxf : ∀ c, (xs j c).fin)
    (hxb : ∀ c, |(xs j c).val| ≤ 52) (hP1 : ∑ c, veto40 c * (xs j c).val ≤ -10972)
    (hQ1 : ∑ c, |veto40 c * (xs j c).val| ≤ 201 * (-∑ c, veto40 c * (xs j c).val) + 1)
    (g : Fin Gq) (hg : g.val < 4) (d : HD mq) :
    (K.lin A11.k xs j (g, d)).fin ∧ |(K.lin A11.k xs j (g, d)).val| ≤ (2:ℝ) ^ (56:ℤ) ∧
      |(K.lin A11.k xs j (g, d)).val - 64 * ∑ c, veto40 c * (xs j c).val| ≤
        1 / 160 * |64 * ∑ c, veto40 c * (xs j c).val| := by
  set P := ∑ c, veto40 c * (xs j c).val with hPdef
  set Q := ∑ c, |veto40 c * (xs j c).val| with hQdef
  have hkv := key_val g d hg
  set E := ∑ c, ke (flatQ (g, d)) c * (xs j c).val with hEdef
  have hE : |E| ≤ 832 := by
    calc |E| ≤ ∑ c, |ke (flatQ (g, d)) c * (xs j c).val| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ c, |ke (flatQ (g, d)) c| * 52 := Finset.sum_le_sum fun c _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hxb c) (abs_nonneg _)
      _ = (∑ c, |ke (flatQ (g, d)) c|) * 52 := by rw [Finset.sum_mul]
      _ ≤ 16 * 52 := mul_le_mul_of_nonneg_right (ke_sum _) (by norm_num)
      _ = 832 := by norm_num
  have hS : ∑ c, (A11.k (g, d) c).val * (xs j c).val = 64 * P + E := by
    rw [hPdef, hEdef, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [(hkv c).2]; ring
  have hSabs : ∑ c, |(A11.k (g, d) c).val * (xs j c).val| ≤ 64 * Q + 832 := by
    have h1 : ∀ c, |(A11.k (g, d) c).val * (xs j c).val| ≤
        64 * |veto40 c * (xs j c).val| + |ke (flatQ (g, d)) c| * 52 := fun c => by
      have e : (A11.k (g, d) c).val * (xs j c).val =
          64 * (veto40 c * (xs j c).val) + ke (flatQ (g, d)) c * (xs j c).val := by
        rw [(hkv c).2]; ring
      rw [e]
      have h2 := abs_add_le (64 * (veto40 c * (xs j c).val)) (ke (flatQ (g, d)) c * (xs j c).val)
      have h3 : |64 * (veto40 c * (xs j c).val)| = 64 * |veto40 c * (xs j c).val| := by
        rw [abs_mul]; norm_num
      have h4 : |ke (flatQ (g, d)) c * (xs j c).val| ≤ |ke (flatQ (g, d)) c| * 52 := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hxb c) (abs_nonneg _)
      linarith
    calc ∑ c, |(A11.k (g, d) c).val * (xs j c).val|
        ≤ ∑ c, (64 * |veto40 c * (xs j c).val| + |ke (flatQ (g, d)) c| * 52) := Finset.sum_le_sum fun c _ => h1 c
      _ = 64 * Q + (∑ c, |ke (flatQ (g, d)) c|) * 52 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      _ ≤ 64 * Q + 16 * 52 := by have := ke_sum (flatQ (g, d)); linarith
      _ = 64 * Q + 832 := by norm_num
  have hQabs : Q ≤ 872415232 := by
    calc Q = ∑ c, |veto40 c * (xs j c).val| := rfl
      _ ≤ ∑ c, |veto40 c| * 52 := Finset.sum_le_sum fun c _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hxb c) (abs_nonneg _)
      _ = (∑ c, |veto40 c|) * 52 := by rw [Finset.sum_mul]
      _ ≤ 16777216 * 52 := mul_le_mul_of_nonneg_right veto40_L1 (by norm_num)
      _ = 872415232 := by norm_num
  -- (no sum over a constant or over v40 alone may stand in a linarith call: the kernel-size sums blow up)
  have hW : ∑ c, (|(A11.k (g, d) c).val| + |(xs j c).val|) ≤ 1073874960 := by
    have hw1 : ∀ c, |(A11.k (g, d) c).val| ≤ 64 * |veto40 c| + |ke (flatQ (g, d)) c| := fun c => by
      rw [(hkv c).2]
      have h2 := abs_add_le (64 * veto40 c) (ke (flatQ (g, d)) c)
      have h3 : |64 * veto40 c| = 64 * |veto40 c| := by rw [abs_mul]; norm_num
      linarith
    have hwsum : ∑ c, |(A11.k (g, d) c).val| ≤ 64 * 16777216 + 16 :=
      calc ∑ c, |(A11.k (g, d) c).val| ≤ ∑ c, (64 * |veto40 c| + |ke (flatQ (g, d)) c|) :=
            Finset.sum_le_sum fun c _ => hw1 c
        _ = 64 * ∑ c, |veto40 c| + ∑ c, |ke (flatQ (g, d)) c| := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ ≤ 64 * 16777216 + 16 :=
            add_le_add (mul_le_mul_of_nonneg_left veto40_L1 (by norm_num)) (ke_sum (flatQ (g, d)))
    have hx52 : ∑ c, |(xs j c).val| ≤ 133120 := by
      have h := Finset.sum_le_card_nsmul Finset.univ (fun c => |(xs j c).val|) 52 (fun c _ => hxb c)
      rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
      have e : ((dq : ℕ) : ℝ) * 52 = 133120 := by norm_num
      rw [e] at h
      exact h
    rw [Finset.sum_add_distrib]
    linarith
  have hsh : Sh2 (shapes Vq dq Hq Gq mq Fq) (Fin Gq × HD mq) (Fin dq) :=
    ⟨by simp [dq], by simp [shapes, Fintype.card_prod, HD, Vq, dq, Hq, Gq, mq, Fq]⟩
  have h120 : ∑ c, |(A11.k (g, d) c).val * (xs j c).val| ≤ (2:ℝ) ^ (120:ℤ) := by
    have : (64:ℝ) * 872415232 + 832 ≤ (2:ℝ) ^ (120:ℤ) := by norm_num
    linarith
  obtain ⟨t, ht, hround⟩ := hK.lin_fp32 A11.k xs j (g, d) hsh (by simp [dq]) (fun c => (hkv c).1) hxf h120
  have hnnz : (nnz (fun c => (A11.k (g, d) c).val * (xs j c).val) : ℝ) ≤ 41 := by
    have h := nnz_key g d hg (fun c => (xs j c).val)
    exact_mod_cast h
  have hb0 : (0:ℝ) ≤ (2:ℝ) ^ (-23:ℤ) * ∑ c, |(A11.k (g, d) c).val * (xs j c).val| + (2:ℝ) ^ (-123:ℤ) := by
    positivity
  have h1 := mul_le_mul_of_nonneg_right hnnz hb0
  have h2 := mul_le_mul_of_nonneg_left hW (by positivity : (0:ℝ) ≤ (2:ℝ) ^ (-126:ℤ))
  have h3 := mul_le_mul_of_nonneg_left hSabs (by positivity : (0:ℝ) ≤ (2:ℝ) ^ (-23:ℤ))
  have e23 : (2:ℝ) ^ (-23:ℤ) = 1 / 8388608 := by norm_num
  have e123 : (2:ℝ) ^ (-123:ℤ) ≤ 1 / 10 ^ 37 := by norm_num
  have e126 : (2:ℝ) ^ (-126:ℤ) * 1073874960 ≤ 1 / 10 ^ 28 := by norm_num
  have hD : |t - (64 * P + E)| ≤ 41 / 8388608 * (64 * Q + 832) + 1 / 10 ^ 20 := by
    rw [← hS]
    refine ht.trans ?_
    rw [e23] at h1 h3 ⊢
    linarith
  have hP0 : |P| ≤ Q := Finset.abs_sum_le_sum_abs _ _
  have hPneg : P < 0 := by linarith
  have habsP : |P| = -P := abs_of_neg hPneg
  have hPQ : -P ≤ Q := by rw [← habsP]; exact hP0
  have ht1 : |t| ≤ 64 * (-P) + 832 + (41 / 8388608 * (64 * Q + 832) + 1 / 10 ^ 20) := by
    have h4 : |t| ≤ |t - (64 * P + E)| + |64 * P + E| := by
      have := abs_add_le (t - (64 * P + E)) (64 * P + E)
      rwa [sub_add_cancel] at this
    have h5 : |64 * P + E| ≤ 64 * |P| + |E| := by
      have := abs_add_le (64 * P) E
      rwa [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 64)] at this
    rw [habsP] at h5
    linarith
  have ht120 : |t| ≤ (2:ℝ) ^ (120:ℤ) := by
    have : (64:ℝ) * 872415232 + 832 + (41 / 8388608 * (64 * 872415232 + 832) + 1 / 10 ^ 20) ≤ (2:ℝ) ^ (120:ℤ) := by
      norm_num
    linarith
  have herr := hround.err ht120
  have hτ : (2:ℝ) ^ (-134:ℤ) ≤ 1 / 10 ^ 40 := by norm_num
  have hτ0 : (0:ℝ) ≤ (2:ℝ) ^ (-134:ℤ) := by positivity
  have hr56 : |(K.lin A11.k xs j (g, d)).val| ≤ (2:ℝ) ^ (56:ℤ) := by
    have h6 : |(K.lin A11.k xs j (g, d)).val| ≤ |(K.lin A11.k xs j (g, d)).val - t| + |t| := by
      have := abs_add_le ((K.lin A11.k xs j (g, d)).val - t) t
      rwa [sub_add_cancel] at this
    have h56 : (2:ℝ) ^ (56:ℤ) = 72057594037927936 := by norm_num
    rw [h56]
    linarith
  refine ⟨hround.fin, hr56, ?_⟩
  rw [abs_of_neg (by linarith : 64 * P < 0)]
  rw [abs_le] at herr hD hE ⊢
  obtain ⟨hr1, hr2⟩ := herr
  obtain ⟨hD1, hD2⟩ := hD
  obtain ⟨hE1, hE2⟩ := hE
  constructor <;> linarith

/-- **(a) OrdKeys**: at a row with PlainRow and the v40 margin K40, every QK-normed key entry of groups 0-3 is within 1/50
of -1 -/
theorem ordKeys : OrdKeys := by
  intro K hK T y j hP hV g hg d
  obtain ⟨hxf, hxb, hP1, hQ1⟩ := ord_norm_facts hK y j hP hV
  have hraw := fun d' => raw_key hK (K.norm A11.n1 y) j hxf hxb hP1 hQ1 g hg d'
  have heps : (0:ℝ) < 1 / 1000000 := by norm_num
  have hm0 : Sz2 (normLens dq mq) 128 := by unfold Sz2 normLens; decide
  have hcardHD : Fintype.card (HD mq) = 128 := by simp [HD, mq]
  have hm : Sz2 (normLens dq mq) (Fintype.card (HD mq)) := by rw [hcardHD]; exact hm0
  haveI : Nonempty (HD mq) := ⟨((0 : Fin 2), (0 : Fin 64))⟩
  have kn_chk : (List.range 128).all (fun i => B.kn.getD i 0 == 16256) = true := by decide +kernel
  have hkn : ∀ f : HD mq, (A11.kn f).fin ∧ (A11.kn f).val = 1 := fun f => by
    have hf : flatF f < 128 := by
      show f.1.val * 64 + f.2.val < 128
      have h1 : f.1.val < 2 := f.1.isLt
      have h2 : f.2.val < 64 := f.2.isLt
      omega
    have h := List.all_eq_true.mp kn_chk (flatF f) (List.mem_range.mpr hf)
    simp only [beq_iff_eq] at h
    have e : A11.kn f = bv 16256 := by
      show bv (B.kn.getD (flatF f) 0) = bv 16256
      rw [h]
    rw [e]; exact Cert.bv_one
  set P := ∑ c, veto40 c * (K.norm A11.n1 y j c).val with hPdef
  have hVneg : 64 * P < 0 := by linarith
  have hykf : ∀ d', (K.lin A11.k (K.norm A11.n1 y) j (g, d')).fin := fun d' => (hraw d').1
  have hykb : ∀ d', |(K.lin A11.k (K.norm A11.n1 y) j (g, d')).val| ≤ (2:ℝ) ^ (56:ℤ) := fun d' => (hraw d').2.1
  have hclose : ∀ d', |(K.lin A11.k (K.norm A11.n1 y) j (g, d')).val - 64 * P| ≤ 1 / 160 * |64 * P| :=
    fun d' => (hraw d').2.2
  have heV : (1:ℝ) / 1000000 ≤ (1 / 160 * (64 * P)) ^ 2 := by
    have ha : 1 / 160 * (64 * P) ≤ -1 := by linarith
    nlinarith [mul_self_nonneg (1 / 160 * (64 * P) + 1)]
  have hn := norm_near_const2 hK.toOk2 heps A11.kn hkn
    (fun (i : Fin Gq × Fin T) d => K.lin A11.k (K.norm A11.n1 y) i.2 (i.1, d)) (g, j) hykf hykb hm hVneg
    (by norm_num) (by norm_num) hclose heV d
  have hf := (norm_one2 hK.toOk2 heps A11.kn
    (fun (i : Fin Gq × Fin T) d => K.lin A11.k (K.norm A11.n1 y) i.2 (i.1, d)) (g, j) d (hkn d) hykf hykb hm).1
  refine ⟨hf, ?_⟩
  have : (21:ℝ) / 10 * (1 / 160) + 1 / 200 + (2:ℝ) ^ (-134:ℤ) ≤ 1 / 50 := by norm_num
  exact hn.trans this

end raw

end TM.Look.L11
