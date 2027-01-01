/-
TM.Look.L11Lead: the levels of layer 11's look-up heads at a MARK, as score bounds by the kind of the position (a/lookup/
DESIGN_LOOKUP.md section 5, the "rotation lemma" column), from the key pairs of each kind and the certified cosine sums of
TM.Look.Levels.  Queries: a named slot (370 times the code signs on the 22 content pairs, 486 on the 5 indicator pairs) or an
empty slot (916 on the indicator pairs).  Keys, as sum and difference of the two halves of each pair:
* MARK: indicator pairs 143/20 +- 1/20, difference at most 1/20; every other pair at most 2^-14;
* record of the name n': content pairs 341/100 t_b +- 3/100 (t_b the code sign of n'), difference at most 3/100; every other
  pair at most 2^-14;
* YES or GIVEN without a record: content and indicator pairs at most 2^-14, the rest at most 1/32;
* ordinary token: -2 +- 1/25, difference at most 1/25.
-/
import TM.Look.L11Score
import TM.Look.Levels
import TM.Look.P11Codes

set_option maxRecDepth 100000

open scoped BigOperators
open NetSem NetSem2 B16

namespace TM.Look.L11

open Cert TM.Parse

/-! ## 1. Sums over the 64 pairs by class -/

theorem sum4 (a b c e : ℝ) :
    ∑ i : Fin mq, (if 42 ≤ i.val then a else if 37 ≤ i.val then b else if i.val = 0 then c else e) =
      22 * a + 5 * b + c + 36 * e := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if 42 ≤ i then a else if 37 ≤ i then b else if i = 0 then c else e) 64]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
  ring

/-- a sum over the 64 pairs that vanishes below 37: the indicator pairs and the content pairs -/
theorem sum_split (F : Fin mq → ℝ) (h0 : ∀ i : Fin mq, i.val < 37 → F i = 0) :
    ∑ i : Fin mq, F i = ∑ k : Fin 5, F ⟨37 + k.val, by show 37 + k.val < 64; omega⟩ +
      ∑ b : Fin 22, F ⟨42 + b.val, by show 42 + b.val < 64; omega⟩ := by
  set G : ℕ → ℝ := fun i => if h : i < 64 then F ⟨i, by show i < 64; exact h⟩ else 0 with hG
  have e1 : ∑ i : Fin mq, F i = ∑ i ∈ Finset.range 64, G i := by
    rw [← Fin.sum_univ_eq_sum_range G 64]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : i.val < 64 := i.isLt
    simp only [hG, dif_pos hi]
  have e2 : ∑ k : Fin 5, F ⟨37 + k.val, by show 37 + k.val < 64; omega⟩ = ∑ k ∈ Finset.range 5, G (37 + k) := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => G (37 + k)) 5]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : 37 + k.val < 64 := by omega
    simp only [hG, dif_pos hk]
  have e3 : ∑ b : Fin 22, F ⟨42 + b.val, by show 42 + b.val < 64; omega⟩ = ∑ b ∈ Finset.range 22, G (42 + b) := by
    rw [← Fin.sum_univ_eq_sum_range (fun b => G (42 + b)) 22]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hb : 42 + b.val < 64 := by omega
    simp only [hG, dif_pos hb]
  rw [e1, e2, e3, Finset.range_eq_Ico,
    ← Finset.sum_Ico_consecutive _ (show 0 ≤ 37 by omega) (show 37 ≤ 64 by omega),
    ← Finset.sum_Ico_consecutive _ (show 37 ≤ 42 by omega) (show 42 ≤ 64 by omega)]
  have z : ∑ i ∈ Finset.Ico 0 37, G i = 0 := Finset.sum_eq_zero fun i hi => by
    have hi' : i < 37 := (Finset.mem_Ico.mp hi).2
    simp only [hG, dif_pos (show i < 64 by omega)]
    exact h0 ⟨i, by show i < 64; omega⟩ hi'
  rw [z, zero_add, Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range]

/-! ## 2. Queries and key kinds as pair parameters -/

/-- the query pairs of a named slot (the value of each half) -/
noncomputable def qvN (n : Nm) (i : Fin mq) : ℝ :=
  if 42 ≤ i.val then 370 * sgnB (codeBitN n (i.val - 42)) else if 37 ≤ i.val then 486 else 0

/-- the query pairs of an empty slot -/
noncomputable def qvE (i : Fin mq) : ℝ := if 42 ≤ i.val then 0 else if 37 ≤ i.val then 916 else 0

theorem abs_sgnB (b : Bool) : |sgnB b| = 1 := by unfold sgnB; split_ifs <;> norm_num

theorem abs_qvN (n : Nm) (i : Fin mq) :
    |qvN n i| = if 42 ≤ i.val then 370 else if 37 ≤ i.val then 486 else if i.val = 0 then 0 else 0 := by
  unfold qvN; split_ifs <;> simp [abs_mul, abs_sgnB]

theorem abs_qvE (i : Fin mq) :
    |qvE i| = if 42 ≤ i.val then 0 else if 37 ≤ i.val then 916 else if i.val = 0 then 0 else 0 := by
  unfold qvE; split_ifs <;> norm_num

/-- MARK keys -/
noncomputable def mM (i : Fin mq) : ℝ := if 42 ≤ i.val then 0 else if 37 ≤ i.val then 143 / 20 else 0
noncomputable def rM (i : Fin mq) : ℝ :=
  if 42 ≤ i.val then (2:ℝ) ^ (-14:ℤ) else if 37 ≤ i.val then 1 / 20 else (2:ℝ) ^ (-14:ℤ)

/-- record keys of the name n' -/
noncomputable def mR (n' : Nm) (i : Fin mq) : ℝ := if 42 ≤ i.val then 341 / 100 * sgnB (codeBitN n' (i.val - 42)) else 0
noncomputable def rR (i : Fin mq) : ℝ := if 42 ≤ i.val then 3 / 100 else (2:ℝ) ^ (-14:ℤ)

/-- keys of a YES or GIVEN without a record -/
noncomputable def rY (i : Fin mq) : ℝ := if 37 ≤ i.val then (2:ℝ) ^ (-14:ℤ) else 1 / 32

/-! ## 3. Profile plus rotation error, from the pair parameters -/

/-- the total of the profile's spread and the rotation error, per pair: query size qa, key centre size ma, spread r (sum and
difference) -/
noncomputable def totTerm (qa ma r : ℝ) : ℝ :=
  qa * (r + r) + ((3 / 128 * (3 / 2 * qa) + 2 * (2:ℝ) ^ (-130:ℤ)) * ((1 + 3 / 128) * (3 / 4 * (ma + r + r)) +
    2 * (2:ℝ) ^ (-130:ℤ)) + 3 / 2 * qa * (3 / 128 * (3 / 4 * (ma + r + r)) + 2 * (2:ℝ) ^ (-130:ℤ)))

/-- **profile plus error**: within sum_i totTerm of sum q_i m_i cos(n theta_i) -/
theorem prof_err (qv : Fin mq → ℝ) (Kk : Fin mq → ℂ) (m r : Fin mq → ℝ) (n : ℝ)
    (hs : ∀ i, |(Kk i).re + (Kk i).im - m i| ≤ r i) (hd : ∀ i, |(Kk i).re - (Kk i).im| ≤ r i) :
    |profile 1000000 (fun i => (qv i : ℂ) * ⟨1, 1⟩) Kk n - ∑ i, qv i * m i * Real.cos (n * theta 1000000 mq i)| +
      errP (fun i => (qv i : ℂ) * ⟨1, 1⟩) Kk ≤ ∑ i, totTerm |qv i| |m i| (r i) := by
  have h1 := profile_bound 1000000 qv Kk m r r n hs hd
  have h2 := errP_bound qv Kk m r r hs hd
  unfold totTerm
  rw [Finset.sum_add_distrib]
  exact add_le_add h1 h2

/-- the size of the products from the pair parameters -/
theorem size_err (qv : Fin mq → ℝ) (Kk : Fin mq → ℂ) (m r : Fin mq → ℝ)
    (hs : ∀ i, |(Kk i).re + (Kk i).im - m i| ≤ r i) (hd : ∀ i, |(Kk i).re - (Kk i).im| ≤ r i) :
    sizeP (fun i => (qv i : ℂ) * ⟨1, 1⟩) Kk ≤
      ∑ i, ((1 + 3 / 128) * (3 / 2 * |qv i|) + 2 * (2:ℝ) ^ (-130:ℤ)) *
        ((1 + 3 / 128) * (3 / 4 * (|m i| + r i + r i)) + 2 * (2:ℝ) ^ (-130:ℤ)) :=
  sizeP_bound qv Kk m r r hs hd

/-- a total in class form -/
theorem tot_class (qa ma r : Fin mq → ℝ) (A B C E : ℝ × ℝ × ℝ)
    (hq : ∀ i, qa i = if 42 ≤ i.val then A.1 else if 37 ≤ i.val then B.1 else if i.val = 0 then C.1 else E.1)
    (hm : ∀ i, ma i = if 42 ≤ i.val then A.2.1 else if 37 ≤ i.val then B.2.1 else if i.val = 0 then C.2.1 else E.2.1)
    (hr : ∀ i, r i = if 42 ≤ i.val then A.2.2 else if 37 ≤ i.val then B.2.2 else if i.val = 0 then C.2.2 else E.2.2) :
    ∑ i, totTerm (qa i) (ma i) (r i) =
      22 * totTerm A.1 A.2.1 A.2.2 + 5 * totTerm B.1 B.2.1 B.2.2 + totTerm C.1 C.2.1 C.2.2 + 36 * totTerm E.1 E.2.1 E.2.2 := by
  rw [← sum4]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hq i, hm i, hr i]
  split_ifs <;> rfl

/-! ## 4. The main terms as cosine sums -/

theorem cos_I (d : ℕ) (k : Fin 5) :
    Real.cos ((d : ℝ) * theta 1000000 mq ⟨37 + k.val, by show 37 + k.val < 64; omega⟩) = Ic d k := by
  unfold Ic thQ; norm_num

theorem cos_C (d : ℕ) (b : Fin 22) :
    Real.cos ((d : ℝ) * theta 1000000 mq ⟨42 + b.val, by show 42 + b.val < 64; omega⟩) = Cc d b := by
  unfold Cc thQ; norm_num

/-- named query against MARK keys -/
theorem main_NM (n : Nm) (d : ℕ) :
    ∑ i, qvN n i * mM i * Real.cos ((d : ℝ) * theta 1000000 mq i) = 486 * (143 / 20) * ∑ k : Fin 5, Ic d k := by
  rw [sum_split _ (fun i hi => by unfold mM; rw [if_neg (by omega), if_neg (by omega)]; ring)]
  have e1 : ∀ k : Fin 5, qvN n ⟨37 + k.val, by show 37 + k.val < 64; omega⟩ * mM ⟨37 + k.val, by show 37 + k.val < 64; omega⟩ *
      Real.cos ((d : ℝ) * theta 1000000 mq ⟨37 + k.val, by show 37 + k.val < 64; omega⟩) = 486 * (143 / 20) * Ic d k := by
    intro k
    have hk := k.isLt
    rw [cos_I]
    unfold qvN mM
    simp only [show ¬ 42 ≤ 37 + k.val by omega, show 37 ≤ 37 + k.val by omega, if_false, if_true]
  have e2 : ∀ b : Fin 22, qvN n ⟨42 + b.val, by show 42 + b.val < 64; omega⟩ * mM ⟨42 + b.val, by show 42 + b.val < 64; omega⟩ *
      Real.cos ((d : ℝ) * theta 1000000 mq ⟨42 + b.val, by show 42 + b.val < 64; omega⟩) = 0 := by
    intro b
    unfold mM
    simp only [show 42 ≤ 42 + b.val by omega, if_true, mul_zero, zero_mul]
  rw [Finset.sum_congr rfl fun k _ => e1 k, Finset.sum_congr rfl fun b _ => e2 b, Finset.sum_const_zero, add_zero,
    Finset.mul_sum]

/-- named query against record keys of the name n' -/
theorem main_NR (n n' : Nm) (d : ℕ) :
    ∑ i, qvN n i * mR n' i * Real.cos ((d : ℝ) * theta 1000000 mq i) =
      370 * (341 / 100) * ∑ b : Fin 22, sgnB (codeBitN n b.val) * sgnB (codeBitN n' b.val) * Cc d b := by
  rw [sum_split _ (fun i hi => by unfold mR; rw [if_neg (by omega)]; ring)]
  have e1 : ∀ k : Fin 5, qvN n ⟨37 + k.val, by show 37 + k.val < 64; omega⟩ * mR n' ⟨37 + k.val, by show 37 + k.val < 64; omega⟩ *
      Real.cos ((d : ℝ) * theta 1000000 mq ⟨37 + k.val, by show 37 + k.val < 64; omega⟩) = 0 := by
    intro k
    have hk := k.isLt
    unfold mR
    simp only [show ¬ 42 ≤ 37 + k.val by omega, if_false, mul_zero, zero_mul]
  have e2 : ∀ b : Fin 22, qvN n ⟨42 + b.val, by show 42 + b.val < 64; omega⟩ * mR n' ⟨42 + b.val, by show 42 + b.val < 64; omega⟩ *
      Real.cos ((d : ℝ) * theta 1000000 mq ⟨42 + b.val, by show 42 + b.val < 64; omega⟩) =
        370 * (341 / 100) * (sgnB (codeBitN n b.val) * sgnB (codeBitN n' b.val) * Cc d b) := by
    intro b
    rw [cos_C]
    unfold qvN mR
    simp only [show 42 ≤ 42 + b.val by omega, if_true, show 42 + b.val - 42 = b.val by omega]
    ring
  rw [Finset.sum_congr rfl fun k _ => e1 k, Finset.sum_congr rfl fun b _ => e2 b, Finset.sum_const_zero, zero_add,
    ← Finset.mul_sum]

/-- named query against ordinary keys (centre -2) -/
theorem main_NO (n : Nm) (d : ℕ) :
    ∑ i, qvN n i * (-2) * Real.cos ((d : ℝ) * theta 1000000 mq i) =
      -(740 * ∑ b : Fin 22, sgnB (codeBitN n b.val) * Cc d b) - 972 * ∑ k : Fin 5, Ic d k := by
  rw [sum_split _ (fun i hi => by unfold qvN; rw [if_neg (by omega), if_neg (by omega)]; ring)]
  have e1 : ∀ k : Fin 5, qvN n ⟨37 + k.val, by show 37 + k.val < 64; omega⟩ * (-2) *
      Real.cos ((d : ℝ) * theta 1000000 mq ⟨37 + k.val, by show 37 + k.val < 64; omega⟩) = -(972 * Ic d k) := by
    intro k
    have hk := k.isLt
    rw [cos_I]
    unfold qvN
    simp only [show ¬ 42 ≤ 37 + k.val by omega, show 37 ≤ 37 + k.val by omega, if_false, if_true]
    ring
  have e2 : ∀ b : Fin 22, qvN n ⟨42 + b.val, by show 42 + b.val < 64; omega⟩ * (-2) *
      Real.cos ((d : ℝ) * theta 1000000 mq ⟨42 + b.val, by show 42 + b.val < 64; omega⟩) =
        -(740 * (sgnB (codeBitN n b.val) * Cc d b)) := by
    intro b
    rw [cos_C]
    unfold qvN
    simp only [show 42 ≤ 42 + b.val by omega, if_true, show 42 + b.val - 42 = b.val by omega]
    ring
  rw [Finset.sum_congr rfl fun k _ => e1 k, Finset.sum_congr rfl fun b _ => e2 b, Finset.sum_neg_distrib,
    Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

/-- empty query against MARK keys -/
theorem main_EM (d : ℕ) :
    ∑ i, qvE i * mM i * Real.cos ((d : ℝ) * theta 1000000 mq i) = 916 * (143 / 20) * ∑ k : Fin 5, Ic d k := by
  rw [sum_split _ (fun i hi => by unfold mM; rw [if_neg (by omega), if_neg (by omega)]; ring)]
  have e1 : ∀ k : Fin 5, qvE ⟨37 + k.val, by show 37 + k.val < 64; omega⟩ * mM ⟨37 + k.val, by show 37 + k.val < 64; omega⟩ *
      Real.cos ((d : ℝ) * theta 1000000 mq ⟨37 + k.val, by show 37 + k.val < 64; omega⟩) = 916 * (143 / 20) * Ic d k := by
    intro k
    have hk := k.isLt
    rw [cos_I]
    unfold qvE mM
    simp only [show ¬ 42 ≤ 37 + k.val by omega, show 37 ≤ 37 + k.val by omega, if_false, if_true]
  have e2 : ∀ b : Fin 22, qvE ⟨42 + b.val, by show 42 + b.val < 64; omega⟩ * mM ⟨42 + b.val, by show 42 + b.val < 64; omega⟩ *
      Real.cos ((d : ℝ) * theta 1000000 mq ⟨42 + b.val, by show 42 + b.val < 64; omega⟩) = 0 := by
    intro b
    unfold mM
    simp only [show 42 ≤ 42 + b.val by omega, if_true, mul_zero, zero_mul]
  rw [Finset.sum_congr rfl fun k _ => e1 k, Finset.sum_congr rfl fun b _ => e2 b, Finset.sum_const_zero, add_zero,
    Finset.mul_sum]

/-- empty query against record keys -/
theorem main_ER (n' : Nm) (d : ℕ) : ∑ i, qvE i * mR n' i * Real.cos ((d : ℝ) * theta 1000000 mq i) = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  unfold qvE mR
  split_ifs <;> ring

/-- empty query against ordinary keys (centre -2) -/
theorem main_EO (d : ℕ) :
    ∑ i, qvE i * (-2) * Real.cos ((d : ℝ) * theta 1000000 mq i) = -(1832 * ∑ k : Fin 5, Ic d k) := by
  rw [sum_split _ (fun i hi => by unfold qvE; rw [if_neg (by omega), if_neg (by omega)]; ring)]
  have e1 : ∀ k : Fin 5, qvE ⟨37 + k.val, by show 37 + k.val < 64; omega⟩ * (-2) *
      Real.cos ((d : ℝ) * theta 1000000 mq ⟨37 + k.val, by show 37 + k.val < 64; omega⟩) = -(1832 * Ic d k) := by
    intro k
    have hk := k.isLt
    rw [cos_I]
    unfold qvE
    simp only [show ¬ 42 ≤ 37 + k.val by omega, show 37 ≤ 37 + k.val by omega, if_false, if_true]
    ring
  have e2 : ∀ b : Fin 22, qvE ⟨42 + b.val, by show 42 + b.val < 64; omega⟩ * (-2) *
      Real.cos ((d : ℝ) * theta 1000000 mq ⟨42 + b.val, by show 42 + b.val < 64; omega⟩) = 0 := by
    intro b
    unfold qvE
    simp only [show 42 ≤ 42 + b.val by omega, if_true, zero_mul]
  rw [Finset.sum_congr rfl fun k _ => e1 k, Finset.sum_congr rfl fun b _ => e2 b, Finset.sum_const_zero, add_zero,
    Finset.sum_neg_distrib, ← Finset.mul_sum]

/-! ## 5. Score bounds -/

/-- **the score between a (1, 1)-query and keys with pair parameters (m, r)**: within sum totTerm / sqrt 128 of the main term
over sqrt 128, and its products within the size bound -/
theorem score_bounds {K : Kernel} (hK : KR3 K) {T : ℕ} (hT : T ≤ 4096) (y : Fin T → Fin dq → B16) (h : Fin Hq) (g : Fin Gq)
    (p j : Fin T) (hjp : j ≤ p)
    (hq : ∀ d, (qryN K y (h, p) d).fin ∧ |(qryN K y (h, p) d).val| ≤ (2:ℝ) ^ (40:ℤ))
    (hk : ∀ d, (keyN K y (g, j) d).fin ∧ |(keyN K y (g, j) d).val| ≤ (2:ℝ) ^ (40:ℤ))
    (qv : Fin mq → ℝ) (hQ : pr (qryN K y (h, p)) = fun i => (qv i : ℂ) * ⟨1, 1⟩) (m r : Fin mq → ℝ)
    (hs : ∀ i, |(pr (keyN K y (g, j)) i).re + (pr (keyN K y (g, j)) i).im - m i| ≤ r i)
    (hd : ∀ i, |(pr (keyN K y (g, j)) i).re - (pr (keyN K y (g, j)) i).im| ≤ r i) :
    |score (K.qRows A11 (K.norm A11.n1 y) h p) (K.kRows A11 (K.norm A11.n1 y) g j) -
        (∑ i, qv i * m i * Real.cos (((p.val - j.val : ℕ) : ℝ) * theta 1000000 mq i)) / Real.sqrt 128| ≤
      (∑ i, totTerm |qv i| |m i| (r i)) / Real.sqrt 128 ∧
    ∑ f, |(K.qRows A11 (K.norm A11.n1 y) h p f).val * (K.kRows A11 (K.norm A11.n1 y) g j f).val| ≤
      ∑ i, ((1 + 3 / 128) * (3 / 2 * |qv i|) + 2 * (2:ℝ) ^ (-130:ℤ)) *
        ((1 + 3 / 128) * (3 / 4 * (|m i| + r i + r i)) + 2 * (2:ℝ) ^ (-130:ℤ)) := by
  obtain ⟨h1, h2⟩ := score_near hK hT y h g p j hq hk
  rw [hQ] at h1 h2
  have hdist : ((p.val : ℝ) - j.val) = ((p.val - j.val : ℕ) : ℝ) := by
    have : j.val ≤ p.val := hjp
    push_cast [this]; ring
  rw [hdist] at h1
  have h3 := prof_err qv (pr (keyN K y (g, j))) m r ((p.val - j.val : ℕ) : ℝ) hs hd
  have hsq : 0 < Real.sqrt 128 := by positivity
  refine ⟨?_, h2.trans (size_err qv _ m r hs hd)⟩
  set sc := score (K.qRows A11 (K.norm A11.n1 y) h p) (K.kRows A11 (K.norm A11.n1 y) g j)
  set P := profile 1000000 (fun i => (qv i : ℂ) * ⟨1, 1⟩) (pr (keyN K y (g, j))) ((p.val - j.val : ℕ) : ℝ)
  set M := ∑ i, qv i * m i * Real.cos (((p.val - j.val : ℕ) : ℝ) * theta 1000000 mq i)
  set E := errP (fun i => (qv i : ℂ) * ⟨1, 1⟩) (pr (keyN K y (g, j)))
  have e1 : |sc - M / Real.sqrt 128| ≤ |sc - P / Real.sqrt 128| + |P - M| / Real.sqrt 128 := by
    have : sc - M / Real.sqrt 128 = (sc - P / Real.sqrt 128) + (P - M) / Real.sqrt 128 := by ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_of_pos hsq]
  refine e1.trans ?_
  have h4 : (|P - M| + E) / Real.sqrt 128 ≤ (∑ i, totTerm |qv i| |m i| (r i)) / Real.sqrt 128 :=
    div_le_div_of_nonneg_right h3 hsq.le
  have h5 : E / Real.sqrt 128 + |P - M| / Real.sqrt 128 = (|P - M| + E) / Real.sqrt 128 := by ring
  linarith

/-! ## 6. The totals of every query and key kind -/

theorem cls_mM (i : Fin mq) :
    |mM i| = if 42 ≤ i.val then 0 else if 37 ≤ i.val then 143 / 20 else if i.val = 0 then 0 else 0 := by
  unfold mM; split_ifs <;> norm_num

theorem cls_rM (i : Fin mq) : rM i = if 42 ≤ i.val then (2:ℝ) ^ (-14:ℤ) else if 37 ≤ i.val then 1 / 20 else
    if i.val = 0 then (2:ℝ) ^ (-14:ℤ) else (2:ℝ) ^ (-14:ℤ) := by
  unfold rM; split_ifs <;> rfl

theorem cls_mR (n' : Nm) (i : Fin mq) :
    |mR n' i| = if 42 ≤ i.val then 341 / 100 else if 37 ≤ i.val then 0 else if i.val = 0 then 0 else 0 := by
  unfold mR; split_ifs <;> first | (rw [abs_mul, abs_sgnB]; norm_num) | norm_num

theorem cls_rR (i : Fin mq) : rR i = if 42 ≤ i.val then 3 / 100 else if 37 ≤ i.val then (2:ℝ) ^ (-14:ℤ) else
    if i.val = 0 then (2:ℝ) ^ (-14:ℤ) else (2:ℝ) ^ (-14:ℤ) := by
  unfold rR; split_ifs <;> rfl

theorem cls_zero (i : Fin mq) : |(0:ℝ)| = if 42 ≤ i.val then 0 else if 37 ≤ i.val then 0 else if i.val = 0 then 0 else 0 := by
  split_ifs <;> norm_num

theorem cls_rY (i : Fin mq) : rY i = if 42 ≤ i.val then (2:ℝ) ^ (-14:ℤ) else if 37 ≤ i.val then (2:ℝ) ^ (-14:ℤ) else
    if i.val = 0 then 1 / 32 else 1 / 32 := by
  unfold rY; split_ifs <;> first | rfl | omega

theorem cls_two (i : Fin mq) : |(-2:ℝ)| = if 42 ≤ i.val then 2 else if 37 ≤ i.val then 2 else if i.val = 0 then 2 else 2 := by
  split_ifs <;> norm_num

theorem cls_r25 (i : Fin mq) : (1 / 25 : ℝ) = if 42 ≤ i.val then 1 / 25 else if 37 ≤ i.val then 1 / 25 else
    if i.val = 0 then 1 / 25 else 1 / 25 := by
  split_ifs <;> rfl

theorem tot_NM (n : Nm) : ∑ i, totTerm |qvN n i| |mM i| (rM i) ≤ 1185 := by
  rw [tot_class _ _ _ (370, 0, (2:ℝ) ^ (-14:ℤ)) (486, 143 / 20, 1 / 20) (0, 0, (2:ℝ) ^ (-14:ℤ)) (0, 0, (2:ℝ) ^ (-14:ℤ))
    (abs_qvN n) cls_mM cls_rM]
  unfold totTerm; norm_num

theorem tot_NR (n n' : Nm) : ∑ i, totTerm |qvN n i| |mR n' i| (rR i) ≤ 1996 := by
  rw [tot_class _ _ _ (370, 341 / 100, 3 / 100) (486, 0, (2:ℝ) ^ (-14:ℤ)) (0, 0, (2:ℝ) ^ (-14:ℤ)) (0, 0, (2:ℝ) ^ (-14:ℤ))
    (abs_qvN n) (cls_mR n') cls_rR]
  unfold totTerm; norm_num

theorem tot_NY (n : Nm) : ∑ i, totTerm |qvN n i| |(0:ℝ)| (rY i) ≤ 2 := by
  rw [tot_class _ _ _ (370, 0, (2:ℝ) ^ (-14:ℤ)) (486, 0, (2:ℝ) ^ (-14:ℤ)) (0, 0, 1 / 32) (0, 0, 1 / 32)
    (abs_qvN n) cls_zero cls_rY]
  unfold totTerm; norm_num

theorem tot_NO (n : Nm) : ∑ i, totTerm |qvN n i| |(-2:ℝ)| (1 / 25) ≤ 2019 := by
  rw [tot_class _ _ _ (370, 2, 1 / 25) (486, 2, 1 / 25) (0, 2, 1 / 25) (0, 2, 1 / 25) (abs_qvN n) cls_two cls_r25]
  unfold totTerm; norm_num

theorem tot_EM : ∑ i, totTerm |qvE i| |mM i| (rM i) ≤ 2230 := by
  rw [tot_class _ _ _ (0, 0, (2:ℝ) ^ (-14:ℤ)) (916, 143 / 20, 1 / 20) (0, 0, (2:ℝ) ^ (-14:ℤ)) (0, 0, (2:ℝ) ^ (-14:ℤ))
    abs_qvE cls_mM cls_rM]
  unfold totTerm; norm_num

theorem tot_ER (n' : Nm) : ∑ i, totTerm |qvE i| |mR n' i| (rR i) ≤ 1 := by
  rw [tot_class _ _ _ (0, 341 / 100, 3 / 100) (916, 0, (2:ℝ) ^ (-14:ℤ)) (0, 0, (2:ℝ) ^ (-14:ℤ)) (0, 0, (2:ℝ) ^ (-14:ℤ))
    abs_qvE (cls_mR n') cls_rR]
  unfold totTerm; norm_num

theorem tot_EY : ∑ i, totTerm |qvE i| |(0:ℝ)| (rY i) ≤ 1 := by
  rw [tot_class _ _ _ (0, 0, (2:ℝ) ^ (-14:ℤ)) (916, 0, (2:ℝ) ^ (-14:ℤ)) (0, 0, 1 / 32) (0, 0, 1 / 32) abs_qvE cls_zero cls_rY]
  unfold totTerm; norm_num

theorem tot_EO : ∑ i, totTerm |qvE i| |(-2:ℝ)| (1 / 25) ≤ 875 := by
  rw [tot_class _ _ _ (0, 2, 1 / 25) (916, 2, 1 / 25) (0, 2, 1 / 25) (0, 2, 1 / 25) abs_qvE cls_two cls_r25]
  unfold totTerm; norm_num

/-! ## 7. The levels in dot units -/

theorem sgn_mul (a c : Bool) : sgnB a * sgnB c = if a = c then 1 else -1 := by
  unfold sgnB; cases a <;> cases c <;> norm_num

theorem sum_sgn2 (a c : Fin 22 → Bool) (F : Fin 22 → ℝ) :
    ∑ b, sgnB (a b) * sgnB (c b) * F b = ∑ b, F b - 2 * ∑ b ∈ Finset.univ.filter (fun b => a b ≠ c b), F b := by
  rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [sgn_mul]
  by_cases h : a b = c b
  · simp [h]
  · simp [h]; ring

theorem sum_sgn1 (a : Fin 22 → Bool) (F : Fin 22 → ℝ) :
    ∑ b, sgnB (a b) * F b = 2 * ∑ b ∈ Finset.univ.filter (fun b => a b = true), F b - ∑ b, F b := by
  rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  unfold sgnB
  cases a b
  · first | (simp; ring) | simp
  · first | (simp; ring) | simp

theorem sqrt128_le : Real.sqrt 128 ≤ 113138 / 10000 := by
  rw [Real.sqrt_le_left (by norm_num)]; norm_num

theorem eN_small : eN ≤ 1 / 100000 := by unfold eN; norm_num

theorem Ic_zero (k : Fin 5) : Ic 0 k = 1 := by unfold Ic; simp

theorem sumI_zero : ∑ k : Fin 5, Ic 0 k = 5 := by simp [Ic_zero]

theorem sumI_ge (d : ℕ) : -5 ≤ ∑ k : Fin 5, Ic d k := by
  have : ∀ k : Fin 5, -1 ≤ Ic d k := fun k => Real.neg_one_le_cos _
  calc (-5 : ℝ) = ∑ _k : Fin 5, (-1 : ℝ) := by simp
    _ ≤ ∑ k : Fin 5, Ic d k := Finset.sum_le_sum fun k _ => this k

/-- the record of the queried name scores at least 25,350 (dot units) -/
theorem lv_rec (n : Nm) (d : ℕ) (hd : d < 4096) (hd1 : 1 ≤ d) :
    25350 ≤ 370 * (341 / 100) * ∑ b : Fin 22, sgnB (codeBitN n b.val) * sgnB (codeBitN n b.val) * Cc d b - 1996 := by
  have h := sumC_lower d hd hd1
  have e : ∑ b : Fin 22, sgnB (codeBitN n b.val) * sgnB (codeBitN n b.val) * Cc d b = ∑ b : Fin 22, Cc d b := by
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [sgn_mul, if_pos rfl, one_mul]
  rw [e]
  have h2 := eN_small
  unfold SCmin at h
  push_cast at h
  nlinarith

/-- a MARK scores at most 18,600 against a named query -/
theorem lv_markN (d : ℕ) (hd : d < 4096) : 486 * (143 / 20) * ∑ k : Fin 5, Ic d k + 1185 ≤ 18600 := by
  have h := sumI_upper d hd
  have h2 := eN_small
  unfold SImax at h
  push_cast at h
  nlinarith

/-- a record of another name scores at most 9,950 against a named query -/
theorem lv_other (hCD : CodeDist) (n n' : Nm) (hnn : n ≠ n') (d : ℕ) (hd : d < 4096) (hd1 : 1 ≤ d) :
    370 * (341 / 100) * ∑ b : Fin 22, sgnB (codeBitN n b.val) * sgnB (codeBitN n' b.val) * Cc d b + 1996 ≤ 9950 := by
  rw [sum_sgn2 (fun b => codeBitN n b.val) (fun b => codeBitN n' b.val)]
  have h := nm_upper d hd hd1 _ (hCD n n' hnn)
  have h2 := eN_small
  unfold NMmax at h
  push_cast at h
  nlinarith

/-- an ordinary token scores at most -480 against a named query -/
theorem lv_ordN (hCW : CodeWeight) (n : Nm) (d : ℕ) (hd : d < 4096) (hd1 : 1 ≤ d) :
    -(740 * ∑ b : Fin 22, sgnB (codeBitN n b.val) * Cc d b) - 972 * ∑ k : Fin 5, Ic d k + 2019 ≤ -480 := by
  rw [sum_sgn1 (fun b => codeBitN n b.val)]
  have h := ord_upper d hd hd1 _ (hCW n)
  have h2 := eN_small
  unfold ORDmax at h
  push_cast at h
  nlinarith

/-- the current MARK (distance 0) scores at least 16,180 against a named query -/
theorem lv_mark0N : 16180 ≤ 486 * (143 / 20) * ∑ k : Fin 5, Ic 0 k - 1185 := by
  rw [sumI_zero]; norm_num

/-- the current MARK scores at least 30,500 against an empty query -/
theorem lv_mark0E : 30500 ≤ 916 * (143 / 20) * ∑ k : Fin 5, Ic 0 k - 2230 := by
  rw [sumI_zero]; norm_num

/-- an ordinary token scores at most 10,040 against an empty query -/
theorem lv_ordE (d : ℕ) : -(1832 * ∑ k : Fin 5, Ic d k) + 875 ≤ 10040 := by
  have := sumI_ge d; nlinarith

/-- 200 score units are at most 2,263 dot units -/
theorem lead200 : 200 * Real.sqrt 128 ≤ 2263 := by
  have := sqrt128_le; nlinarith

end TM.Look.L11
