/-
TM.Look.L11Kinds: the score of layer 11's look-up head at a MARK against every kind of position, in score units (dot units over
sqrt 128), and the size of its products (at most 40,000 < 4096 sqrt 128), from the pair parameters of the kind.
-/
import TM.Look.L11Head

set_option maxRecDepth 100000

open scoped BigOperators
open NetSem NetSem2 B16

namespace TM.Look.L11

open Cert TM.Parse

variable {K : Kernel}

/-- the size term of one pair -/
noncomputable def szTerm (qa ma r : ℝ) : ℝ :=
  ((1 + 3 / 128) * (3 / 2 * qa) + 2 * (2:ℝ) ^ (-130:ℤ)) * ((1 + 3 / 128) * (3 / 4 * (ma + r + r)) + 2 * (2:ℝ) ^ (-130:ℤ))

theorem size_class (qa ma r : Fin mq → ℝ) (A B C E : ℝ × ℝ × ℝ)
    (hq : ∀ i, qa i = if 42 ≤ i.val then A.1 else if 37 ≤ i.val then B.1 else if i.val = 0 then C.1 else E.1)
    (hm : ∀ i, ma i = if 42 ≤ i.val then A.2.1 else if 37 ≤ i.val then B.2.1 else if i.val = 0 then C.2.1 else E.2.1)
    (hr : ∀ i, r i = if 42 ≤ i.val then A.2.2 else if 37 ≤ i.val then B.2.2 else if i.val = 0 then C.2.2 else E.2.2) :
    ∑ i, szTerm (qa i) (ma i) (r i) =
      22 * szTerm A.1 A.2.1 A.2.2 + 5 * szTerm B.1 B.2.1 B.2.2 + szTerm C.1 C.2.1 C.2.2 + 36 * szTerm E.1 E.2.1 E.2.2 := by
  rw [← sum4]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hq i, hm i, hr i]
  split_ifs <;> rfl

/-- the size bound of score_bounds, as a sum of szTerm -/
theorem size_sz (qv m r : Fin mq → ℝ) :
    ∑ i, ((1 + 3 / 128) * (3 / 2 * |qv i|) + 2 * (2:ℝ) ^ (-130:ℤ)) *
        ((1 + 3 / 128) * (3 / 4 * (|m i| + r i + r i)) + 2 * (2:ℝ) ^ (-130:ℤ)) = ∑ i, szTerm |qv i| |m i| (r i) := rfl

theorem sz_NM (n : Nm) : ∑ i, szTerm |qvN n i| |mM i| (rM i) ≤ 40000 := by
  rw [size_class _ _ _ (370, 0, (2:ℝ) ^ (-14:ℤ)) (486, 143 / 20, 1 / 20) (0, 0, (2:ℝ) ^ (-14:ℤ)) (0, 0, (2:ℝ) ^ (-14:ℤ))
    (abs_qvN n) cls_mM cls_rM]
  unfold szTerm; norm_num

theorem sz_NR (n n' : Nm) : ∑ i, szTerm |qvN n i| |mR n' i| (rR i) ≤ 40000 := by
  rw [size_class _ _ _ (370, 341 / 100, 3 / 100) (486, 0, (2:ℝ) ^ (-14:ℤ)) (0, 0, (2:ℝ) ^ (-14:ℤ)) (0, 0, (2:ℝ) ^ (-14:ℤ))
    (abs_qvN n) (cls_mR n') cls_rR]
  unfold szTerm; norm_num

theorem sz_NY (n : Nm) : ∑ i, szTerm |qvN n i| |(0:ℝ)| (rY i) ≤ 40000 := by
  rw [size_class _ _ _ (370, 0, (2:ℝ) ^ (-14:ℤ)) (486, 0, (2:ℝ) ^ (-14:ℤ)) (0, 0, 1 / 32) (0, 0, 1 / 32)
    (abs_qvN n) cls_zero cls_rY]
  unfold szTerm; norm_num

theorem sz_NO (n : Nm) : ∑ i, szTerm |qvN n i| |(-2:ℝ)| (1 / 25) ≤ 40000 := by
  rw [size_class _ _ _ (370, 2, 1 / 25) (486, 2, 1 / 25) (0, 2, 1 / 25) (0, 2, 1 / 25) (abs_qvN n) cls_two cls_r25]
  unfold szTerm; norm_num

theorem sz_EM : ∑ i, szTerm |qvE i| |mM i| (rM i) ≤ 40000 := by
  rw [size_class _ _ _ (0, 0, (2:ℝ) ^ (-14:ℤ)) (916, 143 / 20, 1 / 20) (0, 0, (2:ℝ) ^ (-14:ℤ)) (0, 0, (2:ℝ) ^ (-14:ℤ))
    abs_qvE cls_mM cls_rM]
  unfold szTerm; norm_num

theorem sz_ER (n' : Nm) : ∑ i, szTerm |qvE i| |mR n' i| (rR i) ≤ 40000 := by
  rw [size_class _ _ _ (0, 341 / 100, 3 / 100) (916, 0, (2:ℝ) ^ (-14:ℤ)) (0, 0, (2:ℝ) ^ (-14:ℤ)) (0, 0, (2:ℝ) ^ (-14:ℤ))
    abs_qvE (cls_mR n') cls_rR]
  unfold szTerm; norm_num

theorem sz_EY : ∑ i, szTerm |qvE i| |(0:ℝ)| (rY i) ≤ 40000 := by
  rw [size_class _ _ _ (0, 0, (2:ℝ) ^ (-14:ℤ)) (916, 0, (2:ℝ) ^ (-14:ℤ)) (0, 0, 1 / 32) (0, 0, 1 / 32) abs_qvE cls_zero cls_rY]
  unfold szTerm; norm_num

theorem sz_EO : ∑ i, szTerm |qvE i| |(-2:ℝ)| (1 / 25) ≤ 40000 := by
  rw [size_class _ _ _ (0, 2, 1 / 25) (916, 2, 1 / 25) (0, 2, 1 / 25) (0, 2, 1 / 25) abs_qvE cls_two cls_r25]
  unfold szTerm; norm_num

theorem size_ok : (40000 : ℝ) ≤ 4096 * Real.sqrt (Fintype.card (HD mq)) := by
  rw [show (Fintype.card (HD mq) : ℝ) = 128 by simp [HD, mq]]
  have h : (11 : ℝ) ≤ Real.sqrt 128 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  nlinarith

/-! ## Key pairs of each kind -/

/-- the key pairs of a position: finite entries of moderate size, and the pair sums and differences within (m, r) -/
structure PairsOK (K : Kernel) {T : ℕ} (y : Fin T → Fin dq → B16) (g : Fin Gq) (j : Fin T) (m r : Fin mq → ℝ) : Prop where
  fin : ∀ d, (keyN K y (g, j) d).fin ∧ |(keyN K y (g, j) d).val| ≤ (2:ℝ) ^ (40:ℤ)
  sum : ∀ i, |(pr (keyN K y (g, j)) i).re + (pr (keyN K y (g, j)) i).im - m i| ≤ r i
  diff : ∀ i, |(pr (keyN K y (g, j)) i).re - (pr (keyN K y (g, j)) i).im| ≤ r i

theorem pr_re {_T : ℕ} (x : HD mq → B16) (i : Fin mq) : (pr x i).re = (x (0, i)).val := rfl
theorem pr_im {_T : ℕ} (x : HD mq → B16) (i : Fin mq) : (pr x i).im = (x (1, i)).val := rfl

/-- pair bounds from bounds on the two halves -/
theorem pair_of_halves {a b lo hi : ℝ} (ha : lo ≤ a ∧ a ≤ hi) (hb : lo ≤ b ∧ b ≤ hi) :
    |a + b - (lo + hi)| ≤ hi - lo ∧ |a - b| ≤ hi - lo := by
  constructor <;> rw [abs_le] <;> constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]

theorem pair_of_small {a b e : ℝ} (ha : |a| ≤ e) (hb : |b| ≤ e) : |a + b - 0| ≤ e + e ∧ |a - b| ≤ e + e := by
  rw [abs_le] at ha hb
  constructor <;> rw [abs_le] <;> constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]

/-- MARK keys -/
theorem pairs_mark (hK : KR3 K) {T : ℕ} (x y : Fin T → Fin dq → B16) (j : Fin T) {pl : Option (TM.System1.Line Nm)}
    (hP : ParseRow pl (x j)) (hM : Mark10 (x j) (y j)) (g : Fin Gq) (hg : g.val < 4) : PairsOK K y g j mM rM := by
  have hk := keyN_mark hK x y j hP hM g hg
  have hpair : ∀ i : Fin mq, |(pr (keyN K y (g, j)) i).re + (pr (keyN K y (g, j)) i).im - mM i| ≤ rM i ∧
      |(pr (keyN K y (g, j)) i).re - (pr (keyN K y (g, j)) i).im| ≤ rM i := by
    intro i
    have h0 := (hk (0, i)).2
    have h1 := (hk (1, i)).2
    dsimp only at h0 h1
    rw [pr_re (_T := T), pr_im (_T := T)]
    by_cases hI : 37 ≤ i.val ∧ i.val < 42
    · rw [if_pos hI] at h0 h1
      have hm : mM i = 355 / 100 + 36 / 10 := by
        unfold mM; rw [if_neg (show ¬ 42 ≤ i.val by omega), if_pos hI.1]; norm_num
      have hr : rM i = 36 / 10 - 355 / 100 := by
        unfold rM; rw [if_neg (show ¬ 42 ≤ i.val by omega), if_pos hI.1]; norm_num
      rw [hm, hr]
      exact pair_of_halves h0 h1
    · rw [if_neg hI] at h0 h1
      have hm : mM i = 0 := by
        unfold mM
        split_ifs with a b
        · rfl
        · exact absurd ⟨b, by omega⟩ hI
        · rfl
      have hr : rM i = (2:ℝ) ^ (-15:ℤ) + (2:ℝ) ^ (-15:ℤ) := by
        unfold rM
        have e : (2:ℝ) ^ (-15:ℤ) + (2:ℝ) ^ (-15:ℤ) = (2:ℝ) ^ (-14:ℤ) := by norm_num
        rw [e]
        split_ifs with a b
        · rfl
        · exact absurd ⟨b, by omega⟩ hI
        · rfl
      rw [hm, hr]
      exact pair_of_small h0 h1
  refine ⟨fun d => ⟨(hk d).1, ?_⟩, fun i => (hpair i).1, fun i => (hpair i).2⟩
  have h := (hk d).2
  split_ifs at h
  · rw [abs_le]; constructor <;> linarith [h.1, h.2, show (36 / 10 : ℝ) ≤ 2 ^ (40:ℤ) by norm_num]
  · exact h.trans (by norm_num)

theorem sgnB_sq (b : Bool) : sgnB b * sgnB b = 1 := by unfold sgnB; cases b <;> norm_num

/-- record keys of the name n' -/
theorem pairs_rec (hK : KR3 K) {T : ℕ} (y : Fin T → Fin dq → B16) (j : Fin T) (g : Fin Gq) (hg : g.val < 4)
    (ha : ∀ c, (K.norm A11.n1 y j c).fin) (hab : ∀ c, |(K.norm A11.n1 y j c).val| ≤ 5120)
    (hz : ∀ c : Fin dq, (c.val ∈ Q4.v40Cols ∨ c.val = 17) → (K.norm A11.n1 y j c).val = 0)
    (h10 : 3 ≤ at' (K.norm A11.n1 y j) 10 ∧ at' (K.norm A11.n1 y j) 10 ≤ 16 / 5) (n' : Nm)
    (hname : ∀ b < 22, at' (K.norm A11.n1 y j) (cCopy (2 + b)) = if codeBitN n' b then 127 / 2048 else -(127 / 2048)) :
    PairsOK K y g j (mR n') rR := by
  have hk := keyN_rec hK y j g hg ha hab hz h10 n' hname
  have hpair : ∀ i : Fin mq, |(pr (keyN K y (g, j)) i).re + (pr (keyN K y (g, j)) i).im - mR n' i| ≤ rR i ∧
      |(pr (keyN K y (g, j)) i).re - (pr (keyN K y (g, j)) i).im| ≤ rR i := by
    intro i
    have h0 := (hk (0, i)).2
    have h1 := (hk (1, i)).2
    dsimp only at h0 h1
    rw [pr_re (_T := T), pr_im (_T := T)]
    by_cases h42 : 42 ≤ i.val
    · rw [if_pos h42] at h0 h1
      set s := sgnB (codeBitN n' (i.val - 42))
      have hs : s * s = 1 := sgnB_sq _
      have hs1 : |s| = 1 := by unfold s sgnB; split_ifs <;> norm_num
      have hm : mR n' i = 341 / 100 * s := by unfold mR; rw [if_pos h42]
      have hr : rR i = 3 / 100 := by unfold rR; rw [if_pos h42]
      rw [hm, hr]
      set a := (keyN K y (g, j) (0, i)).val
      set b := (keyN K y (g, j) (1, i)).val
      constructor
      · have e : a + b - 341 / 100 * s = s * (s * a + s * b - 341 / 100) := by
          have : s * (s * a + s * b - 341 / 100) = (s * s) * a + (s * s) * b - 341 / 100 * s := by ring
          rw [this, hs]; ring
        rw [e, abs_mul, hs1, one_mul, abs_le]
        constructor <;> linarith [h0.1, h0.2, h1.1, h1.2]
      · have e : a - b = s * (s * a - s * b) := by
          have : s * (s * a - s * b) = (s * s) * a - (s * s) * b := by ring
          rw [this, hs]; ring
        rw [e, abs_mul, hs1, one_mul, abs_le]
        constructor <;> linarith [h0.1, h0.2, h1.1, h1.2]
    · rw [if_neg h42] at h0 h1
      have hm : mR n' i = 0 := by unfold mR; rw [if_neg h42]
      have hr : rR i = (2:ℝ) ^ (-15:ℤ) + (2:ℝ) ^ (-15:ℤ) := by unfold rR; rw [if_neg h42]; norm_num
      rw [hm, hr]
      exact pair_of_small h0 h1
  refine ⟨fun d => ⟨(hk d).1, ?_⟩, fun i => (hpair i).1, fun i => (hpair i).2⟩
  have h := (hk d).2
  split_ifs at h
  · have hs1 : |sgnB (codeBitN n' (d.2.val - 42))| = 1 := by unfold sgnB; split_ifs <;> norm_num
    have e : |(keyN K y (g, j) d).val| = |sgnB (codeBitN n' (d.2.val - 42)) * (keyN K y (g, j) d).val| := by
      rw [abs_mul, hs1, one_mul]
    rw [e, abs_le]; constructor <;> linarith [h.1, h.2, show (172 / 100 : ℝ) ≤ 2 ^ (40:ℤ) by norm_num]
  · exact h.trans (by norm_num)

/-- keys of a YES or GIVEN without a record -/
theorem pairs_norec (hK : KR3 K) {T : ℕ} (y : Fin T → Fin dq → B16) (j : Fin T) (g : Fin Gq) (hg : g.val < 4)
    (ha : ∀ c, (K.norm A11.n1 y j c).fin) (hab : ∀ c, |(K.norm A11.n1 y j c).val| ≤ 5120)
    (hz : ∀ c : Fin dq, (c.val ∈ Q4.v40Cols ∨ c.val = 17) → (K.norm A11.n1 y j c).val = 0)
    (h10 : 3 ≤ at' (K.norm A11.n1 y j) 10 ∧ at' (K.norm A11.n1 y j) 10 ≤ 16 / 5)
    (hsmall : ∀ i < 60, |at' (K.norm A11.n1 y j) (cCopy i)| ≤ (2:ℝ) ^ (-36:ℤ)) :
    PairsOK K y g j (fun _ => 0) rY := by
  have hk := keyN_norec hK y j g hg ha hab hz h10 hsmall
  have hpair : ∀ i : Fin mq, |(pr (keyN K y (g, j)) i).re + (pr (keyN K y (g, j)) i).im - 0| ≤ rY i ∧
      |(pr (keyN K y (g, j)) i).re - (pr (keyN K y (g, j)) i).im| ≤ rY i := by
    intro i
    have h0 := (hk (0, i)).2
    have h1 := (hk (1, i)).2
    dsimp only at h0 h1
    rw [pr_re (_T := T), pr_im (_T := T)]
    by_cases h37 : 37 ≤ i.val
    · rw [if_pos h37] at h0 h1
      have hr : rY i = (2:ℝ) ^ (-15:ℤ) + (2:ℝ) ^ (-15:ℤ) := by unfold rY; rw [if_pos h37]; norm_num
      rw [hr]; exact pair_of_small h0 h1
    · rw [if_neg h37] at h0 h1
      have hr : rY i = 1 / 64 + 1 / 64 := by unfold rY; rw [if_neg h37]; norm_num
      rw [hr]; exact pair_of_small h0 h1
  refine ⟨fun d => ⟨(hk d).1, ?_⟩, fun i => (hpair i).1, fun i => (hpair i).2⟩
  have h := (hk d).2
  split_ifs at h
  · exact h.trans (by norm_num)
  · exact h.trans (by norm_num)

/-- keys of an ordinary row (from OrdKeys) -/
theorem pairs_ord (hOK : OrdKeys) (hK : KR3 K) {T : ℕ} (y : Fin T → Fin dq → B16) (j : Fin T)
    (hP : PlainRow (y j)) (hv : VetoMargin veto40 K40 (y j)) (g : Fin Gq) (hg : g.val < 4) :
    PairsOK K y g j (fun _ => -2) (fun _ => 1 / 25) := by
  have hk := hOK K hK y j hP hv g hg
  refine ⟨fun d => ⟨(hk d).1, ?_⟩, fun i => ?_, fun i => ?_⟩
  · have h := (hk d).2
    rw [abs_le] at h ⊢; constructor <;> linarith [h.1, h.2, show (2:ℝ) ≤ 2 ^ (40:ℤ) by norm_num]
  · have h0 := (hk (0, i)).2
    have h1 := (hk (1, i)).2
    rw [pr_re (_T := T), pr_im (_T := T)]
    rw [abs_le] at h0 h1 ⊢; constructor <;> linarith [h0.1, h0.2, h1.1, h1.2]
  · have h0 := (hk (0, i)).2
    have h1 := (hk (1, i)).2
    rw [pr_re (_T := T), pr_im (_T := T)]
    rw [abs_le] at h0 h1 ⊢; constructor <;> linarith [h0.1, h0.2, h1.1, h1.2]

/-! ## Scores by kind -/

/-- **an upper score bound** from the pair parameters and a bound on main term plus total -/
theorem sc_up (hK : KR3 K) {T : ℕ} (hT : T ≤ 4096) (y : Fin T → Fin dq → B16) (h : Fin Hq) (g : Fin Gq) (p j : Fin T)
    (hjp : j ≤ p) (qv : Fin mq → ℝ) (hq : ∀ d, (qryN K y (h, p) d).fin ∧ |(qryN K y (h, p) d).val| ≤ (2:ℝ) ^ (40:ℤ))
    (hQ : pr (qryN K y (h, p)) = fun i => (qv i : ℂ) * ⟨1, 1⟩) {m r : Fin mq → ℝ} (hP : PairsOK K y g j m r) (U : ℝ)
    (hU : ∑ i, qv i * m i * Real.cos (((p.val - j.val : ℕ) : ℝ) * theta 1000000 mq i) + ∑ i, totTerm |qv i| |m i| (r i) ≤ U) :
    score (K.qRows A11 (K.norm A11.n1 y) h p) (K.kRows A11 (K.norm A11.n1 y) g j) ≤ U / Real.sqrt 128 ∧
    ∑ f, |(K.qRows A11 (K.norm A11.n1 y) h p f).val * (K.kRows A11 (K.norm A11.n1 y) g j f).val| ≤
      ∑ i, szTerm |qv i| |m i| (r i) := by
  obtain ⟨h1, h2⟩ := score_bounds hK hT y h g p j hjp hq hP.fin qv hQ m r hP.sum hP.diff
  refine ⟨?_, h2⟩
  have hsq : 0 < Real.sqrt 128 := by positivity
  rw [abs_le] at h1
  have : (∑ i, qv i * m i * Real.cos (((p.val - j.val : ℕ) : ℝ) * theta 1000000 mq i)) / Real.sqrt 128 +
      (∑ i, totTerm |qv i| |m i| (r i)) / Real.sqrt 128 ≤ U / Real.sqrt 128 := by
    rw [← add_div]; exact div_le_div_of_nonneg_right hU hsq.le
  linarith [h1.2]

/-- **a lower score bound** -/
theorem sc_lo (hK : KR3 K) {T : ℕ} (hT : T ≤ 4096) (y : Fin T → Fin dq → B16) (h : Fin Hq) (g : Fin Gq) (p j : Fin T)
    (hjp : j ≤ p) (qv : Fin mq → ℝ) (hq : ∀ d, (qryN K y (h, p) d).fin ∧ |(qryN K y (h, p) d).val| ≤ (2:ℝ) ^ (40:ℤ))
    (hQ : pr (qryN K y (h, p)) = fun i => (qv i : ℂ) * ⟨1, 1⟩) {m r : Fin mq → ℝ} (hP : PairsOK K y g j m r) (Lo : ℝ)
    (hL : Lo ≤ ∑ i, qv i * m i * Real.cos (((p.val - j.val : ℕ) : ℝ) * theta 1000000 mq i) -
      ∑ i, totTerm |qv i| |m i| (r i)) :
    Lo / Real.sqrt 128 ≤ score (K.qRows A11 (K.norm A11.n1 y) h p) (K.kRows A11 (K.norm A11.n1 y) g j) := by
  obtain ⟨h1, -⟩ := score_bounds hK hT y h g p j hjp hq hP.fin qv hQ m r hP.sum hP.diff
  have hsq : 0 < Real.sqrt 128 := by positivity
  rw [abs_le] at h1
  have : Lo / Real.sqrt 128 ≤ (∑ i, qv i * m i * Real.cos (((p.val - j.val : ℕ) : ℝ) * theta 1000000 mq i)) /
      Real.sqrt 128 - (∑ i, totTerm |qv i| |m i| (r i)) / Real.sqrt 128 := by
    rw [← sub_div]; exact div_le_div_of_nonneg_right hL hsq.le
  linarith [h1.1]

end TM.Look.L11
