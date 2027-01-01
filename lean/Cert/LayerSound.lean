/-
Cert.LayerSound: what the kernel checks of `Cert.LayerChk` mean.  If every row of every matrix of a layer passes its check, and the
hidden units, the weights of the output rows and the norm weights pass, then the layer built from the stored rows (`layerOf`; shapes of
Qwen3-0.6B: width 1024, 16 heads, 8 key/value groups, head size 128, 3072 hidden units; head h uses group h / 2) meets
`NetSem2.LayerCertW` with the bound B / 2^K (`layer_sound`).
-/
import Cert.LayerChk
import Cert.LayerIdx
import NetSem2.Orig2

open scoped BigOperators
open B16 NetSem NetSem2

namespace CertL

open Cert (magOf)

/-! ### fields and sums -/

theorem fw_lt (w P c : Nat) : fw w P c < 2 ^ w := Nat.mod_lt _ (by positivity)

theorem fw_mod {w P c k : Nat} (h : c < k) : fw w (P % 2 ^ (w * k)) c = fw w P c := by
  unfold fw
  have e : 2 ^ (w * k) = 2 ^ (w * c) * 2 ^ (w * (k - c)) := by
    rw [← pow_add, ← Nat.mul_add]; congr 2; omega
  rw [e, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd]
  exact Nat.pow_dvd_pow 2 (Nat.le_mul_of_pos_right w (by omega))

theorem fw_div {w P c k : Nat} : fw w (P / 2 ^ (w * k)) c = fw w P (c + k) := by
  unfold fw
  rw [Nat.div_div_eq_div_mul, ← pow_add]
  congr 3; ring

theorem gs_eq (leaf : Nat → Nat → Nat) (w1 w2 : Nat) (k : Nat) : ∀ P Q,
    gs leaf w1 w2 k P Q = ∑ c ∈ Finset.range (2 ^ k), leaf (fw w1 P c) (fw w2 Q c) := by
  induction k with
  | zero => intro P Q; rw [gs, pow_zero, Finset.sum_range_one]; simp [fw]
  | succ k ih =>
    intro P Q
    rw [gs, ih, ih, pow_succ, mul_two, Finset.sum_range_add]
    have h1 : ∑ c ∈ Finset.range (2 ^ k), leaf (fw w1 (P % 2 ^ (w1 * 2 ^ k)) c) (fw w2 (Q % 2 ^ (w2 * 2 ^ k)) c) =
        ∑ c ∈ Finset.range (2 ^ k), leaf (fw w1 P c) (fw w2 Q c) :=
      Finset.sum_congr rfl fun c hc => by rw [Finset.mem_range] at hc; rw [fw_mod hc, fw_mod hc]
    have h2 : ∑ c ∈ Finset.range (2 ^ k), leaf (fw w1 (P / 2 ^ (w1 * 2 ^ k)) c) (fw w2 (Q / 2 ^ (w2 * 2 ^ k)) c) =
        ∑ c ∈ Finset.range (2 ^ k), leaf (fw w1 P (2 ^ k + c)) (fw w2 Q (2 ^ k + c)) :=
      Finset.sum_congr rfl fun c _ => by rw [fw_div, fw_div, add_comm c]
    rw [h1, h2]

theorem cs_eq (leaf : Nat → Nat → Nat) (w1 w2 : Nat) (n : Nat) : ∀ P Q,
    cs leaf w1 w2 n P Q = ∑ c ∈ Finset.range (256 * n), leaf (fw w1 P c) (fw w2 Q c) := by
  induction n with
  | zero => intro P Q; rw [cs, mul_zero, Finset.sum_range_zero]
  | succ n ih =>
    intro P Q
    rw [cs, gs_eq, ih, show 256 * (n + 1) = 256 + 256 * n by ring, Finset.sum_range_add, show (2:ℕ) ^ 8 = 256 from rfl]
    have h1 : ∑ c ∈ Finset.range 256, leaf (fw w1 (P % 2 ^ (w1 * 256)) c) (fw w2 (Q % 2 ^ (w2 * 256)) c) =
        ∑ c ∈ Finset.range 256, leaf (fw w1 P c) (fw w2 Q c) :=
      Finset.sum_congr rfl fun c hc => by rw [Finset.mem_range] at hc; rw [fw_mod hc, fw_mod hc]
    have h2 : ∑ c ∈ Finset.range (256 * n), leaf (fw w1 (P / 2 ^ (w1 * 256)) c) (fw w2 (Q / 2 ^ (w2 * 256)) c) =
        ∑ c ∈ Finset.range (256 * n), leaf (fw w1 P (256 + c)) (fw w2 Q (256 + c)) :=
      Finset.sum_congr rfl fun c _ => by rw [fw_div, fw_div, add_comm c]
    rw [h1, h2]

/-! ### sizes of stored numbers -/

theorem magOf_lt (b : Nat) : magOf b < 2 ^ 262 := by
  unfold magOf
  have hf : b % 128 < 128 := Nat.mod_lt _ (by norm_num)
  have he : b / 128 % 256 < 256 := Nat.mod_lt _ (by norm_num)
  split_ifs with h0
  · exact lt_of_lt_of_le hf (by rw [show (128:ℕ) = 2 ^ 7 by norm_num]; exact Nat.pow_le_pow_right (by norm_num) (by norm_num))
  · have h1 : (128 + b % 128) * 2 ^ (b / 128 % 256 - 1) ≤ 255 * 2 ^ 254 :=
      Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by norm_num) (by omega))
    refine lt_of_le_of_lt h1 ?_
    calc 255 * 2 ^ 254 < 256 * 2 ^ 254 := Nat.mul_lt_mul_of_pos_right (by norm_num) (by positivity)
      _ = 2 ^ 262 := by rw [show (256:ℕ) = 2 ^ 8 by norm_num, ← pow_add]

theorem magOf_lt_ex (b : Nat) : magOf b < 2 ^ (ex b + 7) := by
  unfold magOf ex
  have hf : b % 128 < 128 := Nat.mod_lt _ (by norm_num)
  split_ifs with h0
  · rw [h0]; exact lt_of_lt_of_le hf (by norm_num)
  · have hx : 1 ≤ b / 128 % 256 := Nat.one_le_iff_ne_zero.mpr h0
    calc (128 + b % 128) * 2 ^ (b / 128 % 256 - 1) < 256 * 2 ^ (b / 128 % 256 - 1) :=
          Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      _ = 2 ^ (b / 128 % 256 + 7) := by
          rw [show (256:ℕ) = 2 ^ 8 by norm_num, ← pow_add]; congr 1; omega

/-! ### stored entries as bfloat16 numbers -/

/-- the bfloat16 number stored in field `i` of `P` -/
def ent (P i : Nat) : B16 := BitVec.ofNat 16 (fw 16 P i)

theorem toNat_ent (P i : Nat) : (ent P i).toNat = fw 16 P i := by
  unfold ent; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (fw_lt 16 P i)]

theorem ex_ent (P i : Nat) : (ent P i).ex = ex (fw 16 P i) := by
  unfold B16.ex ex; rw [toNat_ent]

theorem mag_ent (P i : Nat) : (ent P i).mag = magOf (fw 16 P i) := by
  unfold B16.mag B16.ex B16.fr magOf; rw [toNat_ent]; split_ifs <;> simp_all

theorem abs_val_ent (P i : Nat) : |(ent P i).val| = (magOf (fw 16 P i) : ℝ) * (2:ℝ) ^ (-133:ℤ) := by
  unfold B16.val; rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < (2:ℝ) ^ (-133:ℤ))]
  have := B16.abs_ival (ent P i)
  rw [show |((ent P i).ival : ℝ)| = (((ent P i).mag : ℤ) : ℝ) by rw [← this]; push_cast; rfl, mag_ent]
  push_cast; ring

theorem fin_ent {P i : Nat} (h : ex (fw 16 P i) ≠ 255) : (ent P i).fin := by
  show (ent P i).ex ≠ 255; rw [ex_ent]; exact h

theorem abs_ent_le {P i e n : Nat} (h : ex (fw 16 P i) ≤ e) (hn : e + 7 ≤ n + 133) : |(ent P i).val| ≤ 2 ^ n := by
  rw [abs_val_ent]
  have h1 : magOf (fw 16 P i) < 2 ^ (n + 133) :=
    lt_of_lt_of_le (magOf_lt_ex _) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h2 : (magOf (fw 16 P i) : ℝ) ≤ 2 ^ (n + 133) := by exact_mod_cast h1.le
  have e1 : (2:ℝ) ^ (n + 133) * (2:ℝ) ^ (-133:ℤ) = 2 ^ n := by
    have h133 : (2:ℝ) ^ 133 * (2:ℝ) ^ (-133:ℤ) = 1 := by
      rw [show (2:ℝ) ^ 133 = (2:ℝ) ^ (133:ℤ) by norm_cast, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]; norm_num
    rw [pow_add, mul_assoc, h133, mul_one]
  calc (magOf (fw 16 P i) : ℝ) * (2:ℝ) ^ (-133:ℤ) ≤ (2:ℝ) ^ (n + 133) * (2:ℝ) ^ (-133:ℤ) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = 2 ^ n := e1

theorem fin_of_ex {P i e : Nat} (h : ex (fw 16 P i) ≤ e) (he : e < 255) : (ent P i).fin := fin_ent (by omega)

theorem sq_ent (P N i : Nat) : ((ent P i).val * (ent N i).val) ^ 2 =
    ((magOf (fw 16 P i) * magOf (fw 16 N i) * (magOf (fw 16 P i) * magOf (fw 16 N i)) : ℕ) : ℝ) * (2:ℝ) ^ (-532:ℤ) := by
  rw [← sq_abs, abs_mul, abs_val_ent, abs_val_ent]
  have e : (2:ℝ) ^ (-532:ℤ) = ((2:ℝ) ^ (-133:ℤ)) ^ 4 := by rw [← zpow_natCast, ← zpow_mul]; norm_num
  rw [e]; push_cast; ring

/-! ### one row -/

theorem lE_zero {e b q : Nat} (h : lE e b q = 0) : ex b ≤ e := by
  by_contra hc
  unfold lE at h
  rw [if_neg hc] at h
  exact absurd h (by decide)

theorem ite_zero {p : Prop} [Decidable p] (h : (if p then (0:ℕ) else 1) = 0) : p := by
  by_contra hc
  rw [if_neg hc] at h
  exact absurd h (by decide)

theorem ite_zero' {p : Prop} [Decidable p] (h : (if p then (1:ℕ) else 0) = 0) : ¬ p := by
  intro hc
  rw [if_pos hc] at h
  exact absurd h (by decide)

theorem vecOkC_spec {e n P : Nat} (h : vecOkC e n P = true) : ∀ c < 256 * n, ex (fw 16 P c) ≤ e := by
  intro c hc
  unfold vecOkC at h
  simp only [Nat.beq_eq] at h
  rw [cs_eq] at h
  exact lE_zero (Finset.sum_eq_zero_iff.mp h c (Finset.mem_range.mpr hc))

theorem vecOk_spec {e k P : Nat} (h : vecOk e k P = true) : ∀ c < 2 ^ k, ex (fw 16 P c) ≤ e := by
  intro c hc
  unfold vecOk at h
  simp only [Nat.beq_eq] at h
  rw [gs_eq] at h
  exact lE_zero (Finset.sum_eq_zero_iff.mp h c (Finset.mem_range.mpr hc))

theorem chkE_spec {nd P : Nat} (h : chkE nd P = true) : ∀ c < 256 * nd, ex (fw 16 P c) ≤ 140 := by
  intro c hc
  unfold chkE at h
  simp only [Nat.beq_eq] at h
  rw [cs_eq] at h
  exact lE_zero (Finset.sum_eq_zero_iff.mp h c (Finset.mem_range.mpr hc))

/-- a sum of zeros and ones over a range is at most its length -/
theorem sum_ite_le {n : Nat} {p : Nat → Prop} [DecidablePred p] :
    ∑ c ∈ Finset.range n, (if p c then (0:ℕ) else 1) ≤ n := by
  calc ∑ c ∈ Finset.range n, (if p c then (0:ℕ) else 1) ≤ ∑ _c ∈ Finset.range n, 1 :=
        Finset.sum_le_sum fun c _ => by split_ifs <;> omega
    _ = n := by simp

theorem sum_ite_le' {n : Nat} {p : Nat → Prop} [DecidablePred p] :
    ∑ c ∈ Finset.range n, (if p c then (1:ℕ) else 0) ≤ n := by
  calc ∑ c ∈ Finset.range n, (if p c then (1:ℕ) else 0) ≤ ∑ _c ∈ Finset.range n, 1 :=
        Finset.sum_le_sum fun c _ => by split_ifs <;> omega
    _ = n := by simp

theorem chkS_spec {K Dn nd N P a g : Nat} (hnd : nd ≤ 256) (h : chkS K Dn nd N P a g = true) :
    (∀ c < 256 * nd, ex (fw 16 P c) ≤ 140) ∧
    (∑ c ∈ Finset.range (256 * nd), magOf (fw 16 P c) * magOf (fw 16 N c) * (magOf (fw 16 P c) * magOf (fw 16 N c))) *
      2 ^ (2 * K) ≤ a * a * 2 ^ 532 ∧
    33 * a * Dn + 32 * 2 ^ K ≤ 32 * g ∧ g ≤ 2 ^ (40 + K) := by
  unfold chkS verS sqOk at h
  rw [cs_eq] at h
  have hsplit : ∑ c ∈ Finset.range (256 * nd), lS (fw 16 P c) (fw 16 N c) =
      (∑ c ∈ Finset.range (256 * nd), (if ex (fw 16 P c) ≤ 140 then 0 else 1)) + 2 ^ 512 *
        (∑ c ∈ Finset.range (256 * nd), magOf (fw 16 P c) * magOf (fw 16 N c) * (magOf (fw 16 P c) * magOf (fw 16 N c))) := by
    unfold lS; rw [Finset.sum_add_distrib, Finset.mul_sum]
  rw [hsplit] at h
  generalize hBs : ∑ c ∈ Finset.range (256 * nd), (if ex (fw 16 P c) ≤ 140 then 0 else 1) = Bs at h
  generalize hSs : ∑ c ∈ Finset.range (256 * nd), magOf (fw 16 P c) * magOf (fw 16 N c) *
    (magOf (fw 16 P c) * magOf (fw 16 N c)) = Ss at h
  have hB1 : Bs < 2 ^ 512 := by
    rw [← hBs]; refine lt_of_le_of_lt sum_ite_le ?_
    calc 256 * nd ≤ 256 * 256 := Nat.mul_le_mul_left _ hnd
      _ = 2 ^ 16 := by norm_num
      _ < 2 ^ 512 := Nat.pow_lt_pow_right (by norm_num) (by norm_num)
  have p1 : (Bs + 2 ^ 512 * Ss) % 2 ^ 512 = Bs := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hB1]
  have p2 : (Bs + 2 ^ 512 * Ss) / 2 ^ 512 = Ss := by
    rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hB1, zero_add]
  rw [p1, p2] at h
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
  refine ⟨fun c hc => ?_, h1, h2, h3⟩
  rw [← hBs] at h0
  exact ite_zero (Finset.sum_eq_zero_iff.mp h0 c (Finset.mem_range.mpr hc))

theorem chkW_spec {K B c1 lim ww nw W P : Nat} (hww : ww ≤ 128) (hnw : nw ≤ 64) (h : chkW K B c1 lim ww nw W P = true) :
    (∀ c < 256 * nw, ex (fw 16 P c) ≠ 255) ∧
    c1 * (∑ c ∈ Finset.range (256 * nw), magOf (fw 16 P c) * fw ww W c) + 32 * 2 ^ (133 + K) ≤ 32 * B * 2 ^ 133 ∧
    ∑ c ∈ Finset.range (256 * nw), magOf (fw 16 P c) ≤ lim := by
  unfold chkW verW at h
  rw [cs_eq] at h
  have hsplit : ∑ c ∈ Finset.range (256 * nw), lW (fw 16 P c) (fw ww W c) =
      (∑ c ∈ Finset.range (256 * nw), (if ex (fw 16 P c) = 255 then 1 else 0)) + 2 ^ 512 *
        ((∑ c ∈ Finset.range (256 * nw), magOf (fw 16 P c) * fw ww W c) + 2 ^ 512 *
          (∑ c ∈ Finset.range (256 * nw), magOf (fw 16 P c))) := by
    unfold lW; rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsplit] at h
  generalize hBs : ∑ c ∈ Finset.range (256 * nw), (if ex (fw 16 P c) = 255 then 1 else 0) = Bs at h
  generalize hNs : ∑ c ∈ Finset.range (256 * nw), magOf (fw 16 P c) * fw ww W c = Ns at h
  generalize hAs : ∑ c ∈ Finset.range (256 * nw), magOf (fw 16 P c) = As at h
  have hB1 : Bs < 2 ^ 512 := by
    rw [← hBs]; refine lt_of_le_of_lt sum_ite_le' ?_
    calc 256 * nw ≤ 256 * 64 := Nat.mul_le_mul_left _ hnw
      _ = 2 ^ 14 := by norm_num
      _ < 2 ^ 512 := Nat.pow_lt_pow_right (by norm_num) (by norm_num)
  have hN1 : Ns < 2 ^ 512 := by
    rw [← hNs]
    have hterm : ∀ c ∈ Finset.range (256 * nw), magOf (fw 16 P c) * fw ww W c ≤ 2 ^ 262 * 2 ^ 128 := by
      intro c _
      exact Nat.mul_le_mul (magOf_lt _).le ((fw_lt ww W c).le.trans (Nat.pow_le_pow_right (by norm_num) hww))
    calc ∑ c ∈ Finset.range (256 * nw), magOf (fw 16 P c) * fw ww W c ≤ ∑ _c ∈ Finset.range (256 * nw), 2 ^ 262 * 2 ^ 128 :=
          Finset.sum_le_sum hterm
      _ = 256 * nw * (2 ^ 262 * 2 ^ 128) := by simp
      _ ≤ 256 * 64 * (2 ^ 262 * 2 ^ 128) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hnw)
      _ = 2 ^ 404 := by rw [show (256 * 64 : ℕ) = 2 ^ 14 by norm_num, ← pow_add, ← pow_add]
      _ < 2 ^ 512 := Nat.pow_lt_pow_right (by norm_num) (by norm_num)
  have p1 : (Bs + 2 ^ 512 * (Ns + 2 ^ 512 * As)) % 2 ^ 512 = Bs := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hB1]
  have p2 : (Bs + 2 ^ 512 * (Ns + 2 ^ 512 * As)) / 2 ^ 512 % 2 ^ 512 = Ns := by
    rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hB1, zero_add, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hN1]
  have p3 : (Bs + 2 ^ 512 * (Ns + 2 ^ 512 * As)) / 2 ^ 1024 = As := by
    rw [show (2:ℕ) ^ 1024 = 2 ^ 512 * 2 ^ 512 by rw [← pow_add], ← Nat.div_div_eq_div_mul,
      Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hB1, zero_add,
      Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hN1, zero_add]
  rw [p1, p2, p3] at h
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  refine ⟨fun c hc => ?_, h1, h2⟩
  rw [← hBs] at h0
  exact ite_zero' (Finset.sum_eq_zero_iff.mp h0 c (Finset.mem_range.mpr hc))

theorem hhOk_spec {K GG GU HH : Nat} : ∀ n, hhOk K GG GU HH n = true → ∀ j < n,
    33 * (fw 64 GG j + 2 ^ K) * fw 64 GU j + 32 * 2 ^ (2 * K) ≤ 32 * fw 128 HH j * 2 ^ K ∧ fw 128 HH j ≤ 2 ^ (80 + K)
  | 0, _, j, hj => absurd hj (by omega)
  | n + 1, h, j, hj => by
    simp only [hhOk, Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
    · exact hhOk_spec n h3 j hj
    · rw [hj]; exact ⟨h1, h2⟩

theorem weOk_spec {rep hd WE GV : Nat} : ∀ n, weOk rep hd WE GV n = true → ∀ t < n,
    fw 64 WE t = fw 64 GV (t / hd / rep * hd + t % hd)
  | 0, _, t, ht => absurd ht (by omega)
  | n + 1, h, t, ht => by
    simp only [weOk, Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨h1, h2⟩ := h
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | ht
    · exact weOk_spec n h2 t ht
    · rw [ht]; exact h1

/-! ### lists and tables of rows -/

theorem allIx_spec {p : Nat → Nat → Bool} : ∀ (L : List Nat) (b : Nat), allIx p b L = true →
    ∀ i < L.length, p (b + i) (L.getD i 0) = true
  | [], _, _, i, hi => absurd hi (by simp)
  | P :: Ps, b, h, i, hi => by
    simp only [allIx, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ i =>
      have hi' : i < Ps.length := by simp at hi; omega
      have := allIx_spec Ps (b + 1) h.2 i hi'
      rw [show b + 1 + i = b + (i + 1) by omega] at this
      simpa using this

theorem tblIx_ok {p : Nat → Nat → Bool} {R n : Nat} {chunks : List (List Nat)} (hR : 0 < R) (hlen : n ≤ R * chunks.length)
    (h : AllIdx (fun k L => allIx p (R * k) L = true ∧ min R (n - R * k) ≤ L.length) 0 chunks)
    (t : Nat) (ht : t < n) : p t (tblRow chunks R t) = true := by
  have hk : t / R < chunks.length := by
    rw [Nat.div_lt_iff_lt_mul hR]; rw [Nat.mul_comm] at hlen; omega
  obtain ⟨h1, h2⟩ := AllIdx.get chunks 0 h (t / R) hk
  rw [zero_add] at h1 h2
  have hmod : t % R < R := Nat.mod_lt _ hR
  have hdm : R * (t / R) + t % R = t := Nat.div_add_mod t R
  have hi : t % R < (chunks.getD (t / R) []).length := by
    refine lt_of_lt_of_le ?_ h2
    rw [lt_min_iff]; exact ⟨hmod, by omega⟩
  have := allIx_spec _ _ h1 (t % R) hi
  rw [hdm] at this
  exact this

/-! ### the layer of the checkpoint -/

/-- head h of Qwen3-0.6B uses key/value group h / 2 -/
def grp6 : Fin 16 → Fin 8 := fun h => ⟨h.val / 2, by omega⟩

/-- position of an entry of a head: first or second half, rotary pair -/
def hix (f : HD 64) : Nat := f.1.val * 64 + f.2.val

theorem hix_lt (f : HD 64) : hix f < 128 := by
  unfold hix; have := f.1.isLt; have := f.2.isLt; omega

/-- the layer built from the stored norm weights and the chunks of stored rows (128 rows to a chunk, 64 for the output rows, 32 for
the down rows); query row h * 128 + hix f is entry f of head h, as in the checkpoint's q_proj, k_proj, v_proj and o_proj -/
def layerOf (n1 n2 qn kn : Nat) (QC KC VC OC GC UC DC : List (List Nat)) : Layer 1024 16 8 64 3072 where
  n1 := fun c => ent n1 c.val
  q := fun i c => ent (tblRow QC 128 (i.1.val * 128 + hix i.2)) c.val
  k := fun i c => ent (tblRow KC 128 (i.1.val * 128 + hix i.2)) c.val
  v := fun i c => ent (tblRow VC 128 (i.1.val * 128 + hix i.2)) c.val
  o := fun c i => ent (tblRow OC 64 c.val) (i.1.val * 128 + hix i.2)
  qn := fun f => ent qn (hix f)
  kn := fun f => ent kn (hix f)
  n2 := fun c => ent n2 c.val
  g := fun j c => ent (tblRow GC 128 j.val) c.val
  u := fun j c => ent (tblRow UC 128 j.val) c.val
  dn := fun c j => ent (tblRow DC 32 c.val) j.val

/-- the positions of the heads' entries are the numbers below 2048 -/
def qe : Fin 16 × HD 64 ≃ Fin 2048 where
  toFun i := ⟨i.1.val * 128 + hix i.2, by have := hix_lt i.2; have := i.1.isLt; omega⟩
  invFun t := (⟨t.val / 128, by have := t.isLt; omega⟩, (⟨t.val % 128 / 64, by omega⟩, ⟨t.val % 64, by omega⟩))
  left_inv := by
    rintro ⟨h, s, k⟩
    have := h.isLt; have := s.isLt; have := k.isLt
    refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) <;> simp only [hix] <;> omega
  right_inv := by
    intro t
    have := t.isLt
    refine Fin.ext ?_
    simp only [hix]
    omega

theorem sum_heads (f : Nat → ℝ) : ∑ i : Fin 16 × HD 64, f (i.1.val * 128 + hix i.2) = ∑ t ∈ Finset.range 2048, f t := by
  rw [← Fin.sum_univ_eq_sum_range f 2048]
  exact Fintype.sum_equiv qe _ _ (fun i => rfl)

/-! ### real numbers from whole numbers -/

theorem sq_bound {S a K : Nat} (h : S * 2 ^ (2 * K) ≤ a * a * 2 ^ 532) :
    (S : ℝ) * (2:ℝ) ^ (-532:ℤ) ≤ ((a : ℝ) / 2 ^ K) ^ 2 := by
  have h1 : (S : ℝ) * 2 ^ (2 * K) ≤ (a : ℝ) * a * 2 ^ 532 := by exact_mod_cast h
  have h2 : (2:ℝ) ^ 532 * (2:ℝ) ^ (-532:ℤ) = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]; norm_num
  have hK : (0:ℝ) < 2 ^ K := by positivity
  rw [div_pow, le_div_iff₀ (by positivity)]
  have e : ((2:ℝ) ^ K) ^ 2 = 2 ^ (2 * K) := by rw [← pow_mul, mul_comm]
  rw [e]
  calc (S : ℝ) * (2:ℝ) ^ (-532:ℤ) * 2 ^ (2 * K) = ((S : ℝ) * 2 ^ (2 * K)) * (2:ℝ) ^ (-532:ℤ) := by ring
    _ ≤ ((a : ℝ) * a * 2 ^ 532) * (2:ℝ) ^ (-532:ℤ) := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (a : ℝ) ^ 2 := by rw [mul_assoc, h2]; ring

theorem lin_bound {a g Dn K : Nat} (h : 33 * a * Dn + 32 * 2 ^ K ≤ 32 * g) :
    33 / 32 * ((a : ℝ) / 2 ^ K * Dn) + 1 ≤ (g : ℝ) / 2 ^ K := by
  have h1 : (33 : ℝ) * a * Dn + 32 * 2 ^ K ≤ 32 * g := by exact_mod_cast h
  have hK : (0:ℝ) < 2 ^ K := by positivity
  rw [le_div_iff₀ hK]
  have e : (33 / 32 * ((a : ℝ) / 2 ^ K * Dn) + 1) * 2 ^ K = ((33 : ℝ) * a * Dn + 32 * 2 ^ K) / 32 := by
    field_simp
  rw [e]; linarith

theorem hh_bound {gg gu hh K : Nat} (h : 33 * (gg + 2 ^ K) * gu + 32 * 2 ^ (2 * K) ≤ 32 * hh * 2 ^ K) :
    33 / 32 * (((gg : ℝ) / 2 ^ K + 1) * ((gu : ℝ) / 2 ^ K)) + 1 ≤ (hh : ℝ) / 2 ^ K := by
  have h1 : (33 : ℝ) * (gg + 2 ^ K) * gu + 32 * 2 ^ (2 * K) ≤ 32 * hh * 2 ^ K := by exact_mod_cast h
  have hK : (0:ℝ) < 2 ^ K := by positivity
  have e2 : (2:ℝ) ^ (2 * K) = 2 ^ K * 2 ^ K := by rw [two_mul, pow_add]
  rw [e2] at h1
  rw [le_div_iff₀ hK]
  have e : (33 / 32 * (((gg : ℝ) / 2 ^ K + 1) * ((gu : ℝ) / 2 ^ K)) + 1) * 2 ^ K =
      ((33 : ℝ) * (gg + 2 ^ K) * gu + 32 * (2 ^ K * 2 ^ K)) / (32 * 2 ^ K) := by
    field_simp
  rw [e, div_le_iff₀ (by positivity)]
  nlinarith

theorem cap_bound {g K n : Nat} (h : g ≤ 2 ^ (n + K)) : (g : ℝ) / 2 ^ K ≤ 2 ^ n := by
  have h1 : (g : ℝ) ≤ 2 ^ (n + K) := by exact_mod_cast h
  rw [div_le_iff₀ (by positivity), ← pow_add]; exact h1

/-- the output and down rows: `c1/32 * (N 2^-133 2^-K) + 1 <= B 2^-K` from the whole-number test -/
theorem w_bound {c1 N B K : Nat} (h : c1 * N + 32 * 2 ^ (133 + K) ≤ 32 * B * 2 ^ 133) :
    (c1 : ℝ) / 32 * ((N : ℝ) * (2:ℝ) ^ (-133:ℤ) / 2 ^ K) + 1 ≤ (B : ℝ) / 2 ^ K := by
  have h1 : (c1 : ℝ) * N + 32 * 2 ^ (133 + K) ≤ 32 * B * 2 ^ 133 := by exact_mod_cast h
  have hK : (0:ℝ) < 2 ^ K := by positivity
  have h133 : (2:ℝ) ^ 133 * (2:ℝ) ^ (-133:ℤ) = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]; norm_num
  rw [pow_add] at h1
  rw [le_div_iff₀ hK]
  have e : ((c1 : ℝ) / 32 * ((N : ℝ) * (2:ℝ) ^ (-133:ℤ) / 2 ^ K) + 1) * 2 ^ K =
      ((c1 : ℝ) * N * (2:ℝ) ^ (-133:ℤ) + 32 * 2 ^ K) / 32 := by
    field_simp
  rw [e, div_le_iff₀ (by norm_num : (0:ℝ) < 32)]
  have h2 : ((c1 : ℝ) * N + 32 * (2 ^ 133 * 2 ^ K)) * (2:ℝ) ^ (-133:ℤ) ≤ (32 * B * 2 ^ 133) * (2:ℝ) ^ (-133:ℤ) :=
    mul_le_mul_of_nonneg_right h1 (by positivity)
  have e3 : ((c1 : ℝ) * N + 32 * (2 ^ 133 * 2 ^ K)) * (2:ℝ) ^ (-133:ℤ) = (c1 : ℝ) * N * (2:ℝ) ^ (-133:ℤ) + 32 * 2 ^ K := by
    have : (2:ℝ) ^ 133 * 2 ^ K * (2:ℝ) ^ (-133:ℤ) = 2 ^ K := by rw [mul_comm ((2:ℝ) ^ 133), mul_assoc, h133, mul_one]
    rw [add_mul, mul_assoc 32, this]
  have e4 : (32 * (B : ℝ) * 2 ^ 133) * (2:ℝ) ^ (-133:ℤ) = 32 * B := by rw [mul_assoc, h133, mul_one]
  rw [e3, e4] at h2
  linarith

/-! ### the theorem -/

/-- the certificate numbers of the value rows, as real numbers -/
noncomputable def rvF (K A : Nat) : Fin 8 × HD 64 → ℝ := fun i => (fw 64 A (i.1.val * 128 + hix i.2) : ℝ) / 2 ^ K
/-- the certificate numbers of the hidden units, as real numbers -/
noncomputable def rjF (K w A : Nat) : Fin 3072 → ℝ := fun j => (fw w A j.val : ℝ) / 2 ^ K

/-- what the kernel checked for one layer -/
structure LayerOK (K Dn B n1 n2 qn kn AV GV WE AG GG AU GU HH : Nat) (QC KC VC OC GC UC DC : List (List Nat)) : Prop where
  hQl : 2048 ≤ 128 * QC.length
  hKl : 1024 ≤ 128 * KC.length
  hVl : 1024 ≤ 128 * VC.length
  hOl : 1024 ≤ 64 * OC.length
  hGl : 3072 ≤ 128 * GC.length
  hUl : 3072 ≤ 128 * UC.length
  hDl : 1024 ≤ 32 * DC.length
  hQ : AllIdx (fun k L => allIx (pE 4) (128 * k) L = true ∧ min 128 (2048 - 128 * k) ≤ L.length) 0 QC
  hK : AllIdx (fun k L => allIx (pE 4) (128 * k) L = true ∧ min 128 (1024 - 128 * k) ≤ L.length) 0 KC
  hV : AllIdx (fun k L => allIx (pS K Dn 4 n1 AV GV) (128 * k) L = true ∧ min 128 (1024 - 128 * k) ≤ L.length) 0 VC
  hO : AllIdx (fun k L => allIx (pW K B 66 (2 ^ 173) 64 8 WE) (64 * k) L = true ∧ min 64 (1024 - 64 * k) ≤ L.length) 0 OC
  hG : AllIdx (fun k L => allIx (pS K Dn 4 n2 AG GG) (128 * k) L = true ∧ min 128 (3072 - 128 * k) ≤ L.length) 0 GC
  hU : AllIdx (fun k L => allIx (pS K Dn 4 n2 AU GU) (128 * k) L = true ∧ min 128 (3072 - 128 * k) ≤ L.length) 0 UC
  hD : AllIdx (fun k L => allIx (pW K B 33 (2 ^ 153) 128 12 HH) (32 * k) L = true ∧ min 32 (1024 - 32 * k) ≤ L.length) 0 DC
  hhh : hhOk K GG GU HH 3072 = true
  hwe : weOk 2 128 WE GV 2048 = true
  hn : vecOkC 146 4 n1 = true ∧ vecOkC 146 4 n2 = true ∧ vecOk 146 7 qn = true ∧ vecOk 146 7 kn = true
  hDn : 1024 ≤ Dn * Dn

set_option maxHeartbeats 2000000 in
theorem layer_rowbd {K Dn B n1 n2 qn kn AV GV WE AG GG AU GU HH : Nat} {QC KC VC OC GC UC DC : List (List Nat)}
    (hok : LayerOK K Dn B n1 n2 qn kn AV GV WE AG GG AU GU HH QC KC VC OC GC UC DC) :
    RowBdW (layerOf n1 n2 qn kn QC KC VC OC GC UC DC) (rvF K AV) (rjF K 64 AG) (rjF K 64 AU) := by
  obtain ⟨hQl, hKl, hVl, hOl, hGl, hUl, hDl, hQ, hK, hV, hO, hG, hU, hD, hhh, hwe, hn, hDn⟩ := hok
  -- every row passes
  have rQ := fun t (ht : t < 2048) => chkE_spec (tblIx_ok (p := pE 4) (by norm_num) hQl hQ t ht)
  have rK := fun t (ht : t < 1024) => chkE_spec (tblIx_ok (p := pE 4) (by norm_num) hKl hK t ht)
  have rV := fun t (ht : t < 1024) => chkS_spec (by norm_num) (tblIx_ok (p := pS K Dn 4 n1 AV GV) (by norm_num) hVl hV t ht)
  have rG := fun t (ht : t < 3072) => chkS_spec (by norm_num) (tblIx_ok (p := pS K Dn 4 n2 AG GG) (by norm_num) hGl hG t ht)
  have rU := fun t (ht : t < 3072) => chkS_spec (by norm_num) (tblIx_ok (p := pS K Dn 4 n2 AU GU) (by norm_num) hUl hU t ht)
  have rO := fun t (ht : t < 1024) => chkW_spec (by norm_num) (by norm_num)
    (tblIx_ok (p := pW K B 66 (2 ^ 173) 64 8 WE) (by norm_num) hOl hO t ht)
  have rD := fun t (ht : t < 1024) => chkW_spec (by norm_num) (by norm_num)
    (tblIx_ok (p := pW K B 33 (2 ^ 153) 128 12 HH) (by norm_num) hDl hD t ht)
  have hH := hhOk_spec 3072 hhh
  have hW := weOk_spec 2048 hwe
  obtain ⟨hn1, hn2, hqn, hkn⟩ := hn
  have en1 := vecOkC_spec hn1; have en2 := vecOkC_spec hn2; have eqn := vecOk_spec hqn; have ekn := vecOk_spec hkn
  have hiq : ∀ i : Fin 16 × HD 64, i.1.val * 128 + hix i.2 < 2048 := fun i => by have := hix_lt i.2; have := i.1.isLt; omega
  have hiv : ∀ i : Fin 8 × HD 64, i.1.val * 128 + hix i.2 < 1024 := fun i => by have := hix_lt i.2; have := i.1.isLt; omega
  have hK0 : (0:ℝ) < 2 ^ K := by positivity
  -- the weights
  refine ⟨fun c => ?_, fun c => ?_, fun f => ?_, fun f => ?_, fun i c => ?_, fun i c => ?_, fun i c => ?_, fun c i => ?_,
    fun j c => ?_, fun j c => ?_, fun c j => ?_, fun i => ?_, fun j => ?_, fun j => ?_⟩
  · have := en1 c.val (by have := c.isLt; omega)
    exact ⟨fin_of_ex this (by norm_num), abs_ent_le this (by norm_num)⟩
  · have := en2 c.val (by have := c.isLt; omega)
    exact ⟨fin_of_ex this (by norm_num), abs_ent_le this (by norm_num)⟩
  · have := eqn (hix f) (by have := hix_lt f; norm_num; omega)
    exact ⟨fin_of_ex this (by norm_num), abs_ent_le this (by norm_num)⟩
  · have := ekn (hix f) (by have := hix_lt f; norm_num; omega)
    exact ⟨fin_of_ex this (by norm_num), abs_ent_le this (by norm_num)⟩
  · have := rQ _ (hiq i) c.val (by have := c.isLt; omega)
    exact ⟨fin_of_ex this (by norm_num), abs_ent_le this (by norm_num)⟩
  · have := rK _ (hiv i) c.val (by have := c.isLt; omega)
    exact ⟨fin_of_ex this (by norm_num), abs_ent_le this (by norm_num)⟩
  · have := (rV _ (hiv i)).1 c.val (by have := c.isLt; omega)
    exact ⟨fin_of_ex this (by norm_num), abs_ent_le this (by norm_num)⟩
  · exact fin_ent ((rO c.val c.isLt).1 _ (by have := hiq i; omega))
  · have := (rG j.val j.isLt).1 c.val (by have := c.isLt; omega)
    exact ⟨fin_of_ex this (by norm_num), abs_ent_le this (by norm_num)⟩
  · have := (rU j.val j.isLt).1 c.val (by have := c.isLt; omega)
    exact ⟨fin_of_ex this (by norm_num), abs_ent_le this (by norm_num)⟩
  · exact fin_ent ((rD c.val c.isLt).1 j.val (by have := j.isLt; omega))
  · -- value rows: the sum of squares
    have h1 := (rV _ (hiv i)).2.1
    show ∑ c : Fin 1024, ((ent (tblRow VC 128 (i.1.val * 128 + hix i.2)) c.val).val * (ent n1 c.val).val) ^ 2 ≤ _
    rw [Finset.sum_congr rfl fun c _ => sq_ent _ _ c.val, ← Finset.sum_mul,
      Fin.sum_univ_eq_sum_range (fun c => ((magOf (fw 16 (tblRow VC 128 (i.1.val * 128 + hix i.2)) c) * magOf (fw 16 n1 c) *
        (magOf (fw 16 (tblRow VC 128 (i.1.val * 128 + hix i.2)) c) * magOf (fw 16 n1 c)) : ℕ) : ℝ)) 1024]
    rw [← Nat.cast_sum]
    exact sq_bound h1
  · have h1 := (rG j.val j.isLt).2.1
    show ∑ c : Fin 1024, ((ent (tblRow GC 128 j.val) c.val).val * (ent n2 c.val).val) ^ 2 ≤ _
    rw [Finset.sum_congr rfl fun c _ => sq_ent _ _ c.val, ← Finset.sum_mul,
      Fin.sum_univ_eq_sum_range (fun c => ((magOf (fw 16 (tblRow GC 128 j.val) c) * magOf (fw 16 n2 c) *
        (magOf (fw 16 (tblRow GC 128 j.val) c) * magOf (fw 16 n2 c)) : ℕ) : ℝ)) 1024]
    rw [← Nat.cast_sum]
    exact sq_bound h1
  · have h1 := (rU j.val j.isLt).2.1
    show ∑ c : Fin 1024, ((ent (tblRow UC 128 j.val) c.val).val * (ent n2 c.val).val) ^ 2 ≤ _
    rw [Finset.sum_congr rfl fun c _ => sq_ent _ _ c.val, ← Finset.sum_mul,
      Fin.sum_univ_eq_sum_range (fun c => ((magOf (fw 16 (tblRow UC 128 j.val) c) * magOf (fw 16 n2 c) *
        (magOf (fw 16 (tblRow UC 128 j.val) c) * magOf (fw 16 n2 c)) : ℕ) : ℝ)) 1024]
    rw [← Nat.cast_sum]
    exact sq_bound h1

set_option maxHeartbeats 2000000 in
theorem layer_rowar {K Dn B n1 n2 qn kn AV GV WE AG GG AU GU HH : Nat} {QC KC VC OC GC UC DC : List (List Nat)}
    (hok : LayerOK K Dn B n1 n2 qn kn AV GV WE AG GG AU GU HH QC KC VC OC GC UC DC) :
    RowArW grp6 (layerOf n1 n2 qn kn QC KC VC OC GC UC DC) Dn (rvF K AV) (rvF K GV) (rjF K 64 AG) (rjF K 64 AU) (rjF K 64 GG)
      (rjF K 64 GU) (rjF K 128 HH) ((B : ℝ) / 2 ^ K) := by
  obtain ⟨hQl, hKl, hVl, hOl, hGl, hUl, hDl, hQ, hK, hV, hO, hG, hU, hD, hhh, hwe, hn, hDn⟩ := hok
  -- every row passes
  have rQ := fun t (ht : t < 2048) => chkE_spec (tblIx_ok (p := pE 4) (by norm_num) hQl hQ t ht)
  have rK := fun t (ht : t < 1024) => chkE_spec (tblIx_ok (p := pE 4) (by norm_num) hKl hK t ht)
  have rV := fun t (ht : t < 1024) => chkS_spec (by norm_num) (tblIx_ok (p := pS K Dn 4 n1 AV GV) (by norm_num) hVl hV t ht)
  have rG := fun t (ht : t < 3072) => chkS_spec (by norm_num) (tblIx_ok (p := pS K Dn 4 n2 AG GG) (by norm_num) hGl hG t ht)
  have rU := fun t (ht : t < 3072) => chkS_spec (by norm_num) (tblIx_ok (p := pS K Dn 4 n2 AU GU) (by norm_num) hUl hU t ht)
  have rO := fun t (ht : t < 1024) => chkW_spec (by norm_num) (by norm_num)
    (tblIx_ok (p := pW K B 66 (2 ^ 173) 64 8 WE) (by norm_num) hOl hO t ht)
  have rD := fun t (ht : t < 1024) => chkW_spec (by norm_num) (by norm_num)
    (tblIx_ok (p := pW K B 33 (2 ^ 153) 128 12 HH) (by norm_num) hDl hD t ht)
  have hH := hhOk_spec 3072 hhh
  have hW := weOk_spec 2048 hwe
  obtain ⟨hn1, hn2, hqn, hkn⟩ := hn
  have en1 := vecOkC_spec hn1; have en2 := vecOkC_spec hn2; have eqn := vecOk_spec hqn; have ekn := vecOk_spec hkn
  have hiq : ∀ i : Fin 16 × HD 64, i.1.val * 128 + hix i.2 < 2048 := fun i => by have := hix_lt i.2; have := i.1.isLt; omega
  have hiv : ∀ i : Fin 8 × HD 64, i.1.val * 128 + hix i.2 < 1024 := fun i => by have := hix_lt i.2; have := i.1.isLt; omega
  have hK0 : (0:ℝ) < 2 ^ K := by positivity
  -- the arithmetic
  refine ⟨?_, by positivity, fun i => div_nonneg (Nat.cast_nonneg _) (by positivity),
    fun j => div_nonneg (Nat.cast_nonneg _) (by positivity), fun j => div_nonneg (Nat.cast_nonneg _) (by positivity),
    fun i => lin_bound (rV _ (hiv i)).2.2.1, fun j => lin_bound (rG j.val j.isLt).2.2.1,
    fun j => lin_bound (rU j.val j.isLt).2.2.1, fun j => hh_bound (hH j.val j.isLt).1, fun c => ?_, fun c => ?_,
    fun i => cap_bound (rV _ (hiv i)).2.2.2, fun j => cap_bound (rG j.val j.isLt).2.2.2,
    fun j => cap_bound (rU j.val j.isLt).2.2.2, fun j => cap_bound (hH j.val j.isLt).2, fun c => ?_, fun c => ?_⟩
  · show ((1024 : ℕ) : ℝ) ≤ (Dn : ℝ) ^ 2
    rw [sq]; exact_mod_cast hDn
  · -- output rows
    obtain ⟨-, h2, -⟩ := rO c.val c.isLt
    rw [show (256 * 8 : ℕ) = 2048 from rfl] at h2
    have hw : ∀ i : Fin 16 × HD 64, fw 64 WE (i.1.val * 128 + hix i.2) =
        fw 64 GV ((grp6 i.1).val * 128 + hix i.2) := by
      intro i
      rw [hW _ (hiq i)]
      have := hix_lt i.2
      congr 1
      simp only [grp6]
      have e1 : (i.1.val * 128 + hix i.2) / 128 = i.1.val := by omega
      have e2 : (i.1.val * 128 + hix i.2) % 128 = hix i.2 := by omega
      rw [e1, e2]
    have e : ∑ i : Fin 16 × HD 64, |((layerOf n1 n2 qn kn QC KC VC OC GC UC DC).o c i).val| * (2 * rvF K GV (grp6 i.1, i.2)) =
        2 * (((∑ t ∈ Finset.range 2048, magOf (fw 16 (tblRow OC 64 c.val) t) * fw 64 WE t : ℕ) : ℝ) * (2:ℝ) ^ (-133:ℤ) / 2 ^ K) := by
      have e0 : ∀ i : Fin 16 × HD 64, |((layerOf n1 n2 qn kn QC KC VC OC GC UC DC).o c i).val| * (2 * rvF K GV (grp6 i.1, i.2)) =
          (fun t => 2 * (((magOf (fw 16 (tblRow OC 64 c.val) t) * fw 64 WE t : ℕ) : ℝ) * (2:ℝ) ^ (-133:ℤ) / 2 ^ K))
            (i.1.val * 128 + hix i.2) := by
        intro i
        show |(ent (tblRow OC 64 c.val) (i.1.val * 128 + hix i.2)).val| *
          (2 * ((fw 64 GV ((grp6 i.1).val * 128 + hix i.2) : ℝ) / 2 ^ K)) = _
        rw [abs_val_ent, ← hw i]
        push_cast; ring
      rw [Finset.sum_congr rfl fun i _ => e0 i]
      rw [sum_heads (fun t => 2 * (((magOf (fw 16 (tblRow OC 64 c.val) t) * fw 64 WE t : ℕ) : ℝ) * (2:ℝ) ^ (-133:ℤ) / 2 ^ K))]
      rw [← Finset.mul_sum, ← Finset.sum_div, ← Finset.sum_mul, Nat.cast_sum]
    rw [e]
    have := w_bound h2
    rw [Nat.cast_ofNat] at this
    linarith
  · -- down rows
    obtain ⟨-, h2, -⟩ := rD c.val c.isLt
    rw [show (256 * 12 : ℕ) = 3072 from rfl] at h2
    have e : ∑ j : Fin 3072, |((layerOf n1 n2 qn kn QC KC VC OC GC UC DC).dn c j).val| * rjF K 128 HH j =
        ((∑ t ∈ Finset.range 3072, magOf (fw 16 (tblRow DC 32 c.val) t) * fw 128 HH t : ℕ) : ℝ) * (2:ℝ) ^ (-133:ℤ) / 2 ^ K := by
      have e0 : ∀ j : Fin 3072, |((layerOf n1 n2 qn kn QC KC VC OC GC UC DC).dn c j).val| * rjF K 128 HH j =
          (fun t => (((magOf (fw 16 (tblRow DC 32 c.val) t) * fw 128 HH t : ℕ) : ℝ) * (2:ℝ) ^ (-133:ℤ) / 2 ^ K)) j.val := by
        intro j
        show |(ent (tblRow DC 32 c.val) j.val).val| * ((fw 128 HH j.val : ℝ) / 2 ^ K) = _
        rw [abs_val_ent]; push_cast; ring
      rw [Finset.sum_congr rfl fun j _ => e0 j]
      rw [Fin.sum_univ_eq_sum_range
        (fun t => (((magOf (fw 16 (tblRow DC 32 c.val) t) * fw 128 HH t : ℕ) : ℝ) * (2:ℝ) ^ (-133:ℤ) / 2 ^ K)) 3072]
      rw [← Finset.sum_div, ← Finset.sum_mul, Nat.cast_sum]
    rw [e]
    have := w_bound h2
    rw [Nat.cast_ofNat] at this
    linarith
  · -- sizes of the output rows
    obtain ⟨-, -, h3⟩ := rO c.val c.isLt
    rw [show (256 * 8 : ℕ) = 2048 from rfl] at h3
    have e : ∑ i : Fin 16 × HD 64, |((layerOf n1 n2 qn kn QC KC VC OC GC UC DC).o c i).val| =
        (∑ t ∈ Finset.range 2048, magOf (fw 16 (tblRow OC 64 c.val) t) : ℕ) * (2:ℝ) ^ (-133:ℤ) := by
      have e0 : ∀ i : Fin 16 × HD 64, |((layerOf n1 n2 qn kn QC KC VC OC GC UC DC).o c i).val| =
          (fun t => (magOf (fw 16 (tblRow OC 64 c.val) t) : ℝ) * (2:ℝ) ^ (-133:ℤ)) (i.1.val * 128 + hix i.2) := by
        intro i; exact abs_val_ent _ _
      rw [Finset.sum_congr rfl fun i _ => e0 i]
      rw [sum_heads (fun t => (magOf (fw 16 (tblRow OC 64 c.val) t) : ℝ) * (2:ℝ) ^ (-133:ℤ)), ← Finset.sum_mul, Nat.cast_sum]
    rw [e]
    have h4 : ((∑ t ∈ Finset.range 2048, magOf (fw 16 (tblRow OC 64 c.val) t) : ℕ) : ℝ) ≤ 2 ^ 173 := by exact_mod_cast h3
    have e2 : (2:ℝ) ^ 173 * (2:ℝ) ^ (-133:ℤ) = 2 ^ 40 := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]; norm_num
    rw [← e2]; exact mul_le_mul_of_nonneg_right h4 (by positivity)
  · -- sizes of the down rows
    obtain ⟨-, -, h3⟩ := rD c.val c.isLt
    rw [show (256 * 12 : ℕ) = 3072 from rfl] at h3
    have e : ∑ j : Fin 3072, |((layerOf n1 n2 qn kn QC KC VC OC GC UC DC).dn c j).val| =
        (∑ t ∈ Finset.range 3072, magOf (fw 16 (tblRow DC 32 c.val) t) : ℕ) * (2:ℝ) ^ (-133:ℤ) := by
      have e0 : ∀ j : Fin 3072, |((layerOf n1 n2 qn kn QC KC VC OC GC UC DC).dn c j).val| =
          (fun t => (magOf (fw 16 (tblRow DC 32 c.val) t) : ℝ) * (2:ℝ) ^ (-133:ℤ)) j.val := by
        intro j; exact abs_val_ent _ _
      rw [Finset.sum_congr rfl fun j _ => e0 j, Fin.sum_univ_eq_sum_range
        (fun t => (magOf (fw 16 (tblRow DC 32 c.val) t) : ℝ) * (2:ℝ) ^ (-133:ℤ)) 3072, ← Finset.sum_mul, Nat.cast_sum]
    rw [e]
    have h4 : ((∑ t ∈ Finset.range 3072, magOf (fw 16 (tblRow DC 32 c.val) t) : ℕ) : ℝ) ≤ 2 ^ 153 := by exact_mod_cast h3
    have e2 : (2:ℝ) ^ 153 * (2:ℝ) ^ (-133:ℤ) = 2 ^ 20 := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]; norm_num
    rw [← e2]; exact mul_le_mul_of_nonneg_right h4 (by positivity)


theorem layer_sound {K Dn B n1 n2 qn kn AV GV WE AG GG AU GU HH : Nat} {QC KC VC OC GC UC DC : List (List Nat)}
    (hQl : 2048 ≤ 128 * QC.length) (hKl : 1024 ≤ 128 * KC.length) (hVl : 1024 ≤ 128 * VC.length)
    (hOl : 1024 ≤ 64 * OC.length) (hGl : 3072 ≤ 128 * GC.length) (hUl : 3072 ≤ 128 * UC.length) (hDl : 1024 ≤ 32 * DC.length)
    (hQ : AllIdx (fun k L => allIx (pE 4) (128 * k) L = true ∧ min 128 (2048 - 128 * k) ≤ L.length) 0 QC)
    (hK : AllIdx (fun k L => allIx (pE 4) (128 * k) L = true ∧ min 128 (1024 - 128 * k) ≤ L.length) 0 KC)
    (hV : AllIdx (fun k L => allIx (pS K Dn 4 n1 AV GV) (128 * k) L = true ∧ min 128 (1024 - 128 * k) ≤ L.length) 0 VC)
    (hO : AllIdx (fun k L => allIx (pW K B 66 (2 ^ 173) 64 8 WE) (64 * k) L = true ∧ min 64 (1024 - 64 * k) ≤ L.length) 0 OC)
    (hG : AllIdx (fun k L => allIx (pS K Dn 4 n2 AG GG) (128 * k) L = true ∧ min 128 (3072 - 128 * k) ≤ L.length) 0 GC)
    (hU : AllIdx (fun k L => allIx (pS K Dn 4 n2 AU GU) (128 * k) L = true ∧ min 128 (3072 - 128 * k) ≤ L.length) 0 UC)
    (hD : AllIdx (fun k L => allIx (pW K B 33 (2 ^ 153) 128 12 HH) (32 * k) L = true ∧ min 32 (1024 - 32 * k) ≤ L.length) 0 DC)
    (hhh : hhOk K GG GU HH 3072 = true) (hwe : weOk 2 128 WE GV 2048 = true)
    (hn : vecOkC 146 4 n1 = true ∧ vecOkC 146 4 n2 = true ∧ vecOk 146 7 qn = true ∧ vecOk 146 7 kn = true)
    (hDn : 1024 ≤ Dn * Dn) :
    LayerCertW grp6 (layerOf n1 n2 qn kn QC KC VC OC GC UC DC) ((B : ℝ) / 2 ^ K) :=
  ⟨Dn, rvF K AV, rvF K GV, rjF K 64 AG, rjF K 64 AU, rjF K 64 GG, rjF K 64 GU, rjF K 128 HH,
    layer_rowbd ⟨hQl, hKl, hVl, hOl, hGl, hUl, hDl, hQ, hK, hV, hO, hG, hU, hD, hhh, hwe, hn, hDn⟩,
    layer_rowar ⟨hQl, hKl, hVl, hOl, hGl, hUl, hDl, hQ, hK, hV, hO, hG, hU, hD, hhh, hwe, hn, hDn⟩⟩

end CertL
