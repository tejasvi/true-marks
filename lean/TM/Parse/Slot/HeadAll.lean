/-
TM.Parse.Slot.HeadAll: the heads of a slot layer at a MARK.
* `ex_ge_of`: a bf16 number of size at least 2^(k-127) has exponent field at least k;
* `rho_le`, `norm_src_low`: the normalised entry of an ordinary row at a column where the row is at least 2^-29 in size is at
  least 2^-51 in size (NetSem2.ord_norm2);
* `heads_bd`: every head of a BlockOKX layer is finite and at most 2^29 at every position (contract's attn_bd);
* `head_slot`: **lemma S**: the head h < 7 of a slot layer at a MARK copies the value row at the selected distance exactly
  (query: TM.Parse.Slot.query_slot; keys: key_ordS / key_markS; profile numbers of the library head of that distance; the head:
  TM.Parse.Slot.head4AX).
-/
import TM.Parse.Slot.HeadX
import TM.Parse.Slot.Query
import TM.Parse.MarkChain

set_option maxRecDepth 100000

open scoped BigOperators
open B16 NetSem

namespace TM.Parse.Slot

open NetSem NetSem2 NetSem2.M3 Cert M6att R1 Models.Qwen3_4B TM.Gen

variable {K : Kernel} {eps : ℝ} {Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}

/-- **a bf16 number of size at least 2^(k - 127) has exponent field at least k** -/
theorem ex_ge_of {b : B16} {k : ℕ} (hk : 1 ≤ k) (h : (2:ℝ) ^ ((k:ℤ) - 127) ≤ |b.val|) : k ≤ b.ex := by
  by_contra hlt
  push Not at hlt
  have hfr := b.fr_lt
  have hmag : b.mag < 2 ^ (k + 6) := by
    unfold B16.mag
    split_ifs with h0
    · rw [h0]
      have : (2:ℕ) ^ 7 ≤ 2 ^ (k + 6) := Nat.pow_le_pow_right (by norm_num) (by omega)
      simp only [zero_tsub, pow_zero, mul_one]
      omega
    · have hk2 : 2 ≤ k := by omega
      have e1 : (128 + b.fr) * 2 ^ (b.ex - 1) < 256 * 2 ^ (b.ex - 1) :=
        Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      have e2 : 2 ^ (b.ex - 1) ≤ 2 ^ (k - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have e3 : 256 * 2 ^ (k - 2) = 2 ^ (k + 6) := by
        rw [show k + 6 = 8 + (k - 2) by omega, pow_add]; norm_num
      calc (128 + b.fr) * 2 ^ (b.ex - 1) < 256 * 2 ^ (b.ex - 1) := e1
        _ ≤ 256 * 2 ^ (k - 2) := Nat.mul_le_mul_left _ e2
        _ = 2 ^ (k + 6) := e3
  have habs : |b.val| = (b.mag : ℝ) * (2:ℝ) ^ (-133:ℤ) := by
    unfold B16.val
    rw [abs_mul, abs_of_pos unit_pos, ← Int.cast_abs, B16.abs_ival, Int.cast_natCast]
  rw [habs] at h
  have h1 : (b.mag : ℝ) + 1 ≤ (2:ℝ) ^ (k + 6) := by exact_mod_cast hmag
  have e : (2:ℝ) ^ ((k:ℤ) - 127) = (2:ℝ) ^ (k + 6) * (2:ℝ) ^ (-133:ℤ) := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]; congr 1; push_cast; ring
  rw [e] at h
  have := unit_pos
  nlinarith

/-- the root mean square of a row with entries at most 2^20 is at most 2^21 -/
theorem rho_le (heps : eps = 1 / 1000000) (x : Fin 2560 → B16) (hx : ∀ c, |(x c).val| ≤ 2 ^ 20) :
    rho eps x ≤ 2 ^ 21 := by
  unfold rho
  rw [Real.sqrt_le_left (by norm_num)]
  have hs : ∑ c, (x c).val ^ 2 ≤ ∑ _c : Fin 2560, ((2:ℝ) ^ 20) ^ 2 := by
    refine Finset.sum_le_sum fun c _ => ?_
    have := hx c
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  rw [Fintype.card_fin, heps]
  have : (∑ c, (x c).val ^ 2) / (2560 : ℕ) ≤ ((2:ℝ) ^ 20) ^ 2 := by
    rw [div_le_iff₀ (by norm_num)]; push_cast at hs ⊢; linarith
  nlinarith

/-- **the normalised entry of an ordinary row** at a column where the row is at least 2^-29 in size is at least 2^-51 -/
theorem norm_src_low (hK : K.Ok2 eps 64 Tmax Ws Ns) (heps : eps = 1 / 1000000) (hdsz : Sz2 Ns 2560)
    {T : ℕ} (x : Fin T → Fin 2560 → B16) (j : Fin T) (hx : ∀ c, (x j c).fin ∧ |(x j c).val| ≤ 2 ^ 20) (c : Fin 2560)
    (hc : (2:ℝ) ^ (-29:ℤ) ≤ |(x j c).val|) :
    (K.norm (fun _ => bv 16256) x j c).fin ∧ (2:ℝ) ^ (-51:ℤ) ≤ |(K.norm (fun _ => bv 16256) x j c).val| ∧
      |(K.norm (fun _ => bv 16256) x j c).val| ≤ 2 * 2560 := by
  have heps0 : 0 < eps := by rw [heps]; norm_num
  obtain ⟨h1, h2, h3⟩ := ord_norm2 hK heps0 (fun _ => bv_one) (by norm_num) hdsz x j hx c
  refine ⟨h1, ?_, h2⟩
  have hr := rho_le heps (x j) (fun c => (hx c).2)
  have hrpos : 0 < rho eps (x j) := by
    unfold rho; apply Real.sqrt_pos.mpr; rw [heps]; positivity
  have hq : (2:ℝ) ^ (-50:ℤ) ≤ |(x j c).val / rho eps (x j)| := by
    rw [abs_div, abs_of_pos hrpos, le_div_iff₀ hrpos]
    calc (2:ℝ) ^ (-50:ℤ) * rho eps (x j) ≤ (2:ℝ) ^ (-50:ℤ) * 2 ^ 21 := by gcongr
      _ = (2:ℝ) ^ (-29:ℤ) := by norm_num [zpow_neg]
      _ ≤ |(x j c).val| := hc
  have h4 := abs_sub_abs_le_abs_sub ((x j c).val / rho eps (x j)) (K.norm (fun _ => bv 16256) x j c).val
  rw [abs_sub_comm] at h3
  have h5 : (2:ℝ) ^ (-134:ℤ) ≤ (2:ℝ) ^ (-50:ℤ) / 400 := by norm_num [zpow_neg]
  have h6 : (2:ℝ) ^ (-51:ℤ) = (2:ℝ) ^ (-50:ℤ) / 2 := by norm_num [zpow_neg]
  rw [h6]
  linarith

/-- the bounds of the queries, keys and values of a BlockOKX layer at every position -/
theorem headOKX (hK : K.Ok3 eps 1000000 64 Tmax Pmax Ws Ns) (heps : 0 < eps)
    {A : Layer 2560 32 8 64 9728} {β Kv0 : ℝ} {vq0 : Nat} {thr : Fin 2560 → B16} {X : ℕ}
    (hB : BlockOKX Ws Ns A β (vecV vq0 2560) Kv0 thr X) (hβ : β ≤ 2 ^ 20) (hAn1 : ∀ c, A.n1 c = bv 16256)
    (grp : Fin 32 → Fin 8) {T : ℕ} (hTm : T ≤ Tmax) (x : Fin T → Fin 2560 → B16)
    (hxb : ∀ j c, (x j c).fin ∧ |(x j c).val| ≤ 2 ^ 20) :
    TM.Look.HeadOK 64 Tmax (K.qRows A (K.norm A.n1 x)) (fun a' => K.kRows A (K.norm A.n1 x) (grp a'))
        (K.vRows grp A (K.norm A.n1 x)) ∧
      ∀ a' j f, |(K.vRows grp A (K.norm A.n1 x) a' j f).val| ≤ 2 ^ 28 := by
  have hw1 : ∀ c, (A.n1 c).fin ∧ (A.n1 c).val = 1 := fun c => by rw [hAn1]; exact bv_one
  set a := K.norm A.n1 x with ha
  have hab : ∀ j c, (a j c).fin ∧ |(a j c).val| ≤ 2 * 2560 := by
    intro j c
    have h := ord_norm2 hK.toOk2 heps hw1 (by norm_num) hB.dsz x j (hxb j) c
    exact ⟨h.1, h.2.1⟩
  have hin := fun j => inner_bd2X hK.toOk2 heps A (by norm_num) hB.dsz hB.msz (by norm_num) hB.sq hB.sk hB.qkX hB.q hB.qb
    hB.k hB.kb hB.qn hB.kn a j (hab j)
  have hqa : ∀ a' j f, (K.qRows A a a' j f).fin ∧ |(K.qRows A a a' j f).val| ≤ (2:ℝ) ^ (40:ℤ) :=
    fun a' j f => ⟨((hin j).1 a' f).1, ((hin j).1 a' f).2.trans (by norm_num)⟩
  have hka : ∀ a' j f, (K.kRows A a (grp a') j f).fin ∧ |(K.kRows A a (grp a') j f).val| ≤ (2:ℝ) ^ (40:ℤ) :=
    fun a' j f => ⟨((hin j).2 (grp a') f).1, ((hin j).2 (grp a') f).2.trans (by norm_num)⟩
  have hvb' : ∀ i, ∑ c, |(A.v i c).val| ≤ 2 ^ 14 := by
    intro i
    have h1 := hB.vb i
    have h2 : (0:ℝ) ≤ ∑ c, |(A.v i c).val| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    push_cast at h1
    nlinarith
  have hvbd : ∀ a' j f, (K.vRows grp A a a' j f).fin ∧ |(K.vRows grp A a a' j f).val| ≤ 2 ^ 28 := by
    intro a' j f
    have := lin_bd2 hK.toOk2 A.v a j (grp a', f) hB.sk (fun c => hB.vf _ c) (fun c => (hab j c).1)
      (sum_prod_le _ _ (hvb' (grp a', f)) (fun c => (hab j c).2) (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
      (s := 24) (by
        rw [Finset.sum_add_distrib]
        have h2 : ∑ c : Fin 2560, |(a j c).val| ≤ ∑ _c : Fin 2560, (2 * 2560 : ℝ) :=
          Finset.sum_le_sum fun c _ => (hab j c).2
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
        have h1 := hvb' (grp a', f)
        have : (2:ℝ) ^ (24:ℤ) = 16777216 := by norm_num
        push_cast at h2
        linarith)
    refine ⟨this.1, this.2.trans ?_⟩
    have : (2:ℝ) ^ ((24:ℤ) - 124) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
    linarith
  refine ⟨⟨cardHD 64, by rw [cardHD]; norm_num, hTm, hqa, hka,
    fun a' j f => ⟨(hvbd a' j f).1, (hvbd a' j f).2.trans (by norm_num)⟩⟩, fun a' j f => (hvbd a' j f).2⟩

/-- **every head of a BlockOKX layer is finite and at most 2^29** at every position -/
theorem heads_bd (hK : K.Ok3 eps 1000000 64 Tmax Pmax Ws Ns) (heps : 0 < eps)
    {A : Layer 2560 32 8 64 9728} {β Kv0 : ℝ} {vq0 : Nat} {thr : Fin 2560 → B16} {X : ℕ}
    (hB : BlockOKX Ws Ns A β (vecV vq0 2560) Kv0 thr X) (hβ : β ≤ 2 ^ 20) (hAn1 : ∀ c, A.n1 c = bv 16256)
    (grp : Fin 32 → Fin 8) {T : ℕ} (hTm : T ≤ Tmax) (x : Fin T → Fin 2560 → B16)
    (hxb : ∀ j c, (x j c).fin ∧ |(x j c).val| ≤ 2 ^ 20) (h : Fin 32) (p : Fin T) (f : HD 64) :
    (K.heads grp A (K.norm A.n1 x) h p f).fin ∧ |(K.heads grp A (K.norm A.n1 x) h p f).val| ≤ 2 ^ 29 := by
  obtain ⟨hh, hvb⟩ := headOKX hK heps hB hβ hAn1 grp hTm x hxb
  have := hK.attn_bd (K.qRows A (K.norm A.n1 x)) (fun a' => K.kRows A (K.norm A.n1 x) (grp a'))
    (K.vRows grp A (K.norm A.n1 x)) hh.card hh.card_le hh.len hh.q_ok hh.k_ok hh.v_ok h p f (2 ^ 28)
    (fun j _ => hvb h j f)
  exact ⟨this.1, this.2.trans (by norm_num)⟩

end TM.Parse.Slot

#print axioms TM.Parse.Slot.ex_ge_of
#print axioms TM.Parse.Slot.norm_src_low
#print axioms TM.Parse.Slot.heads_bd
