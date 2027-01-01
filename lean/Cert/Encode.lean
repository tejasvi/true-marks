/-
Cert.Encode: the bfloat16 bit pattern of z * 2^k for a whole number z with at most 8 significant bits, and its value.
Used for the rows of a block that are 2^k times the veto: the checker computes the bits, the lemma says what they are worth.
-/
import Cert.Sound

open B16

namespace Cert

/-- the bf16 bits of z * 2^k (for z = 0 the bits of +0); meaningful when `encOk z k` holds -/
def encode (z : Int) (k : Int) : Nat :=
  if z = 0 then 0 else
    (if z < 0 then 32768 else 0) + ((Nat.log2 z.natAbs : Int) + k + 127).toNat * 128 +
      ((if 7 ≤ Nat.log2 z.natAbs then z.natAbs / 2 ^ (Nat.log2 z.natAbs - 7) else z.natAbs * 2 ^ (7 - Nat.log2 z.natAbs)) - 128)

/-- the encoded number as a bf16 value -/
def encB (z : Int) (k : Int) : B16 := BitVec.ofNat 16 (encode z k)

/-- z * 2^k is a normal bf16 number: at most 8 significant bits, exponent in range -/
def encOk (z : Int) (k : Int) : Bool :=
  z == 0 ||
    (decide (1 ≤ (Nat.log2 z.natAbs : Int) + k + 127) && decide ((Nat.log2 z.natAbs : Int) + k + 127 ≤ 254) &&
     (decide (Nat.log2 z.natAbs < 7) || (z.natAbs % 2 ^ (Nat.log2 z.natAbs - 7) == 0)))

theorem log2_bounds {a : Nat} (ha : a ≠ 0) : 2 ^ Nat.log2 a ≤ a ∧ a < 2 ^ (Nat.log2 a + 1) :=
  ⟨Nat.log2_self_le ha, Nat.lt_log2_self⟩

/-- the mantissa of an encodable whole number lies in [128, 256) and gives it back exactly -/
theorem mant_spec {a : Nat} (ha : a ≠ 0) (hex : Nat.log2 a < 7 ∨ a % 2 ^ (Nat.log2 a - 7) = 0) :
    128 ≤ (if 7 ≤ Nat.log2 a then a / 2 ^ (Nat.log2 a - 7) else a * 2 ^ (7 - Nat.log2 a)) ∧
    (if 7 ≤ Nat.log2 a then a / 2 ^ (Nat.log2 a - 7) else a * 2 ^ (7 - Nat.log2 a)) < 256 ∧
    (((if 7 ≤ Nat.log2 a then a / 2 ^ (Nat.log2 a - 7) else a * 2 ^ (7 - Nat.log2 a) : ℕ)) : ℝ) * (2:ℝ) ^ ((Nat.log2 a : ℤ) - 7) = a := by
  obtain ⟨h1, h2⟩ := log2_bounds ha
  set e := Nat.log2 a with he
  split_ifs with h7
  · -- a = mant * 2^(e-7)
    have hp : 0 < 2 ^ (e - 7) := by positivity
    have hdiv : a / 2 ^ (e - 7) * 2 ^ (e - 7) = a := by
      rcases hex with hex | hex
      · omega
      · exact Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hex)
    have e1 : 2 ^ e = 2 ^ 7 * 2 ^ (e - 7) := by rw [← pow_add]; congr 1; omega
    have e2 : 2 ^ (e + 1) = 2 ^ 8 * 2 ^ (e - 7) := by rw [← pow_add]; congr 1; omega
    refine ⟨?_, ?_, ?_⟩
    · rw [Nat.le_div_iff_mul_le hp]; rw [e1] at h1; simpa using h1
    · rw [Nat.div_lt_iff_lt_mul hp]; rw [e2] at h2; simpa using h2
    · have : ((a / 2 ^ (e - 7) : ℕ) : ℝ) * (2:ℝ) ^ (e - 7 : ℕ) = a := by exact_mod_cast hdiv
      rw [show ((e : ℤ) - 7) = ((e - 7 : ℕ) : ℤ) by omega, zpow_natCast]; exact this
  · have h7' : e < 7 := by omega
    have e1 : 2 ^ 7 = 2 ^ e * 2 ^ (7 - e) := by rw [← pow_add]; congr 1; omega
    have e2 : 2 ^ 8 = 2 ^ (e + 1) * 2 ^ (7 - e) := by rw [← pow_add]; congr 1; omega
    refine ⟨?_, ?_, ?_⟩
    · calc 128 = 2 ^ e * 2 ^ (7 - e) := by rw [← e1]; norm_num
        _ ≤ a * 2 ^ (7 - e) := Nat.mul_le_mul_right _ h1
    · calc a * 2 ^ (7 - e) < 2 ^ (e + 1) * 2 ^ (7 - e) := Nat.mul_lt_mul_of_pos_right h2 (by positivity)
        _ = 256 := by rw [← e2]; norm_num
    · push_cast
      rw [show ((e : ℤ) - 7) = -((7 - e : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, mul_assoc,
        mul_inv_cancel₀ (by positivity), mul_one]

/-- what the encoded bits are worth -/
theorem encode_val (z : Int) (k : Int) (h : encOk z k = true) :
    (encB z k).fin ∧ (encB z k).val = z * (2:ℝ) ^ k := by
  by_cases hz : z = 0
  · subst hz
    have h0 : encB 0 k = 0#16 := by unfold encB encode; rfl
    rw [h0]
    exact ⟨by decide, by rw [NetSem2.val_zero16]; simp⟩
  have hok : 1 ≤ (Nat.log2 z.natAbs : Int) + k + 127 ∧ (Nat.log2 z.natAbs : Int) + k + 127 ≤ 254 ∧
      (Nat.log2 z.natAbs < 7 ∨ z.natAbs % 2 ^ (Nat.log2 z.natAbs - 7) = 0) := by
    unfold encOk at h; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases h with h | ⟨⟨h1, h2⟩, h3⟩
    · exact absurd h hz
    · exact ⟨h1, h2, h3⟩
  obtain ⟨h1, h2, h3⟩ := hok
  have ha : z.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hz
  obtain ⟨m1, m2, m3⟩ := mant_spec ha h3
  set e := Nat.log2 z.natAbs with he
  set mant := (if 7 ≤ e then z.natAbs / 2 ^ (e - 7) else z.natAbs * 2 ^ (7 - e)) with hmant
  set E := ((e : Int) + k + 127).toNat with hE
  have hE1 : 1 ≤ E := by omega
  have hE2 : E ≤ 254 := by omega
  have hEz : (E : ℤ) = (e : Int) + k + 127 := by omega
  set s := (if z < 0 then 32768 else 0) with hs
  have hbits : encode z k = s + E * 128 + (mant - 128) := by
    unfold encode; rw [if_neg hz]
  have hlt : s + E * 128 + (mant - 128) < 65536 := by
    have : s ≤ 32768 := by rw [hs]; split_ifs <;> omega
    omega
  have htn : (encB z k).toNat = s + E * 128 + (mant - 128) := by
    unfold encB; rw [BitVec.toNat_ofNat, hbits, Nat.mod_eq_of_lt hlt]
  have hs2 : s = 0 ∨ s = 32768 := by
    rw [hs]; by_cases hl : z < 0
    · right; rw [if_pos hl]
    · left; rw [if_neg hl]
  have hm128 : mant - 128 < 128 := by omega
  have hexf : (encB z k).ex = E := by
    unfold B16.ex; rw [htn]; omega
  have hfrf : (encB z k).fr = mant - 128 := by
    unfold B16.fr; rw [htn]; omega
  have hneg : (encB z k).neg = decide (z < 0) := by
    unfold B16.neg
    rw [htn]
    by_cases hl : z < 0
    · have hs' : s = 32768 := by rw [hs, if_pos hl]
      rw [decide_eq_true (by omega : 32768 ≤ s + E * 128 + (mant - 128)), decide_eq_true hl]
    · have hs' : s = 0 := by rw [hs, if_neg hl]
      rw [decide_eq_false (by omega : ¬ 32768 ≤ s + E * 128 + (mant - 128)), decide_eq_false hl]
  refine ⟨by unfold B16.fin; rw [hexf]; omega, ?_⟩
  have hmag : (encB z k).mag = mant * 2 ^ (E - 1) := by
    unfold B16.mag
    rw [hexf, hfrf, if_neg (by omega), show 128 + (mant - 128) = mant by omega]
  unfold B16.val B16.ival
  rw [hneg, hmag]
  have key : ((mant * 2 ^ (E - 1) : ℕ) : ℝ) * (2:ℝ) ^ (-133:ℤ) = (z.natAbs : ℝ) * (2:ℝ) ^ k := by
    rw [← m3]; push_cast
    rw [mul_assoc, mul_assoc]; congr 1
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
    congr 1; push_cast [show E - 1 + 1 = E by omega]; omega
  by_cases hneg' : z < 0
  · simp only [hneg', decide_true, ite_true]
    have hz' : (z : ℝ) < 0 := by exact_mod_cast hneg'
    have : (z : ℝ) = -((z.natAbs : ℕ) : ℝ) := by
      rw [Nat.cast_natAbs, Int.cast_abs, abs_of_neg hz', neg_neg]
    rw [this, neg_mul, ← key]; push_cast; ring
  · simp only [hneg', decide_false, Bool.false_eq_true, ite_false]
    have hz' : (0:ℝ) ≤ (z : ℝ) := by exact_mod_cast (not_lt.mp hneg')
    have : (z : ℝ) = ((z.natAbs : ℕ) : ℝ) := by
      rw [Nat.cast_natAbs, Int.cast_abs, abs_of_nonneg hz']
    rw [this, ← key]; push_cast; ring

end Cert
