/-
TM.Arith.Model: the arithmetic layers 13 to 15 as data, the layer that the data define, and the whole-number form of a unit.
* A stored unit (`UnitP`): its gate entries besides the veto, its veto exponent kv, its up entries and its down entries.  Each
  row is packed into one natural number: an entry is column * 65536 + bf16 bits, and the entries are the digits of base 2^28
  (`unpack`).  This is the layer file's [gate, "full", kv, up, down] (a/arith/layers/layer13.json .. layer15.json).
* `layerOf vt us`: the layer of the units us with the veto vt: every attention matrix 0, the norm weights 1, the gate row of
  unit j its entries plus 2^kv times the veto on the veto's support (`encode`, as the joint paper's Cert.Encode), the up and
  down rows its entries; slots beyond the units are 0.
* `decodeInt bits s`: the whole number a with bits = a 2^s, if there is one (`decodeInt_spec`).
* The whole-number form of a unit at a MARK, where the anchors hold 1 and a code column holds z 2^-14 (normalised: 16 and
  z 2^-10): gate entries a 2^17 on code columns and a 2^3 on anchors give the gate 128 (sum a z + sum a); up entries b 2^10
  and b 2^-4 give the up value sum b z + sum b; a down entry d 2^(e - 7) writes d max(g, 0) u in units of 2^e.
-/
import TM.Interface
import TM.Arith.Exact

open NetSem NetSem2

namespace TM.Arith

/-! ### Bits -/

/-- stored bits as a bf16 number -/
def bv (b : ℕ) : B16 := BitVec.ofNat 16 b

theorem bv_toNat (b : ℕ) : (bv b).toNat = b % 65536 := by
  unfold bv; rw [BitVec.toNat_ofNat]

theorem bv_ex (b : ℕ) : (bv b).ex = b % 65536 / 128 % 256 := by unfold B16.ex; rw [bv_toNat]
theorem bv_fr (b : ℕ) : (bv b).fr = b % 65536 % 128 := by unfold B16.fr; rw [bv_toNat]
theorem bv_neg (b : ℕ) : (bv b).neg = decide (32768 ≤ b % 65536) := by unfold B16.neg; rw [bv_toNat]

/-- the exponent field of stored bits -/
def exB (bits : ℕ) : ℕ := bits % 65536 / 128 % 256

/-- the signed mantissa of stored bits (128 + fraction, with the sign) -/
def mantB (bits : ℕ) : ℤ :=
  if 32768 ≤ bits % 65536 then -((128 + bits % 65536 % 128 : ℕ) : ℤ) else ((128 + bits % 65536 % 128 : ℕ) : ℤ)

/-- the whole number a with bits = a 2^s, if there is one: none for an infinity, a NaN, a subnormal number, or a value that is
not a whole multiple of 2^s -/
def decodeInt (bits : ℕ) (s : ℤ) : Option ℤ :=
  if bits % 65536 % 32768 = 0 then some 0
  else if exB bits = 0 ∨ exB bits = 255 then none
  else if 0 ≤ (exB bits : ℤ) - 134 - s then some (mantB bits * 2 ^ ((exB bits : ℤ) - 134 - s).toNat)
  else if mantB bits % 2 ^ (-((exB bits : ℤ) - 134 - s)).toNat = 0 then
    some (mantB bits / 2 ^ (-((exB bits : ℤ) - 134 - s)).toNat)
  else none

theorem mantZ_bv (b : ℕ) : mantZ (bv b) = mantB b := by
  unfold mantZ mantB
  rw [bv_neg, bv_fr]
  by_cases h : 32768 ≤ b % 65536 <;> simp [h]

theorem abs_mantB (b : ℕ) : 128 ≤ |mantB b| := by
  unfold mantB
  split_ifs
  · rw [abs_neg, abs_of_nonneg (by positivity)]; push_cast; omega
  · rw [abs_of_nonneg (by positivity)]; push_cast; omega

/-- a stored normal number: its value and its size -/
theorem bv_normal {bits : ℕ} (h1 : 1 ≤ exB bits) (h2 : exB bits ≠ 255) :
    (bv bits).fin ∧ (bv bits).val = (mantB bits : ℝ) * (2:ℝ) ^ ((exB bits : ℤ) - 134) ∧ Nrm (bv bits) := by
  have hex : (bv bits).ex = exB bits := bv_ex bits
  have hex1 : 1 ≤ (bv bits).ex := by rw [hex]; exact h1
  have hv : (bv bits).val = (mantB bits : ℝ) * (2:ℝ) ^ ((exB bits : ℤ) - 134) := by
    rw [val_mant _ hex1, mantZ_bv, hex]
  refine ⟨by unfold B16.fin; rw [hex]; exact h2, hv, Or.inr ?_⟩
  rw [hv, abs_mul, abs_of_pos (by positivity : (0:ℝ) < (2:ℝ) ^ ((exB bits : ℤ) - 134))]
  have h128 : (128:ℝ) ≤ |(mantB bits : ℝ)| := by exact_mod_cast abs_mantB bits
  have h2e : (2:ℝ) ^ (-133:ℤ) ≤ (2:ℝ) ^ ((exB bits : ℤ) - 134) := by
    apply zpow_le_zpow_right₀ (by norm_num); omega
  have e1 : (2:ℝ) ^ (-126:ℤ) = 128 * (2:ℝ) ^ (-133:ℤ) := by
    rw [show (128:ℝ) = (2:ℝ) ^ (7:ℤ) by norm_num, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]; norm_num
  rw [e1]
  exact mul_le_mul h128 h2e (by positivity) (by positivity)

/-- **what decoded bits are worth** -/
theorem decodeInt_spec {bits : ℕ} {s : ℤ} {a : ℤ} (h : decodeInt bits s = some a) :
    (bv bits).fin ∧ (bv bits).val = (a : ℝ) * (2:ℝ) ^ s ∧ (a ≠ 0 → Nrm (bv bits)) := by
  have hex : (bv bits).ex = exB bits := bv_ex bits
  have hfr := bv_fr bits
  unfold decodeInt at h
  split_ifs at h with h0 h1 h2 h3
  · -- plus or minus zero
    obtain rfl := (Option.some.inj h).symm
    have hb : bits % 65536 = 0 ∨ bits % 65536 = 32768 := by omega
    have hex0 : (bv bits).ex = 0 := by rw [hex]; unfold exB; rcases hb with hb | hb <;> rw [hb]
    have hfr0 : (bv bits).fr = 0 := by rw [hfr]; rcases hb with hb | hb <;> rw [hb]
    have hmag : (bv bits).mag = 0 := by unfold B16.mag; rw [if_pos hex0, hfr0]; simp
    refine ⟨by unfold B16.fin; rw [hex0]; omega, ?_, fun ha => absurd rfl ha⟩
    unfold B16.val B16.ival; rw [hmag]; simp
  · -- a whole multiple, exponent at least s
    obtain rfl := (Option.some.inj h).symm
    obtain ⟨hf, hv, hn⟩ := bv_normal (bits := bits) (by omega) (by omega)
    refine ⟨hf, ?_, fun _ => hn⟩
    rw [hv]
    push_cast
    rw [← zpow_natCast, Int.toNat_of_nonneg h2, mul_assoc, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
    congr 2
    ring
  · -- a whole multiple, exponent below s, mantissa divisible
    obtain rfl := (Option.some.inj h).symm
    obtain ⟨hf, hv, hn⟩ := bv_normal (bits := bits) (by omega) (by omega)
    refine ⟨hf, ?_, fun _ => hn⟩
    have hdvd : (2:ℤ) ^ (-((exB bits : ℤ) - 134 - s)).toNat ∣ mantB bits := Int.dvd_of_emod_eq_zero h3
    have hMq : mantB bits = mantB bits / 2 ^ (-((exB bits : ℤ) - 134 - s)).toNat *
        2 ^ (-((exB bits : ℤ) - 134 - s)).toNat := (Int.ediv_mul_cancel hdvd).symm
    rw [hv]
    conv_lhs => rw [hMq]
    push_cast
    rw [mul_assoc]
    congr 1
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), Int.toNat_of_nonneg (by omega)]
    congr 1
    ring

/-! ### Encoding 2^k z (the joint paper's Cert.Encode, unchanged but for the namespace) -/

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

theorem mant_spec {a : Nat} (ha : a ≠ 0) (hex : Nat.log2 a < 7 ∨ a % 2 ^ (Nat.log2 a - 7) = 0) :
    128 ≤ (if 7 ≤ Nat.log2 a then a / 2 ^ (Nat.log2 a - 7) else a * 2 ^ (7 - Nat.log2 a)) ∧
    (if 7 ≤ Nat.log2 a then a / 2 ^ (Nat.log2 a - 7) else a * 2 ^ (7 - Nat.log2 a)) < 256 ∧
    (((if 7 ≤ Nat.log2 a then a / 2 ^ (Nat.log2 a - 7) else a * 2 ^ (7 - Nat.log2 a) : ℕ)) : ℝ) *
      (2:ℝ) ^ ((Nat.log2 a : ℤ) - 7) = a := by
  obtain ⟨h1, h2⟩ := log2_bounds ha
  set e := Nat.log2 a with he
  split_ifs with h7
  · have hp : 0 < 2 ^ (e - 7) := by positivity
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

/-! ### Stored units and the layer they define -/

/-- one stored unit: its gate entries besides the veto (column, bf16 bits), the veto exponent, its up and down entries -/
structure UnitP where
  gl : List (ℕ × ℕ)
  kv : ℕ
  ul : List (ℕ × ℕ)
  dl : List (ℕ × ℕ)

/-- the bits that a sparse row lists for column c (0 if none) -/
def bitsAt : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | e :: es, c => if e.1 = c then e.2 else bitsAt es c

/-- the veto value listed for column c (none off its support) -/
def vetoAt : List (ℕ × ℤ) → ℕ → Option ℤ
  | [], _ => none
  | e :: es, c => if e.1 = c then some e.2 else vetoAt es c

/-- the gate bits of a unit at column c: 2^kv times the veto on the veto's support, its own entry elsewhere -/
def gateBits (vt : List (ℕ × ℤ)) (u : UnitP) (c : ℕ) : ℕ :=
  match vetoAt vt c with
  | some v => encode v u.kv
  | none => bitsAt u.gl c

/-- 1.0 in bf16 -/
def one16 : B16 := BitVec.ofNat 16 16256

/-- **the layer of the units us** with the veto vt -/
def layerOf (vt : List (ℕ × ℤ)) (us : List UnitP) : Layer dq Hq Gq mq Fq where
  n1 := fun _ => one16
  q := fun _ _ => 0#16
  k := fun _ _ => 0#16
  v := fun _ _ => 0#16
  o := fun _ _ => 0#16
  qn := fun _ => one16
  kn := fun _ => one16
  n2 := fun _ => one16
  g := fun j c => match us[j.val]? with
    | some u => bv (gateBits vt u c.val)
    | none => 0#16
  u := fun j c => match us[j.val]? with
    | some u => bv (bitsAt u.ul c.val)
    | none => 0#16
  dn := fun c j => match us[j.val]? with
    | some u => bv (bitsAt u.dl c.val)
    | none => 0#16

theorem one16_spec : one16.fin ∧ one16.val = 1 := by
  have h := encode_val 1 0 (by decide)
  have e : encB 1 0 = one16 := by decide
  rw [e] at h
  simpa using h

/-! ### The whole-number form of a unit -/

/-- a whole-number linear form: (column, coefficient) -/
abbrev LinZ := List (ℕ × ℤ)

/-- its value at the codes z -/
def LinZ.eval (l : LinZ) (z : ℕ → ℤ) : ℤ := (l.map fun e => e.2 * z e.1).sum

/-- the coefficient of column c (0 if none) -/
def LinZ.coef : LinZ → ℕ → ℤ
  | [], _ => 0
  | e :: es, c => if e.1 = c then e.2 else LinZ.coef es c

/-- the anchors (columns 1, 3, 6, 8, 9, 10, 11, 13, 15, 17), as a bit mask -/
def anc (c : ℕ) : Bool := Nat.blt c 18 && Nat.testBit 175946 c

theorem anc_iff (c : ℕ) : anc c = true ↔ c ∈ Q4.anchors := by
  unfold anc
  by_cases h : c < 18
  · interval_cases c <;> decide
  · have h1 : Nat.blt c 18 = false := by
      cases h2 : Nat.blt c 18
      · rfl
      · simp at h2; omega
    rw [h1, Bool.false_and]
    simp only [Bool.false_eq_true, false_iff]
    intro hm
    simp [Q4.anchors] at hm
    omega

end TM.Arith
