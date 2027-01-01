/-
TM.Arith.QuietCore: an arithmetic layer `layerOf vetoT us` leaves every plain row (the row of a token other than MARK) as it
is, from a kernel check of its units (piece 7 of lemma G).
* `qUnit ks Kn L1 u`: the check of one unit, with sizes in units of 2^-300 (`Cert.restSum`): every listed entry finite; the
  veto exponent kv one of ks; the veto clause of `NetSem2.gate_of_veto` with lam = 2^kv and B the sum of the sizes of the
  listed gate entries, 200 + 2 * 2560 * B <= 2^kv * Kn / 2^65 (Kn / 2^65 = `Kv`, the full veto's margin at a plain row); the
  gate row's size 2^kv * L1 + B (L1 the sum of the veto's sizes) and the sum of the up entries' sizes at most 2^83
  (`Quiet2`'s gb and ub).
* `vetoEnc ks vetoT`: at every exponent k of ks every veto entry times 2^k is a bf16 number exactly (`encOk`), so the gate
  row is 2^kv times the veto on the veto's support (`encode_val`).
* `quiet2_of_chk`: the checks give `NetSem2.Quiet2` for the layer, with E := x and ord := PlainRow ∘ x.
* `quiet_of_chk`: under the kernel rules, in a stream of at most 4,096 rows whose entries are finite and at most 2^20, the
  layer leaves every plain row unchanged (`NetSem2.layer_quiet2`, QK-norm on).
-/
import TM.Arith.Machine
import TM.Arith.Data.VetoT
import NetSem2.Veto
import Cert.BlockRows
import Cert.BlockSpec

open scoped BigOperators
open B16 NetSem NetSem2

set_option exponentiation.threshold 1000

namespace TM.Arith

open TM.Arith.Data

/-! ### The check -/

/-- the sum of the veto's sizes -/
def vL1 (vt : List (ℕ × ℤ)) : ℕ := (vt.map fun e => e.2.natAbs).sum

/-- at every exponent k of ks every veto entry times 2^k is a bf16 number exactly -/
def vetoEnc (ks : List ℕ) (vt : List (ℕ × ℤ)) : Bool := ks.all fun k => vt.all fun e => encOk e.2 (k : ℤ)

/-- the check of one unit (sizes in units of 2^-300) -/
def qUnit (ks : List ℕ) (Kn L1 : ℕ) (u : UnitP) : Bool :=
  (u.gl.all fun e => Cert.finB e.2) && (u.ul.all fun e => Cert.finB e.2) && (u.dl.all fun e => Cert.finB e.2) &&
    ks.contains u.kv &&
    Nat.ble ((200 * 2 ^ 300 + 5120 * Cert.restSum u.gl) * 2 ^ 65) (2 ^ u.kv * Kn * 2 ^ 300) &&
    Nat.ble (2 ^ u.kv * L1 * 2 ^ 300 + Cert.restSum u.gl) (2 ^ 383) &&
    Nat.ble (Cert.restSum u.ul) (2 ^ 383)

/-- the check of all units of a layer -/
def qAll (ks : List ℕ) (Kn L1 : ℕ) (us : List UnitP) : Bool := us.all (qUnit ks Kn L1)

/-- what a passed unit check says -/
structure UnitQ (ks : List ℕ) (Kn L1 : ℕ) (u : UnitP) : Prop where
  gfin : ∀ e ∈ u.gl, Cert.finB e.2 = true
  ufin : ∀ e ∈ u.ul, Cert.finB e.2 = true
  dfin : ∀ e ∈ u.dl, Cert.finB e.2 = true
  kv : u.kv ∈ ks
  veto : (200 * 2 ^ 300 + 5120 * Cert.restSum u.gl) * 2 ^ 65 ≤ 2 ^ u.kv * Kn * 2 ^ 300
  gsize : 2 ^ u.kv * L1 * 2 ^ 300 + Cert.restSum u.gl ≤ 2 ^ 383
  usize : Cert.restSum u.ul ≤ 2 ^ 383

theorem unitQ_of {ks : List ℕ} {Kn L1 : ℕ} {u : UnitP} (h : qUnit ks Kn L1 u = true) : UnitQ ks Kn L1 u := by
  unfold qUnit at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

theorem unitQ_of_all {ks : List ℕ} {Kn L1 : ℕ} {us : List UnitP} (h : qAll ks Kn L1 us = true) :
    ∀ u ∈ us, UnitQ ks Kn L1 u := by
  intro u hu
  unfold qAll at h
  rw [List.all_eq_true] at h
  exact unitQ_of (h u hu)

/-! ### Sparse rows -/

theorem bv_eq_cert (b : ℕ) : bv b = Cert.bv b := rfl

theorem bitsAt_eq_restAt (l : List (ℕ × ℕ)) (c : ℕ) : bitsAt l c = Cert.restAt l c := by
  induction l with
  | nil => rfl
  | cons e es ih => simp only [bitsAt, Cert.restAt, ih]

/-- the sizes of a sparse row, summed over the columns, are at most the sum of its listed sizes -/
theorem sum_bitsAt_le (l : List (ℕ × ℕ)) :
    ∑ c : Fin dq, |(bv (bitsAt l c.val)).val| ≤ (Cert.restSum l : ℝ) * (2:ℝ) ^ (-300:ℤ) := by
  have h := Cert.sum_restAt_le l dq Finset.univ
  simp only [bitsAt_eq_restAt, bv_eq_cert]
  exact h

theorem fin_of_finB {b : ℕ} (h : Cert.finB b = true) : (bv b).fin := by
  unfold Cert.finB at h
  unfold B16.fin
  rw [bv_ex]
  simpa using h

/-- an entry of a checked sparse row is finite -/
theorem fin_bitsAt {l : List (ℕ × ℕ)} (h : ∀ e ∈ l, Cert.finB e.2 = true) (c : ℕ) : (bv (bitsAt l c)).fin := by
  rcases bitsAt_cases l c with h0 | ⟨e, he, -, h1⟩
  · rw [h0]; exact zero16_fin'
  · rw [h1]; exact fin_of_finB (h e he)

/-- a veto value listed for a column is the value of one of the veto's entries -/
theorem vetoAt_mem {c : ℕ} {v : ℤ} : ∀ {vt : List (ℕ × ℤ)}, vetoAt vt c = some v → ∃ e ∈ vt, e.2 = v
  | [], h => by simp [vetoAt] at h
  | e :: es, h => by
    simp only [vetoAt] at h
    split_ifs at h with h1
    · exact ⟨e, List.mem_cons_self .., Option.some.inj h⟩
    · obtain ⟨e', he', h'⟩ := vetoAt_mem h
      exact ⟨e', List.mem_cons_of_mem _ he', h'⟩

/-- the veto's sizes, summed over any set of columns, are at most the sum of its listed sizes -/
theorem sum_vetoAt_le_on (vt : List (ℕ × ℤ)) {d : ℕ} (S : Finset (Fin d)) :
    ∑ c ∈ S, |(((vetoAt vt c.val).getD 0 : ℤ) : ℝ)| ≤ (vL1 vt : ℝ) := by
  induction vt generalizing S with
  | nil => simp [vetoAt, vL1]
  | cons e es ih =>
    have hsplit : ∀ c : Fin d, |(((vetoAt (e :: es) c.val).getD 0 : ℤ) : ℝ)| ≤
        (if c.val = e.1 then |((e.2 : ℤ) : ℝ)| else 0) + |(((vetoAt es c.val).getD 0 : ℤ) : ℝ)| := by
      intro c
      simp only [vetoAt]
      by_cases h : e.1 = c.val
      · rw [if_pos h, if_pos h.symm, Option.getD_some]
        have := abs_nonneg ((((vetoAt es c.val).getD 0 : ℤ) : ℝ)); linarith
      · rw [if_neg h, if_neg (fun h' => h h'.symm)]; simp
    have hone : (∑ c ∈ S, if c.val = e.1 then |((e.2 : ℤ) : ℝ)| else 0) ≤ |((e.2 : ℤ) : ℝ)| := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hc : (S.filter (fun c : Fin d => c.val = e.1)).card ≤ 1 := by
        rw [Finset.card_le_one]; intro a ha b hb
        exact Fin.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
      have h0 := abs_nonneg ((e.2 : ℤ) : ℝ)
      have h1 : ((S.filter (fun c : Fin d => c.val = e.1)).card : ℝ) ≤ 1 := by exact_mod_cast hc
      calc ((S.filter (fun c : Fin d => c.val = e.1)).card : ℝ) * |((e.2 : ℤ) : ℝ)|
          ≤ 1 * |((e.2 : ℤ) : ℝ)| := mul_le_mul_of_nonneg_right h1 h0
        _ = |((e.2 : ℤ) : ℝ)| := one_mul _
    calc ∑ c ∈ S, |(((vetoAt (e :: es) c.val).getD 0 : ℤ) : ℝ)|
        ≤ ∑ c ∈ S, ((if c.val = e.1 then |((e.2 : ℤ) : ℝ)| else 0) + |(((vetoAt es c.val).getD 0 : ℤ) : ℝ)|) :=
          Finset.sum_le_sum fun c _ => hsplit c
      _ = (∑ c ∈ S, if c.val = e.1 then |((e.2 : ℤ) : ℝ)| else 0) +
            ∑ c ∈ S, |(((vetoAt es c.val).getD 0 : ℤ) : ℝ)| := Finset.sum_add_distrib
      _ ≤ |((e.2 : ℤ) : ℝ)| + (vL1 es : ℝ) := add_le_add hone (ih S)
      _ = (vL1 (e :: es) : ℝ) := by
          simp only [vL1, List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_natAbs, Int.cast_abs]

/-- the veto's sizes, summed over the columns, are at most the sum of its listed sizes -/
theorem sum_vetoAt_le (vt : List (ℕ × ℤ)) :
    ∑ c : Fin dq, |(((vetoAt vt c.val).getD 0 : ℤ) : ℝ)| ≤ (vL1 vt : ℝ) :=
  sum_vetoAt_le_on vt Finset.univ

/-! ### One unit -/

/-- the gate entry of a checked unit at column c: finite; within the size of its own entry from 2^kv times the veto; at most
2^kv times the veto's size plus its own entry's size -/
theorem gate_entry {ks : List ℕ} {Kn L1 : ℕ} {u : UnitP} (hu : UnitQ ks Kn L1 u) (hv : vetoEnc ks vetoT = true)
    (c : Fin dq) :
    (bv (gateBits vetoT u c.val)).fin ∧
    |(bv (gateBits vetoT u c.val)).val - (2:ℝ) ^ u.kv * vetoFull c| ≤ |(bv (bitsAt u.gl c.val)).val| ∧
    |(bv (gateBits vetoT u c.val)).val| ≤ (2:ℝ) ^ u.kv * |vetoFull c| + |(bv (bitsAt u.gl c.val)).val| := by
  rw [vetoFull_eq c]
  unfold gateBits
  cases h : vetoAt vetoT c.val with
  | none =>
    refine ⟨fin_bitsAt hu.gfin c.val, ?_, ?_⟩ <;> simp
  | some v =>
    obtain ⟨e, he, rfl⟩ := vetoAt_mem h
    have henc : encOk e.2 (u.kv : ℤ) = true := by
      have h1 := hv
      unfold vetoEnc at h1
      rw [List.all_eq_true] at h1
      have h2 := h1 u.kv hu.kv
      rw [List.all_eq_true] at h2
      exact h2 e he
    obtain ⟨hf, hval⟩ := encode_val e.2 (u.kv : ℤ) henc
    have hb : bv (encode e.2 (u.kv : ℤ)) = encB e.2 (u.kv : ℤ) := rfl
    simp only [Option.getD_some]
    rw [hb, hval, zpow_natCast]
    refine ⟨hf, ?_, ?_⟩
    · rw [show (e.2 : ℝ) * (2:ℝ) ^ u.kv - (2:ℝ) ^ u.kv * (e.2 : ℝ) = 0 by ring, abs_zero]
      exact abs_nonneg _
    · rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 ^ u.kv)]
      have := abs_nonneg (bv (bitsAt u.gl c.val)).val
      have hc : |((e.2 : ℤ) : ℝ)| * (2:ℝ) ^ u.kv = (2:ℝ) ^ u.kv * |((e.2 : ℤ) : ℝ)| := mul_comm _ _
      linarith

theorem two_zpow_neg300 : (2:ℝ) ^ (-300:ℤ) = 1 / 2 ^ 300 := by
  rw [zpow_neg, one_div]
  norm_num

/-- the veto clause of a checked unit, as real numbers -/
theorem veto_scale {ks : List ℕ} {L1 : ℕ} {u : UnitP} (hu : UnitQ ks Models.Qwen3_4B.Kn L1 u) :
    200 + 2 * (dq : ℝ) * ((Cert.restSum u.gl : ℝ) * (2:ℝ) ^ (-300:ℤ)) ≤ (2:ℝ) ^ u.kv * Kv := by
  have h' : (((200 * 2 ^ 300 + 5120 * Cert.restSum u.gl) * 2 ^ 65 : ℕ) : ℝ) ≤
      ((2 ^ u.kv * Models.Qwen3_4B.Kn * 2 ^ 300 : ℕ) : ℝ) := by exact_mod_cast hu.veto
  push_cast at h'
  unfold Kv
  have hpos : (0:ℝ) < 2 ^ 365 := by positivity
  refine le_of_mul_le_mul_right ?_ hpos
  have e1 : (200 + 2 * (dq : ℝ) * ((Cert.restSum u.gl : ℝ) * (2:ℝ) ^ (-300:ℤ))) * 2 ^ 365 =
      (200 * 2 ^ 300 + 5120 * (Cert.restSum u.gl : ℝ)) * 2 ^ 65 := by
    rw [two_zpow_neg300]; simp only [dq, Nat.cast_ofNat]; ring
  have e2 : (2:ℝ) ^ u.kv * ((Models.Qwen3_4B.Kn : ℝ) / 2 ^ 65) * 2 ^ 365 =
      (2:ℝ) ^ u.kv * (Models.Qwen3_4B.Kn : ℝ) * 2 ^ 300 := by ring
  rw [e1, e2]
  linarith [h']

/-- the gate condition of `Quiet2` for a checked unit, at every plain row (`NetSem2.gate_of_veto`) -/
theorem gate_ok {ks : List ℕ} {L1 : ℕ} {u : UnitP} (hu : UnitQ ks Models.Qwen3_4B.Kn L1 u) (hv : vetoEnc ks vetoT = true)
    {T : ℕ} (x : Fin T → Fin dq → B16) :
    ∀ t, PlainRow (x t) → ∑ c, (bv (gateBits vetoT u c.val)).val * (x t c).val +
      (∑ c, |(bv (gateBits vetoT u c.val)).val * (x t c).val|) / 100 ≤ -200 * rho (1 / 1000000) (x t) := by
  have hV : VetoOK x (fun t => PlainRow (x t)) (1 / 1000000) vetoFull Kv := fun t ht => ht.veto
  have hB : ∑ c, |(bv (gateBits vetoT u c.val)).val - (2:ℝ) ^ u.kv * vetoFull c| ≤
      (Cert.restSum u.gl : ℝ) * (2:ℝ) ^ (-300:ℤ) :=
    (Finset.sum_le_sum fun c _ => (gate_entry hu hv c).2.1).trans (sum_bitsAt_le u.gl)
  exact gate_of_veto (by norm_num) hV (fun c => bv (gateBits vetoT u c.val)) ((2:ℝ) ^ u.kv) _ (by positivity) hB
    (veto_scale hu)

/-- the size of the gate row of a checked unit -/
theorem gate_size {ks : List ℕ} {L1 : ℕ} {u : UnitP} (hu : UnitQ ks Models.Qwen3_4B.Kn L1 u)
    (hv : vetoEnc ks vetoT = true) (hL1 : vL1 vetoT = L1) :
    ∑ c : Fin dq, |(bv (gateBits vetoT u c.val)).val| ≤ 2 ^ 83 := by
  have hs : ∑ c : Fin dq, |vetoFull c| ≤ (L1 : ℝ) := by
    rw [← hL1]
    calc ∑ c : Fin dq, |vetoFull c| = ∑ c : Fin dq, |(((vetoAt vetoT c.val).getD 0 : ℤ) : ℝ)| := by
          simp only [vetoFull_eq]
      _ ≤ _ := sum_vetoAt_le vetoT
  have h' : ((2 ^ u.kv * L1 * 2 ^ 300 + Cert.restSum u.gl : ℕ) : ℝ) ≤ ((2 ^ 383 : ℕ) : ℝ) := by
    exact_mod_cast hu.gsize
  push_cast at h'
  have h2 := sum_bitsAt_le u.gl
  have h3 : (2:ℝ) ^ u.kv * ∑ c : Fin dq, |vetoFull c| ≤ (2:ℝ) ^ u.kv * (L1 : ℝ) :=
    mul_le_mul_of_nonneg_left hs (by positivity)
  have hsum : ∑ c : Fin dq, |(bv (gateBits vetoT u c.val)).val| ≤
      (2:ℝ) ^ u.kv * (L1 : ℝ) + (Cert.restSum u.gl : ℝ) * (2:ℝ) ^ (-300:ℤ) := by
    calc ∑ c : Fin dq, |(bv (gateBits vetoT u c.val)).val|
        ≤ ∑ c : Fin dq, ((2:ℝ) ^ u.kv * |vetoFull c| + |(bv (bitsAt u.gl c.val)).val|) :=
          Finset.sum_le_sum fun c _ => (gate_entry hu hv c).2.2
      _ = (2:ℝ) ^ u.kv * ∑ c : Fin dq, |vetoFull c| + ∑ c : Fin dq, |(bv (bitsAt u.gl c.val)).val| := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ _ := by linarith
  refine hsum.trans ?_
  have hpos : (0:ℝ) < 2 ^ 300 := by positivity
  refine le_of_mul_le_mul_right ?_ hpos
  have e1 : ((2:ℝ) ^ u.kv * (L1 : ℝ) + (Cert.restSum u.gl : ℝ) * (2:ℝ) ^ (-300:ℤ)) * 2 ^ 300 =
      (2:ℝ) ^ u.kv * (L1 : ℝ) * 2 ^ 300 + (Cert.restSum u.gl : ℝ) := by
    rw [two_zpow_neg300]; ring
  rw [e1]
  linarith [h']

/-- the size of the up row of a checked unit -/
theorem up_size {ks : List ℕ} {Kn L1 : ℕ} {u : UnitP} (hu : UnitQ ks Kn L1 u) :
    ∑ c : Fin dq, |(bv (bitsAt u.ul c.val)).val| ≤ 2 ^ 83 := by
  have h' : ((Cert.restSum u.ul : ℕ) : ℝ) ≤ ((2 ^ 383 : ℕ) : ℝ) := by exact_mod_cast hu.usize
  push_cast at h'
  refine (sum_bitsAt_le u.ul).trans ?_
  have hpos : (0:ℝ) < 2 ^ 300 := by positivity
  refine le_of_mul_le_mul_right ?_ hpos
  have e1 : (Cert.restSum u.ul : ℝ) * (2:ℝ) ^ (-300:ℤ) * 2 ^ 300 = (Cert.restSum u.ul : ℝ) := by
    rw [two_zpow_neg300]; ring
  rw [e1]
  linarith [h']

/-! ### The layer -/

theorem layerOf_n1 (vt : List (ℕ × ℤ)) (us : List UnitP) (c : Fin dq) : (layerOf vt us).n1 c = one16 := rfl
theorem layerOf_n2 (vt : List (ℕ × ℤ)) (us : List UnitP) (c : Fin dq) : (layerOf vt us).n2 c = one16 := rfl
theorem layerOf_qn (vt : List (ℕ × ℤ)) (us : List UnitP) (f : HD mq) : (layerOf vt us).qn f = one16 := rfl
theorem layerOf_kn (vt : List (ℕ × ℤ)) (us : List UnitP) (f : HD mq) : (layerOf vt us).kn f = one16 := rfl
theorem layerOf_q (vt : List (ℕ × ℤ)) (us : List UnitP) (i : Fin Hq × HD mq) (c : Fin dq) :
    (layerOf vt us).q i c = 0#16 := rfl
theorem layerOf_k (vt : List (ℕ × ℤ)) (us : List UnitP) (i : Fin Gq × HD mq) (c : Fin dq) :
    (layerOf vt us).k i c = 0#16 := rfl
theorem layerOf_v (vt : List (ℕ × ℤ)) (us : List UnitP) (i : Fin Gq × HD mq) (c : Fin dq) :
    (layerOf vt us).v i c = 0#16 := rfl
theorem layerOf_o (vt : List (ℕ × ℤ)) (us : List UnitP) (c : Fin dq) (i : Fin Hq × HD mq) :
    (layerOf vt us).o c i = 0#16 := rfl

/-- a shape of the host's matrices -/
theorem sh2_host {ι κ : Type} [Fintype ι] [Fintype κ] {a b : ℕ} (hi : Fintype.card ι = a) (hk : Fintype.card κ = b)
    (hb : b ≤ 131072) (hm : (a, b) ∈ shapes Vq dq Hq Gq mq Fq) : Sh2 (shapes Vq dq Hq Gq mq Fq) ι κ := by
  unfold Sh2; rw [hi, hk]; exact ⟨hb, hm⟩

theorem mem_of_get {us : List UnitP} {i : ℕ} {u : UnitP} (h : us[i]? = some u) : u ∈ us := by
  rw [List.getElem?_eq_some_iff] at h
  obtain ⟨hi, rfl⟩ := h
  exact List.getElem_mem hi

/-- **the block conditions** (`NetSem2.Quiet2`) of a checked layer, with the stream x as the table and its plain rows as the
ordinary ones -/
theorem quiet2_of_chk {ks : List ℕ} {L1 : ℕ} {us : List UnitP} (hv : vetoEnc ks vetoT = true) (hL1 : vL1 vetoT = L1)
    (hus : qAll ks Models.Qwen3_4B.Kn L1 us = true) {T : ℕ} (x : Fin T → Fin dq → B16) :
    Quiet2 (shapes Vq dq Hq Gq mq Fq) (normLens dq mq) (layerOf vetoT us) x (fun t => PlainRow (x t)) (1 / 1000000) 1 where
  dpos := by norm_num
  dsz := by unfold Sz2 normLens; decide
  msz := by unfold Sz2 normLens; decide
  hsz := by norm_num
  sq := sh2_host (a := 4096) (b := 2560) (by simp [HD, Hq, mq]) (by simp) (by norm_num) (by decide)
  sk := sh2_host (a := 1024) (b := 2560) (by simp [HD, Gq, mq]) (by simp) (by norm_num) (by decide)
  so := sh2_host (a := 2560) (b := 4096) (by simp) (by simp [HD, Hq, mq]) (by norm_num) (by decide)
  sg := sh2_host (a := 9728) (b := 2560) (by simp) (by simp) (by norm_num) (by decide)
  sd := sh2_host (a := 2560) (b := 9728) (by simp) (by simp) (by norm_num) (by decide)
  n1 := fun c => by rw [layerOf_n1]; exact one16_spec
  n2 := fun c => by rw [layerOf_n2]; exact one16_spec
  emb := fun t ht c => ⟨ht.fin c, ht.zero c, ht.size c⟩
  q := fun i c => by rw [layerOf_q]; exact zero16_fin'
  qb := fun i => by simp only [layerOf_q, val_zero16, abs_zero, Finset.sum_const_zero]; norm_num
  k := fun i c => by rw [layerOf_k]; exact zero16_fin'
  kb := fun i => by simp only [layerOf_k, val_zero16, abs_zero, Finset.sum_const_zero]; norm_num
  qn := fun f => by rw [layerOf_qn, one16_spec.2]; exact ⟨one16_spec.1, by norm_num⟩
  kn := fun f => by rw [layerOf_kn, one16_spec.2]; exact ⟨one16_spec.1, by norm_num⟩
  v := fun i c => by rw [layerOf_v]; exact zero16_fin'
  vb := fun i => by simp only [layerOf_v, val_zero16, abs_zero, Finset.sum_const_zero, zero_mul]; norm_num
  βlo := by norm_num
  βhi := by norm_num
  o := fun c i => by rw [layerOf_o]; exact zero16_fin'
  ob := fun c => by simp only [layerOf_o, val_zero16, abs_zero, Finset.sum_const_zero]; norm_num
  oz := fun c => Or.inl fun i => by rw [layerOf_o]; exact val_zero16
  g := fun j c => by
    cases h : us[j.val]? with
    | none => rw [layerOf_g0 h]; exact zero16_fin'
    | some u => rw [layerOf_g h]; exact (gate_entry (unitQ_of_all hus u (mem_of_get h)) hv c).1
  gb := fun j => by
    cases h : us[j.val]? with
    | none =>
      simp only [layerOf_g0 h, val_zero16, abs_zero, Finset.sum_const_zero]
      norm_num
    | some u =>
      simp only [layerOf_g h]
      exact gate_size (unitQ_of_all hus u (mem_of_get h)) hv hL1
  u := fun j c => by
    cases h : us[j.val]? with
    | none => rw [layerOf_u0 h]; exact zero16_fin'
    | some u => rw [layerOf_u h]; exact fin_bitsAt (unitQ_of_all hus u (mem_of_get h)).ufin c.val
  ub := fun j => by
    cases h : us[j.val]? with
    | none =>
      simp only [layerOf_u0 h, val_zero16, abs_zero, Finset.sum_const_zero]
      norm_num
    | some u =>
      simp only [layerOf_u h]
      exact up_size (unitQ_of_all hus u (mem_of_get h))
  dn := fun c j => by
    cases h : us[j.val]? with
    | none => rw [layerOf_dn0 h]; exact zero16_fin'
    | some u => rw [layerOf_dn h]; exact fin_bitsAt (unitQ_of_all hus u (mem_of_get h)).dfin c.val
  gate := fun j => by
    cases h : us[j.val]? with
    | none => exact Or.inl fun c => by rw [layerOf_g0 h]; exact val_zero16
    | some u =>
      refine Or.inr ?_
      simp only [layerOf_g h]
      exact gate_ok (unitQ_of_all hus u (mem_of_get h)) hv x

/-- **a checked layer is silent at every plain row**: under the kernel rules, in a stream of at most 4,096 rows whose entries
are finite and at most 2^20, the layer leaves every row of a token other than MARK (a plain row) as it is -/
theorem quiet_of_chk {ks : List ℕ} {L1 : ℕ} {us : List UnitP} (hv : vetoEnc ks vetoT = true) (hL1 : vL1 vetoT = L1)
    (hus : qAll ks Models.Qwen3_4B.Kn L1 us = true)
    (host : Net Vq dq Hq Gq mq Fq) (K : Kernel) {base : ℝ} (hK : KernelRules K base host) {T : ℕ} (hT : T ≤ 4096)
    (x : Fin T → Fin dq → B16) (hall : ∀ j c, (x j c).fin ∧ |(x j c).val| ≤ 2 ^ 20) (j : Fin T) (hj : PlainRow (x j)) :
    K.layer host.grp (layerOf vetoT us) x j = x j := by
  have hOk2 : K.Ok2 (1 / 1000000) mq 4096 (shapes Vq dq Hq Gq mq Fq) (normLens dq mq) := hK.1.toOk2
  show K.layerG true host.grp (layerOf vetoT us) x j = x j
  exact layer_quiet2 hOk2 (by norm_num) (quiet2_of_chk hv hL1 hus x) x j j hT hall rfl hj

end TM.Arith

#print axioms TM.Arith.quiet_of_chk
