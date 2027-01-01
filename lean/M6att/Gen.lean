/-
M6att.Gen: generic facts for the attention of an M6 kit-v1 block at the marker (contract v3, and EqRowsW for the keys).
* `key_rows`: key rows that are all 2^-4 times the veto (finite checks) give one entry per column, 2^-4 v_c;
* `raw_key_ord`: at an ordinary row (veto condition of the table certificate), the stored raw key is at most -1000 (the derivation of
  M3.OrdKey.ord_key with 2^-4 instead of 2^-3);
* `rms_const`: a vector of equal entries <= -1 normalises to -1 in every entry (rms_tight, round_known);
* `key_ord`: every key entry of an ordinary row is exactly -1 (EqRowsW, the key shape, T <= Tmax: the 1024 raw keys are equal);
* `key_zero`: if every product of a key row with the row is 0, every key entry is 0;
* `exDot_neg1`, `prof_bounds`: the exactly rotated dot product with the key -1 is a profile prR; its bounds from a kernel run.
-/
import M3.HeadGen
import M3.ProfBound
import M3.DesThm
import NetSem2.Quiet2
import NetSem2.Compose
import NetSem2.M6Sum
import Cert.BlockSum
import Cert.Encode
import Cert.BlockChk
import M6att.EqW

set_option maxRecDepth 100000

open scoped BigOperators
open B16 NetSem

namespace M6att

open NetSem NetSem2 NetSem2.M3 Cert

variable {K : Kernel} {eps base : ℝ} {Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}

/-! ### the bit pattern of -1 -/

theorem iv_m1 : iv 49024 = -(2 ^ 133) := by decide

theorem bv_m1 : (bv 49024).fin ∧ (bv 49024).val = -1 ∧ 2 ≤ (bv 49024).ex ∧ lgap (bv 49024) = 2 ^ 125 := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  rw [val_iv, iv_m1]
  norm_num [zpow_neg]

/-! ### key rows that are 2^-4 times the veto -/

/-- the entry of a key row that is 2^-4 times the veto -/
theorem key_entry {rows : List RowSpec} {vq : Nat} (hrow : rows.all (fun r => r.vexp == some (-4) && r.rest.isEmpty) = true)
    (hidx : (List.range 1024).all (fun i => (rows.find? (fun r => r.i == i)).isSome) = true) (i : ℕ) (hi : i < 1024)
    (c : Fin 1024) :
    bentry rows vq i c = (if fld vq c.val % 32768 = 0 then bv 0 else bv (encode (vInt vq c.val) (-4))) := by
  have hs := all_range hidx i hi
  cases hf : rows.find? (fun r => r.i == i) with
  | none => rw [hf] at hs; exact absurd hs (by decide)
  | some r =>
    have hmem : r ∈ rows := List.mem_of_find?_eq_some hf
    have hr := List.all_eq_true.mp hrow r hmem
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hr
    obtain ⟨hv, hre⟩ := hr
    unfold bentry entryBits
    rw [hf]
    simp only [hv, hre]
    split_ifs <;> rfl

theorem key_rows {rows : List RowSpec} {vq : Nat} (hrow : rows.all (fun r => r.vexp == some (-4) && r.rest.isEmpty) = true)
    (hidx : (List.range 1024).all (fun i => (rows.find? (fun r => r.i == i)).isSome) = true)
    (henc : (List.range 1024).all (fun c => encOk (vInt vq c) (-4)) = true) (i : ℕ) (hi : i < 1024) (c : Fin 1024) :
    bentry rows vq i c = bentry rows vq 0 c ∧ (bentry rows vq i c).fin ∧
      (bentry rows vq i c).val = (2:ℝ) ^ (-4:ℤ) * vecV vq 1024 c := by
  refine ⟨by rw [key_entry hrow hidx i hi, key_entry hrow hidx 0 (by norm_num)], ?_⟩
  rw [key_entry hrow hidx i hi]
  by_cases h0 : fld vq c.val % 32768 = 0
  · rw [if_pos h0]
    have hvi : vInt vq c.val = 0 := by unfold vInt; rw [h0]; simp
    have hvv : vecV vq 1024 c = 0 := by unfold vecV; rw [vdec_eq_vInt, hvi]; simp
    refine ⟨by rw [bv_zero]; decide, ?_⟩
    rw [hvv, mul_zero, bv_zero, NetSem2.val_zero16]
  · rw [if_neg h0]
    have he := all_range henc c.val c.isLt
    obtain ⟨hfin, hval⟩ := encode_val (vInt vq c.val) (-4) he
    rw [encB_eq_bv] at hfin hval
    refine ⟨hfin, ?_⟩
    rw [hval]
    unfold vecV; rw [vdec_eq_vInt]; ring

/-- |x_c| <= 32 rho for a row of 1024 entries (as M3.OrdKey.abs_div_rho_le32) -/
theorem abs_div_rho_le32' (heps : 0 < eps) (x : Fin 1024 → B16) (c : Fin 1024) : |(x c).val / rho eps x| ≤ 32 := by
  have hr := rho_pos heps x
  rw [abs_div, abs_of_pos hr, div_le_iff₀ hr]
  have h1 : (x c).val ^ 2 ≤ ∑ c', (x c').val ^ 2 := Finset.single_le_sum (fun c' _ => sq_nonneg ((x c').val)) (Finset.mem_univ c)
  have h2 := rho_sq heps x
  rw [Fintype.card_fin] at h2
  have h3 : (x c).val ^ 2 ≤ (32 * rho eps x) ^ 2 := by
    have : (∑ c', (x c').val ^ 2) ≤ 1024 * rho eps x ^ 2 := by
      rw [h2]; have : (1024:ℝ) * eps ≥ 0 := by positivity
      push_cast; linarith
    nlinarith
  exact (abs_le_of_sq_le_sq' h3 (by positivity)).2 |> fun h => abs_le.mpr ⟨(abs_le_of_sq_le_sq' h3 (by positivity)).1, h⟩

/-! ### the stored raw key of an ordinary row -/

set_option maxHeartbeats 2000000 in
/-- **the raw key of an ordinary row is at most -1000** (M3.OrdKey.ord_key's derivation for a row 2^-4 * veto) -/
theorem raw_key_ord (hK : K.Ok3 eps base 64 Tmax Pmax Ws Ns) (heps0 : 0 < eps) (hd : Sz2 Ns 1024)
    (hsk : Sh2 Ws (Fin 8 × HD 64) (Fin 1024)) {T : ℕ} (A : Layer 1024 16 8 64 3072) (hn1 : ∀ c, A.n1 c = bv 16256) {vq : Nat}
    (i : Fin 8 × HD 64) (hw63 : ∀ c, (A.k i c).fin ∧ (A.k i c).val = (2:ℝ) ^ (-4:ℤ) * vecV vq 1024 c)
    (hV0 : ∑ c : Fin 1024, |vecV vq 1024 c| ≤ 200000) (x : Fin T → Fin 1024 → B16) (j : Fin T)
    (hxf : ∀ c, (x j c).fin ∧ |(x j c).val| ≤ 2 ^ 20) {Kv : ℝ} (hKv : 18000 ≤ Kv)
    (hveto : ∑ c, vecV vq 1024 c * (x j c).val + (∑ c, |vecV vq 1024 c * (x j c).val|) / 100 ≤ -Kv * rho eps (x j)) :
    (K.lin A.k (K.norm A.n1 x) j i).fin ∧ (K.lin A.k (K.norm A.n1 x) j i).val ≤ -1000 ∧
      |(K.lin A.k (K.norm A.n1 x) j i).val| ≤ 2 ^ 21 := by
  set a := K.norm A.n1 x with ha_def
  have hw : ∀ c, (A.n1 c).fin ∧ (A.n1 c).val = 1 := fun c => by rw [hn1]; exact bv_one
  have hx56 : ∀ c, |(x j c).val| ≤ (2:ℝ) ^ (56:ℤ) := fun c => (hxf c).2.trans (by norm_num)
  have hcard : Sz2 Ns (Fintype.card (Fin 1024)) := by rw [Fintype.card_fin]; exact hd
  have hone := fun c => norm_one2 hK.toOk2 heps0 A.n1 x j c (hw c) (fun c => (hxf c).1) hx56 hcard
  set ρ := rho eps (x j) with hρ_def
  have hρ : 0 < ρ := rho_pos heps0 (x j)
  have h134 : (2:ℝ) ^ (-134:ℤ) ≤ 1 / 2 ^ 100 := by norm_num [zpow_neg]
  have h134p : (0:ℝ) < (2:ℝ) ^ (-134:ℤ) := by positivity
  have haerr : ∀ c, |(a j c).val - (x j c).val / ρ| ≤ |(x j c).val / ρ| / 200 + (2:ℝ) ^ (-134:ℤ) := fun c => (hone c).2.2
  have h32 : ∀ c, |(x j c).val / ρ| ≤ 32 := fun c => abs_div_rho_le32' heps0 (x j) c
  have haf : ∀ c, (a j c).fin := fun c => (hone c).1
  have hab : ∀ c, |(a j c).val| ≤ 33 := by
    intro c
    have := abs_le_of_close (haerr c)
    have := h32 c
    have := abs_nonneg ((x j c).val / ρ)
    linarith
  have hsum_abs : ∑ c, |(A.k i c).val * (a j c).val| ≤ (2:ℝ) ^ (-4:ℤ) * (200000 * 33) := by
    have : ∀ c, |(A.k i c).val * (a j c).val| = (2:ℝ) ^ (-4:ℤ) * (|vecV vq 1024 c| * |(a j c).val|) := by
      intro c; rw [(hw63 c).2, abs_mul, abs_mul, abs_of_pos (by positivity : (0:ℝ) < (2:ℝ) ^ (-4:ℤ))]; ring
    rw [Finset.sum_congr rfl fun c _ => this c, ← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc ∑ c, |vecV vq 1024 c| * |(a j c).val| ≤ ∑ c, |vecV vq 1024 c| * 33 :=
          Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hab c) (abs_nonneg _)
      _ = (∑ c, |vecV vq 1024 c|) * 33 := by rw [Finset.sum_mul]
      _ ≤ 200000 * 33 := mul_le_mul_of_nonneg_right hV0 (by norm_num)
  obtain ⟨t, ht, hrt⟩ := hK.lin_ok A.k a j i hsk (fun c => (hw63 c).1) haf (hsum_abs.trans (by norm_num))
  have hveto' : ∑ c, vecV vq 1024 c * ((x j c).val / ρ) + (∑ c, |vecV vq 1024 c| * |(x j c).val / ρ|) / 100 ≤ -Kv := by
    have e1 : ∑ c, vecV vq 1024 c * ((x j c).val / ρ) = (∑ c, vecV vq 1024 c * (x j c).val) / ρ := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun c _ => by ring
    have e2 : ∑ c, |vecV vq 1024 c| * |(x j c).val / ρ| = (∑ c, |vecV vq 1024 c * (x j c).val|) / ρ := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun c _ => ?_
      rw [abs_div, abs_of_pos hρ, abs_mul]; ring
    rw [e1, e2]
    have e3 : (∑ c, vecV vq 1024 c * (x j c).val) / ρ + (∑ c, |vecV vq 1024 c * (x j c).val|) / ρ / 100 =
        ((∑ c, vecV vq 1024 c * (x j c).val) + (∑ c, |vecV vq 1024 c * (x j c).val|) / 100) / ρ := by ring
    rw [e3, div_le_iff₀ hρ]
    linarith
  obtain ⟨V1, hV1⟩ : ∃ V1 : ℝ, V1 = ∑ c, |vecV vq 1024 c| * |(x j c).val / ρ| := ⟨_, rfl⟩
  rw [← hV1] at hveto'
  have hV1n : 0 ≤ V1 := by rw [hV1]; exact Finset.sum_nonneg fun c _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hS1 : ∑ c, vecV vq 1024 c * (a j c).val ≤ -Kv - V1 / 200 + (2:ℝ) ^ (-134:ℤ) * 200000 := by
    have : ∀ c, vecV vq 1024 c * (a j c).val ≤ vecV vq 1024 c * ((x j c).val / ρ) +
        |vecV vq 1024 c| * (|(x j c).val / ρ| / 200 + (2:ℝ) ^ (-134:ℤ)) := by
      intro c
      have e : vecV vq 1024 c * (a j c).val = vecV vq 1024 c * ((x j c).val / ρ) +
          vecV vq 1024 c * ((a j c).val - (x j c).val / ρ) := by ring
      rw [e]
      have : vecV vq 1024 c * ((a j c).val - (x j c).val / ρ) ≤
          |vecV vq 1024 c| * (|(x j c).val / ρ| / 200 + (2:ℝ) ^ (-134:ℤ)) := by
        calc _ ≤ |vecV vq 1024 c * ((a j c).val - (x j c).val / ρ)| := le_abs_self _
          _ = |vecV vq 1024 c| * |(a j c).val - (x j c).val / ρ| := abs_mul _ _
          _ ≤ _ := mul_le_mul_of_nonneg_left (haerr c) (abs_nonneg _)
      linarith
    have hs := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) => this c
    rw [Finset.sum_add_distrib] at hs
    have e3 : ∑ c, |vecV vq 1024 c| * (|(x j c).val / ρ| / 200 + (2:ℝ) ^ (-134:ℤ)) =
        V1 / 200 + (2:ℝ) ^ (-134:ℤ) * ∑ c, |vecV vq 1024 c| := by
      rw [hV1, Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun c _ => by ring
    rw [e3] at hs
    have : (2:ℝ) ^ (-134:ℤ) * ∑ c, |vecV vq 1024 c| ≤ (2:ℝ) ^ (-134:ℤ) * 200000 := mul_le_mul_of_nonneg_left hV0 h134p.le
    linarith
  have hS2 : ∑ c, |vecV vq 1024 c| * |(a j c).val| ≤ V1 * (201 / 200) + (2:ℝ) ^ (-134:ℤ) * 200000 := by
    have : ∀ c, |vecV vq 1024 c| * |(a j c).val| ≤ |vecV vq 1024 c| * |(x j c).val / ρ| * (201 / 200) +
        |vecV vq 1024 c| * (2:ℝ) ^ (-134:ℤ) := by
      intro c
      have h1 := abs_le_of_close (haerr c)
      have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg (vecV vq 1024 c))
      have e : |vecV vq 1024 c| * (|(x j c).val / ρ| + (|(x j c).val / ρ| / 200 + (2:ℝ) ^ (-134:ℤ))) =
          |vecV vq 1024 c| * |(x j c).val / ρ| * (201 / 200) + |vecV vq 1024 c| * (2:ℝ) ^ (-134:ℤ) := by ring
      linarith
    have hs := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) => this c
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul] at hs
    have : (∑ c, |vecV vq 1024 c|) * (2:ℝ) ^ (-134:ℤ) ≤ 200000 * (2:ℝ) ^ (-134:ℤ) :=
      mul_le_mul_of_nonneg_right hV0 h134p.le
    linarith
  have hsumW : ∑ c, (|(A.k i c).val| + |(a j c).val|) ≤ 200000 + 1024 * 33 := by
    rw [Finset.sum_add_distrib]
    have e : ∑ c, |(A.k i c).val| = (2:ℝ) ^ (-4:ℤ) * ∑ c, |vecV vq 1024 c| := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_
      rw [(hw63 c).2, abs_mul, abs_of_pos (by positivity : (0:ℝ) < (2:ℝ) ^ (-4:ℤ))]
    rw [e]
    have h1 : (2:ℝ) ^ (-4:ℤ) * ∑ c, |vecV vq 1024 c| ≤ 200000 := by
      have : (2:ℝ) ^ (-4:ℤ) ≤ 1 := by norm_num [zpow_neg]
      nlinarith [Finset.sum_nonneg fun c (_ : c ∈ (Finset.univ : Finset (Fin 1024))) => abs_nonneg (vecV vq 1024 c)]
    have h2 : ∑ c : Fin 1024, |(a j c).val| ≤ ∑ _c : Fin 1024, (33:ℝ) := Finset.sum_le_sum fun c _ => hab c
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    push_cast at h2
    linarith
  have hprod_eq : ∑ c, (A.k i c).val * (a j c).val = (2:ℝ) ^ (-4:ℤ) * ∑ c, vecV vq 1024 c * (a j c).val := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by rw [(hw63 c).2]; ring
  have habs_eq : ∑ c, |(A.k i c).val * (a j c).val| = (2:ℝ) ^ (-4:ℤ) * ∑ c, |vecV vq 1024 c| * |(a j c).val| := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_
    rw [(hw63 c).2, abs_mul, abs_mul, abs_of_pos (by positivity : (0:ℝ) < (2:ℝ) ^ (-4:ℤ))]; ring
  have hterr := ht.err
  rw [hprod_eq, habs_eq] at hterr
  have ht_le : t ≤ -1124 := by
    have a1 := (abs_le.mp hterr).2
    have h8 : (2:ℝ) ^ (-8:ℤ) = 1 / 256 := by norm_num [zpow_neg]
    have h3 : (2:ℝ) ^ (-4:ℤ) = 1 / 16 := by norm_num [zpow_neg]
    have h126 : (2:ℝ) ^ (-126:ℤ) ≤ 1 / 2 ^ 100 := by norm_num [zpow_neg]
    have h126p : (0:ℝ) < (2:ℝ) ^ (-126:ℤ) := by positivity
    rw [h8, h3] at a1
    have b1 : (2:ℝ) ^ (-126:ℤ) * ∑ c, (|(A.k i c).val| + |(a j c).val|) ≤ (2:ℝ) ^ (-126:ℤ) * (200000 + 1024 * 33) :=
      mul_le_mul_of_nonneg_left hsumW h126p.le
    have b2 : (2:ℝ) ^ (-126:ℤ) * (200000 + 1024 * 33) ≤ 1 / 2 ^ 80 := by
      calc (2:ℝ) ^ (-126:ℤ) * (200000 + 1024 * 33) ≤ 1 / 2 ^ 100 * (200000 + 1024 * 33) :=
            mul_le_mul_of_nonneg_right h126 (by norm_num)
        _ ≤ 1 / 2 ^ 80 := by norm_num
    have b3 : (2:ℝ) ^ (-134:ℤ) * 200000 ≤ 1 / 2 ^ 80 := by
      calc (2:ℝ) ^ (-134:ℤ) * 200000 ≤ 1 / 2 ^ 100 * 200000 := mul_le_mul_of_nonneg_right h134 (by norm_num)
        _ ≤ 1 / 2 ^ 80 := by norm_num
    linarith [hS1, hS2, hV1n, b1, b2, b3, hKv]
  have hS1a : |∑ c, vecV vq 1024 c * (a j c).val| ≤ 200000 * 33 := by
    calc |∑ c, vecV vq 1024 c * (a j c).val| ≤ ∑ c, |vecV vq 1024 c * (a j c).val| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ c, |vecV vq 1024 c| * |(a j c).val| := by simp only [abs_mul]
      _ ≤ ∑ c, |vecV vq 1024 c| * 33 := Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hab c) (abs_nonneg _)
      _ = (∑ c, |vecV vq 1024 c|) * 33 := by rw [Finset.sum_mul]
      _ ≤ 200000 * 33 := mul_le_mul_of_nonneg_right hV0 (by norm_num)
  have hS2a : ∑ c, |vecV vq 1024 c| * |(a j c).val| ≤ 200000 * 33 := by
    calc ∑ c, |vecV vq 1024 c| * |(a j c).val| ≤ ∑ c, |vecV vq 1024 c| * 33 :=
          Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hab c) (abs_nonneg _)
      _ = (∑ c, |vecV vq 1024 c|) * 33 := by rw [Finset.sum_mul]
      _ ≤ 200000 * 33 := mul_le_mul_of_nonneg_right hV0 (by norm_num)
  have htabs : |t| ≤ 2000000 := by
    have a1 := abs_le_of_close hterr
    have h8 : (2:ℝ) ^ (-8:ℤ) = 1 / 256 := by norm_num [zpow_neg]
    have h3 : (2:ℝ) ^ (-4:ℤ) = 1 / 16 := by norm_num [zpow_neg]
    have h126p : (0:ℝ) < (2:ℝ) ^ (-126:ℤ) := by positivity
    rw [h8, h3] at a1
    have e1 : |(1:ℝ) / 16 * ∑ c, vecV vq 1024 c * (a j c).val| ≤ 1 / 16 * (200000 * 33) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 16)]; exact mul_le_mul_of_nonneg_left hS1a (by norm_num)
    have b1 : (2:ℝ) ^ (-126:ℤ) * ∑ c, (|(A.k i c).val| + |(a j c).val|) ≤ 1 := by
      have b0 := mul_le_mul_of_nonneg_left hsumW h126p.le
      have b00 : (2:ℝ) ^ (-126:ℤ) * (200000 + 1024 * 33) ≤ 1 := by norm_num [zpow_neg]
      linarith
    have b2 : (1:ℝ) / 256 * (1 / 16 * ∑ c, |vecV vq 1024 c| * |(a j c).val|) ≤ 1 / 256 * (1 / 16 * (200000 * 33)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num); exact mul_le_mul_of_nonneg_left hS2a (by norm_num)
    linarith
  have hraw := hrt.err (htabs.trans (by norm_num))
  have ha := abs_le.mp hraw
  have htn : t < 0 := by linarith
  rw [abs_of_neg htn] at ha
  have h134' : (2:ℝ) ^ (-134:ℤ) ≤ 1 := by norm_num [zpow_neg]
  refine ⟨hrt.fin, by linarith [ha.2], ?_⟩
  have := abs_le_of_close hraw
  have h21 : (2:ℝ) ^ 21 = 2097152 := by norm_num
  rw [h21]
  linarith

/-! ### a vector of equal entries normalises to -1 -/

/-- **a vector of equal entries at most -1 normalises to -1** (rms_tight; the exact value is within eps of -1) -/
theorem rms_const (hK : K.Ok3 eps base 64 Tmax Pmax Ws Ns) (heps0 : 0 < eps) (heps1 : eps ≤ 1 / 10 ^ 5) {I κ : Type} [Fintype κ]
    (hsz : Sz2 Ns (Fintype.card κ)) (hcard0 : 0 < Fintype.card κ) (Y : I → κ → B16) (i : I) (c0 : κ)
    (hc : ∀ c, Y i c = Y i c0) (hfin : (Y i c0).fin) (hneg : (Y i c0).val ≤ -1) (hbig : |(Y i c0).val| ≤ 2 ^ 56) (c : κ) :
    (K.rms Y i c).fin ∧ (K.rms Y i c).val = -1 := by
  set a := (Y i c0).val with ha
  have hYc : ∀ c, (Y i c).val = a := fun c => by rw [hc c]
  have hfin' : ∀ c, (Y i c).fin := fun c => by rw [hc c]; exact hfin
  have hbig' : ∀ c, |(Y i c).val| ≤ (2:ℝ) ^ (56:ℤ) := fun c => by rw [hYc c]; exact hbig.trans (by norm_num)
  have hc0 : (Fintype.card κ : ℝ) ≠ 0 := by exact_mod_cast hcard0.ne'
  have hsum : (∑ c, (Y i c).val ^ 2) / Fintype.card κ = a ^ 2 := by
    rw [Finset.sum_congr rfl (fun c _ => show (Y i c).val ^ 2 = a ^ 2 by rw [hYc c]), Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_div_cancel_left₀ _ hc0]
  have hrho : rho eps (Y i) = Real.sqrt (a ^ 2 + eps) := by unfold rho; rw [hsum]
  have hpos : 0 < a ^ 2 + eps := by positivity
  have hsq : Real.sqrt (a ^ 2 + eps) ^ 2 = a ^ 2 + eps := Real.sq_sqrt hpos.le
  have hsqpos : 0 < Real.sqrt (a ^ 2 + eps) := Real.sqrt_pos.mpr hpos
  set s0 := a / Real.sqrt (a ^ 2 + eps) with hs0
  have ha1 : 1 ≤ a ^ 2 := by nlinarith
  have hs0neg : s0 < 0 := div_neg_of_neg_of_pos (by linarith) hsqpos
  have hs0sq : s0 ^ 2 = a ^ 2 / (a ^ 2 + eps) := by rw [hs0, div_pow, hsq]
  have hs0ge : -1 ≤ s0 := by
    have : s0 ^ 2 ≤ 1 := by rw [hs0sq, div_le_one hpos]; linarith
    nlinarith
  have hclose : |s0 + 1| ≤ eps := by
    have h1 : (1 + s0) * (1 - s0) = eps / (a ^ 2 + eps) := by
      have : (1 + s0) * (1 - s0) = 1 - s0 ^ 2 := by ring
      rw [this, hs0sq]; field_simp; ring
    have h2 : eps / (a ^ 2 + eps) ≤ eps := by
      rw [div_le_iff₀ hpos]; nlinarith
    have h3 : 0 ≤ 1 + s0 := by linarith
    rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ s0 + 1)]
    nlinarith
  have hnormal : (2:ℝ) ^ (-126:ℤ) ≤ |(Y i c).val / rho eps (Y i)| := by
    rw [hYc c, hrho, ← hs0, abs_of_neg hs0neg]
    have h126 : (2:ℝ) ^ (-126:ℤ) ≤ 1 / 2 := by norm_num [zpow_neg]
    have he2 : eps ≤ 1 / 2 := by linarith [heps1]
    have hc2 : s0 + 1 ≤ eps := (abs_le.mp hclose).2
    have hs1 : (1:ℝ) / 2 ≤ -s0 := by linarith
    exact h126.trans hs1
  obtain ⟨t, ht, hr⟩ := hK.rms_tight Y i hsz hfin' hbig' c hnormal
  rw [hYc c, hrho, ← hs0] at ht
  have hts : |t - s0| ≤ (2:ℝ) ^ (-16:ℤ) := by
    have : |s0| ≤ 1 := by rw [abs_of_neg hs0neg]; linarith
    have h16 : (0:ℝ) ≤ (2:ℝ) ^ (-16:ℤ) := by positivity
    calc |t - s0| ≤ (2:ℝ) ^ (-16:ℤ) * |s0| := ht
      _ ≤ (2:ℝ) ^ (-16:ℤ) * 1 := mul_le_mul_of_nonneg_left this h16
      _ = (2:ℝ) ^ (-16:ℤ) := mul_one _
  obtain ⟨hbf, hbv, hbex, hbl⟩ := bv_m1
  refine ⟨hr.fin, ?_⟩
  have hk := round_known hbf hbex hr (by
    rw [hbv, hbl]
    have e : |t - -1| ≤ |t - s0| + |s0 + 1| := by
      have : t - -1 = (t - s0) + (s0 + 1) := by ring
      rw [this]; exact abs_add_le _ _
    have h16 : (2:ℝ) ^ (-16:ℤ) = 1 / 65536 := by norm_num [zpow_neg]
    have h133 : ((2 ^ 125 : ℤ) : ℝ) * (2:ℝ) ^ (-133:ℤ) = 1 / 256 := by
      norm_num [zpow_neg]
    rw [h133]
    rw [h16] at hts
    have : eps ≤ 1 / 10 ^ 5 := heps1
    linarith)
  rw [hk, hbv]

/-! ### keys of an ordinary row and of the marker -/

/-- K.norm with the weight 1 at an entry of known exact value -/
theorem norm_one_exact (hK : K.Ok3 eps base 64 Tmax Pmax Ws Ns) {I κ : Type} [Fintype κ] (w : κ → B16) (Y : I → κ → B16) (i : I) (f : κ)
    (hw : (w f).fin ∧ (w f).val = 1) {b : B16} (hb : b.fin) (hr : (K.rms Y i f).fin ∧ (K.rms Y i f).val = b.val)
    (hbb : |b.val| ≤ 2 ^ 100) : (K.norm w Y i f).fin ∧ (K.norm w Y i f).val = b.val := by
  have hm := hK.mul_ok (fun ic : I × κ => w ic.2) (fun ic => K.rms Y ic.1 ic.2) (i, f) hw.1 hr.1 (by
    show |(w f).val * (K.rms Y i f).val| ≤ (2:ℝ) ^ (120:ℤ)
    rw [hw.2, hr.2, one_mul]; exact hbb.trans (by norm_num))
  have e : K.norm w Y i f = K.mul (fun ic : I × κ => w ic.2) (fun ic => K.rms Y ic.1 ic.2) (i, f) := rfl
  rw [e]
  exact ⟨hm.fin, hm.exact hb (by show (w f).val * (K.rms Y i f).val = b.val; rw [hw.2, hr.2, one_mul])⟩

/-- **every key entry of an ordinary row is exactly -1** (key rows 2^-4 * veto, EqRowsW, the veto condition) -/
theorem key_ord (hK : K.Ok3 eps base 64 Tmax Pmax Ws Ns) (heps0 : 0 < eps) (heps1 : eps ≤ 1 / 10 ^ 5) (hE : K.EqRowsW Ws Tmax)
    (hd : Sz2 Ns 1024) (hm : Sz2 Ns 128) (hsk : Sh2 Ws (Fin 8 × HD 64) (Fin 1024)) {T : ℕ} (hT : T ≤ Tmax)
    (A : Layer 1024 16 8 64 3072)
    (hn1 : ∀ c, A.n1 c = bv 16256) (hkn : ∀ f, A.kn f = bv 16256) {vq : Nat}
    (hkeq : ∀ i c, A.k i c = A.k (0, (0, 0)) c)
    (hkv : ∀ c, (A.k (0, (0, 0)) c).fin ∧ (A.k (0, (0, 0)) c).val = (2:ℝ) ^ (-4:ℤ) * vecV vq 1024 c)
    (hV0 : ∑ c : Fin 1024, |vecV vq 1024 c| ≤ 200000) (x : Fin T → Fin 1024 → B16) (j : Fin T)
    (hxf : ∀ c, (x j c).fin ∧ |(x j c).val| ≤ 2 ^ 20) {Kv : ℝ} (hKv : 18000 ≤ Kv)
    (hveto : ∑ c, vecV vq 1024 c * (x j c).val + (∑ c, |vecV vq 1024 c * (x j c).val|) / 100 ≤ -Kv * rho eps (x j))
    (g : Fin 8) (f : HD 64) :
    (K.norm A.kn (fun (i : Fin 8 × Fin T) f => K.lin A.k (K.norm A.n1 x) i.2 (i.1, f)) (g, j) f).fin ∧
    (K.norm A.kn (fun (i : Fin 8 × Fin T) f => K.lin A.k (K.norm A.n1 x) i.2 (i.1, f)) (g, j) f).val = -1 := by
  set Y : Fin 8 × Fin T → HD 64 → B16 := fun (i : Fin 8 × Fin T) f => K.lin A.k (K.norm A.n1 x) i.2 (i.1, f) with hY
  have heq : ∀ f', Y (g, j) f' = K.lin A.k (K.norm A.n1 x) j (0, (0, 0)) := by
    intro f'
    exact hE A.k (K.norm A.n1 x) j (g, f') (0, (0, 0)) hsk hT (funext fun c => hkeq (g, f') c)
  obtain ⟨r1, r2, r3⟩ := raw_key_ord hK heps0 hd hsk A hn1 (0, (0, 0)) hkv hV0 x j hxf hKv hveto
  have hcard128 : Sz2 Ns (Fintype.card (HD 64)) := by
    have : Fintype.card (HD 64) = 128 := by simp [HD]
    rw [this]; exact hm
  have hc : ∀ f', Y (g, j) f' = Y (g, j) (0, 0) := fun f' => by rw [heq f', heq (0, 0)]
  have hY0 : Y (g, j) (0, 0) = K.lin A.k (K.norm A.n1 x) j (0, (0, 0)) := heq (0, 0)
  have hrms := rms_const hK heps0 heps1 hcard128 (by simp [HD]) Y (g, j) (0, 0) hc (by rw [hY0]; exact r1)
    (by rw [hY0]; linarith) (by rw [hY0]; exact r3.trans (by norm_num)) f
  obtain ⟨hbf, hbv, -, -⟩ := bv_m1
  have hw : (A.kn f).fin ∧ (A.kn f).val = 1 := by rw [hkn]; exact bv_one
  have := norm_one_exact hK A.kn Y (g, j) f hw hbf (by rw [hbv]; exact hrms) (by rw [hbv]; norm_num)
  rw [hbv] at this
  exact this

/-- **every key entry is 0** where every product of a key row with the normalised row is 0 -/
theorem key_zero (hK : K.Ok3 eps base 64 Tmax Pmax Ws Ns) (heps0 : 0 < eps) (hd : Sz2 Ns 1024) (hm : Sz2 Ns 128)
    (hsk : Sh2 Ws (Fin 8 × HD 64) (Fin 1024)) {T : ℕ} (A : Layer 1024 16 8 64 3072) (hn1 : ∀ c, A.n1 c = bv 16256)
    (hkn : ∀ f, A.kn f = bv 16256) (hkf : ∀ i c, (A.k i c).fin)
    (x : Fin T → Fin 1024 → B16) (j : Fin T) (hxf : ∀ c, (x j c).fin ∧ |(x j c).val| ≤ 2 ^ 20)
    (hz : ∀ i c, (A.k i c).val = 0 ∨ (x j c).val = 0) (g : Fin 8) (f : HD 64) :
    (K.norm A.kn (fun (i : Fin 8 × Fin T) f => K.lin A.k (K.norm A.n1 x) i.2 (i.1, f)) (g, j) f).fin ∧
    (K.norm A.kn (fun (i : Fin 8 × Fin T) f => K.lin A.k (K.norm A.n1 x) i.2 (i.1, f)) (g, j) f).val = 0 := by
  set Y : Fin 8 × Fin T → HD 64 → B16 := fun (i : Fin 8 × Fin T) f => K.lin A.k (K.norm A.n1 x) i.2 (i.1, f) with hY
  have hw1 : ∀ c, (A.n1 c).fin ∧ (A.n1 c).val = 1 := fun c => by rw [hn1]; exact bv_one
  have hx56 : ∀ c, |(x j c).val| ≤ (2:ℝ) ^ (56:ℤ) := fun c => (hxf c).2.trans (by norm_num)
  have hcard : Sz2 Ns (Fintype.card (Fin 1024)) := by rw [Fintype.card_fin]; exact hd
  have hone := fun c => norm_one2 hK.toOk2 heps0 A.n1 x j c (hw1 c) (fun c => (hxf c).1) hx56 hcard
  have ha0 : ∀ c, (x j c).val = 0 → (K.norm A.n1 x j c).val = 0 := by
    intro c h0
    rw [(hone c).2.1]
    exact (rms_zero hK.toOk2 x j c hcard (fun c => (hxf c).1) hx56 h0).2
  have hraw : ∀ f', (Y (g, j) f').fin ∧ (Y (g, j) f').val = 0 := by
    intro f'
    refine lin_zero2 hK.toOk2 A.k (K.norm A.n1 x) j (g, f') hsk (fun c => hkf _ c) (fun c => (hone c).1) (fun c => ?_)
    rcases hz (g, f') c with h | h
    · rw [h, zero_mul]
    · rw [ha0 c h, mul_zero]
  have hcard128 : Sz2 Ns (Fintype.card (HD 64)) := by
    have : Fintype.card (HD 64) = 128 := by simp [HD]
    rw [this]; exact hm
  have hrms := rms_zero hK.toOk2 Y (g, j) f hcard128 (fun f' => (hraw f').1)
    (fun f' => by rw [(hraw f').2, abs_zero]; positivity) (hraw f).2
  have hw : (A.kn f).fin ∧ (A.kn f).val = 1 := by rw [hkn]; exact bv_one
  have := norm_one_exact hK A.kn Y (g, j) f hw (b := bv 0) (by decide) (by rw [bv_zero, NetSem2.val_zero16]; exact hrms)
    (by rw [bv_zero, NetSem2.val_zero16]; norm_num)
  rw [bv_zero, NetSem2.val_zero16] at this
  exact this

/-! ### profiles with the key -1 -/

/-- the exactly rotated dot product with the key -1 in every coordinate -/
theorem exDot_neg1 (x : HD 64 → ℝ) (n : ℝ) :
    exDot 1000000 x (fun _ => -1) n = ∑ i : Fin 64,
      ((-(x (0, i) + x (1, i))) * Real.cos (n * thQ i) - (x (0, i) - x (1, i)) * Real.sin (n * thQ i)) := by
  unfold exDot thQ
  refine Finset.sum_congr rfl fun i _ => by ring

/-- **profile bounds of one head** from its kernel run (no condition at n = 0) -/
theorem prof_bounds {d kh : ℕ} {qP : List (ℤ × ℤ)} {pLo pHi : ℤ} (hq : qP.length = 64)
    (h : ∀ n < 4096, (if n = 0 then true else if n = d then decide (pLo ≤ dotL qP (RotQwen3.WL.map fun w => zpw w n))
      else decide (dotL qP (RotQwen3.WL.map fun w => zpw w n) ≤ pHi)) = true) :
    ∀ n < 4096, n ≠ 0 →
      (n = d → (pLo : ℝ) / 2 ^ (kh + 60) -
        ((∑ f : Fin 64, (|(qP.getD f.val (0, 0)).1| + |(qP.getD f.val (0, 0)).2|) : ℤ) : ℝ) / 2 ^ kh * eN ≤
          prR (fun f => qP.getD f.val (0, 0)) kh n) ∧
      (n ≠ d → prR (fun f => qP.getD f.val (0, 0)) kh n ≤
        (pHi : ℝ) / 2 ^ (kh + 60) + ((∑ f : Fin 64, (|(qP.getD f.val (0, 0)).1| + |(qP.getD f.val (0, 0)).2|) : ℤ) : ℝ) /
          2 ^ kh * eN) := by
  intro n hn hn0
  have hc := h n hn
  rw [if_neg hn0, dotL_powers qP hq n] at hc
  have nP := abs_le.mp (prR_near (fun f => qP.getD f.val (0, 0)) kh n hn.le)
  have hpos : (0:ℝ) < 2 ^ (kh + 60) := by positivity
  refine ⟨fun hd => ?_, fun hd => ?_⟩
  · rw [if_pos hd] at hc
    simp only [decide_eq_true_eq] at hc
    have : (pLo : ℝ) ≤ prZ (fun f => qP.getD f.val (0, 0)) n := by exact_mod_cast hc
    have := div_le_div_of_nonneg_right this hpos.le
    linarith
  · rw [if_neg hd] at hc
    simp only [decide_eq_true_eq] at hc
    have : (prZ (fun f => qP.getD f.val (0, 0)) n : ℝ) ≤ pHi := by exact_mod_cast hc
    have := div_le_div_of_nonneg_right this hpos.le
    linarith

end M6att
