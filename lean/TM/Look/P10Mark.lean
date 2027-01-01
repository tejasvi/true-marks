/-
TM.Look.P10Mark: the MLP of layer 10 at a MARK row after the layer's attention (P10, the MARK rows, second half).
The row y after the attention (`MarkIn`): finite; 1 at the ten anchors; the norm budget 0.03563; 0 on the support of v40; in
the copy and payload columns 0 or a number of exponent field 15..127 (at least 2^-112 in size); in the copy columns at most
51 x 2^-47 in size.  Then the norm returns 16 times each anchor, copy and payload entry (TM.Look.Norm16X), and by the unit
structure of the layer (TM.Look.P10Chk):
* every erasure unit has gate exactly 128 (-120 x 16 + 128 x 16, contract v3's exact sums), so silu leaves it, its up value is
  2^-11 x 16 y_c and its hidden value is exactly y_c;
* every record unit has gate at most -128 (col 10 gives -136,192 x 16; its copy columns give at most 574,464), so its hidden
  value is 0; every other unit has no rows and hidden value 0;
* the down row of a copy or payload column c has -1 at the erasure unit reading c and +-2^-9 at record units: its output is
  exactly -y_c; every other column has no down row and output 0.
So the residual gives 0 in the copy and payload columns and y elsewhere (`mark_mlp`).
-/
import TM.Look.P10
import TM.Look.P10Chk
import TM.Look.Norm16X
import M3.MlpCore
import NetSem.Bridge

set_option maxRecDepth 100000
set_option exponentiation.threshold 600

open scoped BigOperators
open B16 NetSem NetSem2

namespace TM.Look.P10M

open Cert TM.Parse TM.Look.P10C

variable {K : Kernel} {base : ℝ} {m0 Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}

/-! ## 1. Bits -/

/-- 16 times a normal bf16 number with exponent field at most 250 is a bf16 number with exponent field at least 2 -/
theorem scale16 (a : B16) (h1 : 1 ≤ a.ex) (h2 : a.ex ≤ 250) : ∃ b : B16, b.fin ∧ 2 ≤ b.ex ∧ a.val * 16 = b.val := by
  have hlt : a.toNat < 65536 := a.isLt
  have hex : a.ex = a.toNat / 128 % 256 := rfl
  have hneg : a.neg = decide (32768 ≤ a.toNat) := rfl
  have hsm : a.toNat + 512 < 65536 := by omega
  set b : B16 := BitVec.ofNat 16 (a.toNat + 512) with hb
  have hbn : b.toNat = a.toNat + 512 := by
    rw [hb, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hsm
  have hbex : b.ex = a.ex + 4 := by
    show b.toNat / 128 % 256 = _; rw [hbn]; omega
  have hbfr : b.fr = a.fr := by
    show b.toNat % 128 = a.toNat % 128; rw [hbn]; omega
  have hbneg : b.neg = a.neg := by
    show decide (32768 ≤ b.toNat) = _; rw [hbn, hneg]
    exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩
  have hbmag : b.mag = 16 * a.mag := by
    unfold B16.mag
    rw [hbex, hbfr, if_neg (by omega), if_neg (by omega), show a.ex + 4 - 1 = (a.ex - 1) + 4 by omega, pow_add]
    ring
  have hbival : b.ival = 16 * a.ival := by
    unfold B16.ival; rw [hbneg, hbmag]; split_ifs <;> push_cast <;> ring
  refine ⟨b, ?_, ?_, ?_⟩
  · show b.ex ≠ 255; omega
  · omega
  · unfold B16.val; rw [hbival]; push_cast; ring

/-- a bf16 number with exponent field at least 1 is a whole number of size 128..255 times 2^(ex - 134) -/
theorem val_mf (a : B16) (h1 : 1 ≤ a.ex) :
    a.val = ((if a.neg then -((128 + a.fr : ℕ) : ℤ) else ((128 + a.fr : ℕ) : ℤ) : ℤ) : ℝ) * (2:ℝ) ^ ((a.ex : ℤ) - 134) := by
  have hmag : a.mag = (128 + a.fr) * 2 ^ (a.ex - 1) := by unfold B16.mag; rw [if_neg (by omega)]
  have e : (2:ℝ) ^ ((a.ex : ℤ) - 134) = (2:ℝ) ^ (a.ex - 1 : ℕ) * (2:ℝ) ^ (-133:ℤ) := by
    rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]; congr 1; push_cast [Nat.cast_sub h1]; ring
  unfold B16.val B16.ival
  rw [hmag, e]; split_ifs <;> push_cast <;> ring

/-- the size bound of such a number: |m| <= 255 -/
theorem mf_abs (a : B16) : |((if a.neg then -((128 + a.fr : ℕ) : ℤ) else ((128 + a.fr : ℕ) : ℤ) : ℤ))| ≤ 255 ∧
    128 ≤ |((if a.neg then -((128 + a.fr : ℕ) : ℤ) else ((128 + a.fr : ℕ) : ℤ) : ℤ))| := by
  have := a.fr_lt
  split_ifs
  · rw [abs_neg]; push_cast; rw [abs_of_nonneg (by positivity)]; constructor <;> omega
  · push_cast; rw [abs_of_nonneg (by positivity)]; constructor <;> omega

theorem val_bits {b : Nat} {z : ℤ} {n : ℕ} (h : (bv b).ival = z * 2 ^ n) : (bv b).val = z * (2:ℝ) ^ ((n:ℤ) - 133) :=
  val_int h

theorem v49904 : (bv 49904).val = -120 := by
  rw [val_bits (z := -120) (n := 133) (by decide)]; norm_num
theorem v17152 : (bv 17152).val = 128 := by
  rw [val_bits (z := 1) (n := 140) (by decide)]; norm_num
theorem v51205 : (bv 51205).val = -136192 := by
  rw [val_bits (z := -133) (n := 143) (by decide)]; norm_num
theorem v14848 : (bv 14848).val = (2:ℝ) ^ (-11:ℤ) := by
  rw [val_bits (z := 1) (n := 122) (by decide)]; norm_num
theorem v14976 : (bv 14976).val = (2:ℝ) ^ (-10:ℤ) := by
  rw [val_bits (z := 1) (n := 123) (by decide)]; norm_num
theorem v49024 : (bv 49024).val = -1 := by
  rw [val_bits (z := -1) (n := 133) (by decide)]; norm_num
theorem v15104 : (bv 15104).val = (2:ℝ) ^ (-9:ℤ) := by
  rw [val_bits (z := 1) (n := 124) (by decide)]; norm_num
theorem v47872 : (bv 47872).val = -(2:ℝ) ^ (-9:ℤ) := by
  rw [val_bits (z := -1) (n := 124) (by decide)]; norm_num
theorem v16768 : (bv 16768).val = 16 := by
  rw [val_bits (z := 1) (n := 137) (by decide)]; norm_num
theorem vm128 : (bv 49920).val = -128 := by
  rw [val_bits (z := -1) (n := 140) (by decide)]; norm_num

/-! ## 2. Rows of the data -/

theorem find_none_of_lt {l : List RowSpec} (h : l.all (fun r => decide (r.i < 200)) = true) {j : Nat} (hj : 200 ≤ j) :
    l.find? (fun r => r.i == j) = none := by
  rw [List.find?_eq_none]
  intro r hr
  have h1 := List.all_eq_true.mp h r hr
  simp only [decide_eq_true_eq] at h1
  simp only [beq_iff_eq]
  omega

theorem find_some {l : List RowSpec} {j : Nat} {r : RowSpec} (h : l.find? (fun r => r.i == j) = some r) :
    r.i = j ∧ r ∈ l := by
  have h1 := List.find?_some h
  simp only [beq_iff_eq] at h1
  exact ⟨h1, List.mem_of_find?_eq_some h⟩

/-- an entry off the support of the veto: the rest's -/
theorem bentry_off {rows : List RowSpec} {vq j c : Nat} {r : RowSpec} (h : rows.find? (fun r => r.i == j) = some r)
    (hc : fld vq c % 32768 = 0) : bentry rows vq j c = bv (restAt r.rest c) := by
  unfold bentry entryBits; rw [h]; simp only
  split
  · rw [if_pos hc]
  · rfl

/-- an entry of a row without veto part: the rest's -/
theorem bentry_nv {rows : List RowSpec} {vq j c : Nat} {r : RowSpec} (h : rows.find? (fun r => r.i == j) = some r)
    (hv : r.vexp = none) : bentry rows vq j c = bv (restAt r.rest c) := by
  unfold bentry entryBits; rw [h]; simp only; rw [hv]

/-- an entry of a missing row: 0 -/
theorem bentry_missing {rows : List RowSpec} {vq j c : Nat} (h : rows.find? (fun r => r.i == j) = none) :
    bentry rows vq j c = 0#16 := by
  unfold bentry entryBits; rw [h]; rfl

theorem restAt_mem {rest : List (Nat × Nat)} {c : Nat} (h : restAt rest c ≠ 0) :
    ∃ e ∈ rest, e.1 = c ∧ restAt rest c = e.2 := by
  induction rest with
  | nil => simp [restAt] at h
  | cons e es ih =>
    by_cases he : e.1 = c
    · exact ⟨e, List.mem_cons_self .., he, by simp [restAt, he]⟩
    · have h' : restAt es c ≠ 0 := by simpa [restAt, he] using h
      obtain ⟨e', he', h1, h2⟩ := ih h'
      exact ⟨e', List.mem_cons_of_mem _ he', h1, by simp [restAt, he, h2]⟩

theorem restAt_of_mem {rest : List (Nat × Nat)} (hnd : (rest.map (·.1)).Nodup) {e : Nat × Nat} (he : e ∈ rest) :
    restAt rest e.1 = e.2 := by
  induction rest with
  | nil => simp at he
  | cons e0 es ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp he with h | h
    · subst h; simp [restAt]
    · have hne : e0.1 ≠ e.1 := by
        intro hh; apply hnd.1; rw [hh]; exact List.mem_map.mpr ⟨e, h, rfl⟩
      simp [restAt, hne, ih hnd.2 h]

theorem restAt_single (c0 b c : Nat) : restAt [(c0, b)] c = if c0 = c then b else 0 := by
  simp [restAt]

/-! ## 3. The kernel checks, unpacked -/

theorem unit_cases (j : Nat) (hj : j < 9728) :
    (gRow j = none ∧ uRow j = none) ∨ recUnit j = true ∨ (erUnit j (upColOf j) = true ∧ upColOf j ∈ erCols) := by
  by_cases h200 : j < 200
  · have h := List.all_eq_true.mp units_ok j (List.mem_range.mpr h200)
    unfold unitOK at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, Option.isNone_iff_eq_none, decide_eq_true_eq] at h
    rcases h with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · exact Or.inl ⟨find_none_of_lt g_small (by omega), find_none_of_lt u_small (by omega)⟩

theorem erCols_lt' {c : Nat} (hc : c ∈ erCols) : c < 2560 := by
  have := List.all_eq_true.mp erCols_lt c hc; simpa using this

theorem erCols_off' {c : Nat} (hc : c ∈ erCols) : fld vq40 c % 32768 = 0 := by
  have := List.all_eq_true.mp erCols_off c hc; simpa using this

theorem anc_off' {c : Nat} (hc : c ∈ [1, 10, 17]) : fld vq40 c % 32768 = 0 := by
  have := List.all_eq_true.mp anc_off c hc; simpa using this

theorem copy_erCols {c : Nat} (hc : c ∈ Q4.colCopy) : c ∈ erCols := by
  unfold erCols; exact List.mem_append_left _ hc

theorem er_rows {j c : Nat} (h : erUnit j c = true) :
    (∃ r, gRow j = some r ∧ isErGate r = true) ∧ (∃ r, uRow j = some r ∧ r.vexp = none ∧ r.rest = [(c, 14848)]) := by
  unfold erUnit at h
  rw [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  constructor
  · revert h1; cases hg : gRow j with
    | none => simp
    | some r => intro h1; exact ⟨r, rfl, h1⟩
  · revert h2; cases hu : uRow j with
    | none => simp
    | some r =>
      intro h2; simp only [Bool.and_eq_true, beq_iff_eq] at h2
      exact ⟨r, rfl, h2.1, h2.2⟩

theorem rec_rows {j : Nat} (h : recUnit j = true) :
    (∃ r, gRow j = some r ∧ isRecGate r = true) ∧ (∃ r, uRow j = some r ∧ r.vexp = none ∧ r.rest = [(10, 14976)]) := by
  unfold recUnit at h
  rw [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  constructor
  · revert h1; cases hg : gRow j with
    | none => simp
    | some r => intro h1; exact ⟨r, rfl, h1⟩
  · revert h2; cases hu : uRow j with
    | none => simp
    | some r =>
      intro h2; simp only [Bool.and_eq_true, beq_iff_eq] at h2
      exact ⟨r, rfl, h2.1, h2.2⟩

theorem upColOf_of_er {j c : Nat} (h : erUnit j c = true) : upColOf j = c := by
  obtain ⟨_, ⟨r, hu, _, hrest⟩⟩ := er_rows h
  unfold upColOf; rw [hu]; simp [hrest]

theorem g_lt {j : Nat} {r : RowSpec} (h : gRow j = some r) : j < 200 := by
  obtain ⟨hi, hm⟩ := find_some h
  have := List.all_eq_true.mp g_small r hm
  simp only [decide_eq_true_eq] at this
  omega

/-! ## 4. The row after the attention, and its norm -/

/-- **the row after layer 10's attention at a MARK** (what the MLP needs) -/
structure MarkIn (y : Fin 2560 → B16) : Prop where
  fin : ∀ c, (y c).fin
  anc : ∀ c : Fin 2560, c.val ∈ anc → (y c).val = 1
  budget : restSq y ≤ 3563 / 100000
  v40 : ∀ c : Fin 2560, fld vq40 c.val % 32768 ≠ 0 → (y c).val = 0
  er : ∀ c : Fin 2560, c.val ∈ erCols → (y c).val = 0 ∨ (15 ≤ (y c).ex ∧ (y c).ex ≤ 127)
  copy : ∀ c : Fin 2560, c.val ∈ Q4.colCopy → |(y c).val| ≤ 51 * (2:ℝ) ^ (-47:ℤ)

theorem n2_one (c : Fin 2560) : (TM.Look.A10.n2 c).fin ∧ (TM.Look.A10.n2 c).val = 1 := Cert.bv_one

theorem markIn_small {y : Fin 2560 → B16} (hm : MarkIn y) (c : Fin 2560) : |(y c).val| ≤ 1 := by
  by_cases ha : c.val ∈ anc
  · rw [hm.anc c ha]; norm_num
  · have hle : (y c).val ^ 2 ≤ restSq y := by
      unfold restSq
      have e : (if c.val ∈ anc then (0:ℝ) else (y c).val ^ 2) = (y c).val ^ 2 := by simp [ha]
      rw [← e]
      exact Finset.single_le_sum (f := fun c : Fin 2560 => if c.val ∈ anc then (0:ℝ) else (y c).val ^ 2)
        (fun c _ => by split_ifs <;> positivity) (Finset.mem_univ c)
    have h2 : (y c).val ^ 2 ≤ 1 := by linarith [hm.budget]
    exact (sq_le_one_iff_abs_le_one _).mp h2

/-- a nearest bf16 number is at most twice as large as the number it rounds -/
theorem round_abs_le {t : ℝ} {r : B16} (h : IsRound t r) : |r.val| ≤ 2 * |t| := by
  have h0 := h.2 (0#16) (by decide)
  rw [val_zero16, sub_zero] at h0
  have : |r.val| ≤ |t| + |t - r.val| := by
    calc |r.val| = |t - (t - r.val)| := by ring_nf
      _ ≤ |t| + |t - r.val| := abs_sub _ _
  linarith

/-- the normalised MARK row: finite, at most 2^10 in size, 16 at the anchors, 0 on v40, 16 y_c in the copy and payload
columns -/
theorem xhat_mark (hK : K.Ok3 (1 / 1000000) base m0 Tmax Pmax Ws Ns) (hd : Sz2 Ns 2560) {T : ℕ} (h : Fin T → Fin 2560 → B16)
    (p : Fin T) (hm : MarkIn (h p)) :
    (∀ c, (K.norm TM.Look.A10.n2 h p c).fin) ∧
    (∀ c, |(K.norm TM.Look.A10.n2 h p c).val| ≤ 2 ^ 10) ∧
    (∀ c : Fin 2560, c.val ∈ anc → (K.norm TM.Look.A10.n2 h p c).val = 16) ∧
    (∀ c : Fin 2560, fld vq40 c.val % 32768 ≠ 0 → (K.norm TM.Look.A10.n2 h p c).val = 0) ∧
    (∀ c : Fin 2560, c.val ∈ erCols → (K.norm TM.Look.A10.n2 h p c).val = 16 * (h p c).val) := by
  have hn := fun c => norm16X hK rfl hd (w := TM.Look.A10.n2) n2_one h p hm.fin hm.anc hm.budget c
  refine ⟨fun c => (hn c).1, fun c => ?_, fun c hc => ?_, fun c hc => (hn c).2.1 (hm.v40 c hc), fun c hc => ?_⟩
  · -- size: the norm clause of contract v2 and 16 rho >= 1
    obtain ⟨hr1, _⟩ := rho_markX (eps := 1 / 1000000) rfl (h p) hm.anc hm.budget
    have hρ : 0 < rho (1 / 1000000) (h p) := by linarith
    have hs : ∀ c, |(h p c).val| ≤ (2:ℝ) ^ (56:ℤ) := fun c =>
      (markIn_small hm c).trans (by norm_num)
    obtain ⟨t, ht, hr⟩ := hK.rms_ok h p (by simpa using hd) hm.fin hs c
    have hq : |(h p c).val / rho (1 / 1000000) (h p)| ≤ 16 := by
      rw [abs_div, abs_of_pos hρ, div_le_iff₀ hρ]
      have := markIn_small hm c
      nlinarith
    have htb : |t| ≤ 17 := by
      have h1 : |t| ≤ |(h p c).val / rho (1 / 1000000) (h p)| + |t - (h p c).val / rho (1 / 1000000) (h p)| := by
        calc |t| = |(h p c).val / rho (1 / 1000000) (h p) + (t - (h p c).val / rho (1 / 1000000) (h p))| := by ring_nf
          _ ≤ _ := abs_add_le _ _
      have h2 : (2:ℝ) ^ (-10:ℤ) * |(h p c).val / rho (1 / 1000000) (h p)| ≤ 1 := by
        have : (2:ℝ) ^ (-10:ℤ) = 1 / 1024 := by norm_num
        rw [this]; linarith
      linarith
    have hrb : |(K.rms h p c).val| ≤ 34 := by have := round_abs_le hr; linarith
    have hmul := hK.mul_ok (fun ic : Fin T × Fin 2560 => TM.Look.A10.n2 ic.2) (fun ic => K.rms h ic.1 ic.2) (p, c)
      (n2_one c).1 hr.1 (by rw [(n2_one c).2, one_mul]; exact hrb.trans (by norm_num))
    have h3 := round_abs_le hmul
    show |(K.mul (fun ic : Fin T × Fin 2560 => TM.Look.A10.n2 ic.2) (fun ic => K.rms h ic.1 ic.2) (p, c)).val| ≤ 2 ^ 10
    have h4 : |(TM.Look.A10.n2 c).val * (K.rms h p c).val| ≤ 34 := by rw [(n2_one c).2, one_mul]; exact hrb
    have h5 : |(TM.Look.A10.n2 c).val * (K.rms h p c).val| = |((fun ic : Fin T × Fin 2560 => TM.Look.A10.n2 ic.2) (p, c)).val *
        ((fun ic => K.rms h ic.1 ic.2) (p, c)).val| := rfl
    linarith
  · have hb : (bv 16768).fin := by decide
    have hbe : 2 ≤ (bv 16768).ex := by decide
    exact ((hn c).2.2 (bv 16768) hb hbe (by rw [hm.anc c hc, v16768]; norm_num)).trans v16768
  · rcases hm.er c hc with h0 | ⟨h1, h2⟩
    · rw [(hn c).2.1 h0, h0, mul_zero]
    · obtain ⟨b, hbf, hbe, hbv⟩ := scale16 (h p c) (by omega) (by omega)
      rw [(hn c).2.2 b hbf hbe hbv, ← hbv]; ring

/-! ## 5. Gates and up values -/

variable {T : ℕ}

/-- sums of two point masses over Fin 2560 -/
theorem sum_two {a b : Fin 2560} (hab : a ≠ b) (x y : ℤ) :
    ∑ c, (if c = a then x else if c = b then y else 0) = x + y := by
  have : ∀ c : Fin 2560, (if c = a then x else if c = b then y else 0) = (if c = a then x else 0) + (if c = b then y else 0) := by
    intro c
    by_cases h1 : c = a
    · subst h1; simp [hab]
    · simp [h1]
  rw [Finset.sum_congr rfl (fun c _ => this c), Finset.sum_add_distrib]
  simp

/-- **the gate of an erasure unit** at a MARK row: exactly 128 -/
theorem gate_er (hK : K.Ok3 (1 / 1000000) base m0 Tmax Pmax Ws Ns) (hsg : Sh2 Ws (Fin 9728) (Fin 2560))
    (hgf : ∀ j c, (TM.Look.A10.g j c).fin) (xh : Fin T → Fin 2560 → B16) (p : Fin T) (hxf : ∀ c, (xh p c).fin)
    (hx1 : (xh p 1).val = 16) (hx17 : (xh p 17).val = 16)
    (hxv : ∀ c : Fin 2560, fld vq40 c.val % 32768 ≠ 0 → (xh p c).val = 0)
    (j : Fin 9728) {r : RowSpec} (hg : gRow j.val = some r) (hr : isErGate r = true) :
    (K.lin TM.Look.A10.g xh p j).fin ∧ (K.lin TM.Look.A10.g xh p j).val = 128 := by
  have hrest : r.rest = [(1, 49904), (17, 17152)] := by
    unfold isErGate at hr; simp only [Bool.and_eq_true, beq_iff_eq] at hr; exact hr.2
  have hw : ∀ c : Fin 2560, fld vq40 c.val % 32768 = 0 →
      TM.Look.A10.g j c = bv (restAt [(1, 49904), (17, 17152)] c.val) := by
    intro c hc; show bentry B.g vq40 j.val c.val = _; rw [bentry_off hg hc, hrest]
  have h1off : fld vq40 1 % 32768 = 0 := anc_off' (by simp)
  have h17off : fld vq40 17 % 32768 = 0 := anc_off' (by simp)
  have hne : (1 : Fin 2560) ≠ 17 := by decide
  let z : Fin 2560 → ℤ := fun c => if c = 1 then -15 else if c = 17 then 16 else 0
  have hz : ∀ c, (TM.Look.A10.g j c).val * (xh p c).val = (z c : ℝ) * (2:ℝ) ^ (7:ℤ) := by
    intro c
    by_cases h1 : c = 1
    · subst h1
      rw [hw 1 h1off, hx1]
      simp only [z, if_pos rfl]
      rw [show restAt [(1, 49904), (17, 17152)] (1 : Fin 2560).val = 49904 by decide, v49904]; norm_num
    · by_cases h17 : c = 17
      · subst h17
        rw [hw 17 h17off, hx17]
        simp only [z, if_neg hne.symm, if_pos rfl]
        rw [show restAt [(1, 49904), (17, 17152)] (17 : Fin 2560).val = 17152 by decide, v17152]; norm_num
      · have hz0 : z c = 0 := by simp only [z, if_neg h1, if_neg h17]
        rw [hz0, Int.cast_zero, zero_mul]
        by_cases hv : fld vq40 c.val % 32768 = 0
        · have hc1 : c.val ≠ 1 := fun h => h1 (Fin.ext h)
          have hc17 : c.val ≠ 17 := fun h => h17 (Fin.ext h)
          rw [hw c hv, show restAt [(1, 49904), (17, 17152)] c.val = 0 by simp [restAt, Ne.symm hc1, Ne.symm hc17], bv_zero,
            val_zero16, zero_mul]
        · rw [hxv c hv, mul_zero]
  have hnrm : ∀ c, z c = 0 ∨ (Nrm (TM.Look.A10.g j c) ∧ Nrm (xh p c)) := by
    intro c
    by_cases h1 : c = 1
    · subst h1; right
      rw [hw 1 h1off, show restAt [(1, 49904), (17, 17152)] (1 : Fin 2560).val = 49904 by decide]
      refine ⟨Or.inr ?_, Or.inr ?_⟩
      · rw [v49904]; norm_num
      · rw [hx1]; norm_num
    · by_cases h17 : c = 17
      · subst h17; right
        rw [hw 17 h17off, show restAt [(1, 49904), (17, 17152)] (17 : Fin 2560).val = 17152 by decide]
        refine ⟨Or.inr ?_, Or.inr ?_⟩
        · rw [v17152]; norm_num
        · rw [hx17]; norm_num
      · left; simp only [z, if_neg h1, if_neg h17]
  have hs1 : ∑ c, z c = 1 := by
    show ∑ c, (if c = 1 then (-15 : ℤ) else if c = 17 then 16 else 0) = 1
    rw [sum_two hne]; norm_num
  have hs2 : ∑ c, |z c| ≤ 2 ^ 24 := by
    have e : ∀ c, |z c| = (if c = 1 then (15 : ℤ) else if c = 17 then 16 else 0) := by
      intro c; simp only [z]; split_ifs <;> norm_num
    rw [Finset.sum_congr rfl (fun c _ => e c), sum_two hne]; norm_num
  have h := M3.lin_exact_val hK TM.Look.A10.g xh p j hsg (hgf j) hxf 7 (by norm_num) (by norm_num) z hz hnrm hs2
    (by rw [hs1]; norm_num)
  refine ⟨h.1, ?_⟩
  rw [h.2, hs1]; norm_num

/-- **the gate of a record unit** at a MARK row: at most -128 -/
theorem gate_rec (hK : K.Ok3 (1 / 1000000) base m0 Tmax Pmax Ws Ns) (hsg : Sh2 Ws (Fin 9728) (Fin 2560))
    (hgf : ∀ j c, (TM.Look.A10.g j c).fin) (hgb : ∀ j, ∑ c, |(TM.Look.A10.g j c).val| ≤ 2 ^ 83)
    (xh : Fin T → Fin 2560 → B16) (p : Fin T) (hxf : ∀ c, (xh p c).fin) (hxb : ∀ c, |(xh p c).val| ≤ 2 ^ 10)
    (hx10 : (xh p 10).val = 16) (hxv : ∀ c : Fin 2560, fld vq40 c.val % 32768 ≠ 0 → (xh p c).val = 0)
    (hxc : ∀ c : Fin 2560, c.val ∈ Q4.colCopy → |(xh p c).val| ≤ 816 * (2:ℝ) ^ (-47:ℤ))
    (j : Fin 9728) {r : RowSpec} (hg : gRow j.val = some r) (hr : isRecGate r = true) :
    (K.lin TM.Look.A10.g xh p j).fin ∧ (K.lin TM.Look.A10.g xh p j).val ≤ -128 := by
  obtain ⟨es, hrest, htail⟩ : ∃ es, r.rest = (10, 51205) :: es ∧ recTailOK es = true := by
    unfold isRecGate at hr
    rcases hh : r.rest with _ | ⟨e, es⟩
    · rw [hh] at hr; simp at hr
    · rw [hh] at hr
      simp only [Bool.and_eq_true, beq_iff_eq] at hr
      exact ⟨es, by rw [hr.2.1], hr.2.2⟩
  have hcols : ∀ e ∈ es, e.1 ∈ Q4.colCopy := by
    intro e he
    unfold recTailOK at htail; rw [Bool.and_eq_true] at htail
    have := List.all_eq_true.mp htail.1 e he; simpa using this
  have hsum : (restSum es : ℝ) ≤ ((2 ^ 189 + 2 ^ 187 + 2 ^ 186) * 2 ^ 167 : ℕ) := by
    unfold recTailOK at htail; rw [Bool.and_eq_true, decide_eq_true_eq] at htail
    exact_mod_cast htail.2
  have h10off : fld vq40 10 % 32768 = 0 := anc_off' (by simp)
  set P : Fin 2560 → ℝ := fun c => (TM.Look.A10.g j c).val * (xh p c).val with hP
  have hw : ∀ c : Fin 2560, fld vq40 c.val % 32768 = 0 →
      TM.Look.A10.g j c = bv (restAt ((10, 51205) :: es) c.val) := by
    intro c hc; show bentry B.g vq40 j.val c.val = _; rw [bentry_off hg hc, hrest]
  have hP10 : P 10 = -2179072 := by
    simp only [hP]
    rw [hw 10 h10off, show restAt ((10, 51205) :: es) (10 : Fin 2560).val = 51205 by simp [restAt], v51205, hx10]; norm_num
  have hPc : ∀ c : Fin 2560, c ≠ 10 → |P c| ≤ |(bv (restAt es c.val)).val| * (816 * (2:ℝ) ^ (-47:ℤ)) := by
    intro c hc
    have hc' : (10 : ℕ) ≠ c.val := fun h => hc (Fin.ext h.symm)
    simp only [hP]
    by_cases hv : fld vq40 c.val % 32768 = 0
    · rw [hw c hv, show restAt ((10, 51205) :: es) c.val = restAt es c.val by simp [restAt, hc'], abs_mul]
      by_cases h0 : restAt es c.val = 0
      · rw [h0, bv_zero, val_zero16, abs_zero, zero_mul, zero_mul]
      · obtain ⟨e, he, he1, _⟩ := restAt_mem h0
        have hcc : c.val ∈ Q4.colCopy := by rw [← he1]; exact hcols e he
        exact mul_le_mul_of_nonneg_left (hxc c hcc) (abs_nonneg _)
    · rw [hxv c hv, mul_zero, abs_zero]; positivity
  have hsplit : ∑ c, P c = P 10 + ∑ c ∈ Finset.univ.erase 10, P c := (Finset.add_sum_erase _ _ (Finset.mem_univ _)).symm
  have hrestb : ∑ c ∈ Finset.univ.erase (10 : Fin 2560), |P c| ≤ 574464 := by
    calc ∑ c ∈ Finset.univ.erase (10 : Fin 2560), |P c|
        ≤ ∑ c ∈ Finset.univ.erase (10 : Fin 2560), |(bv (restAt es c.val)).val| * (816 * (2:ℝ) ^ (-47:ℤ)) :=
          Finset.sum_le_sum fun c hc => hPc c (Finset.ne_of_mem_erase hc)
      _ = (∑ c ∈ Finset.univ.erase (10 : Fin 2560), |(bv (restAt es c.val)).val|) * (816 * (2:ℝ) ^ (-47:ℤ)) := by
          rw [Finset.sum_mul]
      _ ≤ ((restSum es : ℝ) * (2:ℝ) ^ (-300:ℤ)) * (816 * (2:ℝ) ^ (-47:ℤ)) :=
          mul_le_mul_of_nonneg_right (sum_restAt_le es 2560 _) (by positivity)
      _ ≤ ((((2 ^ 189 + 2 ^ 187 + 2 ^ 186) * 2 ^ 167 : ℕ) : ℝ) * (2:ℝ) ^ (-300:ℤ)) * (816 * (2:ℝ) ^ (-47:ℤ)) := by
          gcongr
      _ = 574464 := by norm_num
  have hS : ∑ c, P c ≤ -1604608 := by
    have h2 : ∑ c ∈ Finset.univ.erase (10 : Fin 2560), P c ≤ ∑ c ∈ Finset.univ.erase (10 : Fin 2560), |P c| :=
      Finset.sum_le_sum fun c _ => le_abs_self _
    rw [hsplit, hP10]; linarith
  have hA : ∑ c, |P c| ≤ 2753536 := by
    have e := Finset.add_sum_erase Finset.univ (fun c => |P c|) (Finset.mem_univ (10 : Fin 2560))
    have h10 : |P 10| = 2179072 := by rw [hP10]; norm_num
    rw [← e, h10]; linarith
  have hsx : ∑ c, |(xh p c).val| ≤ 2560 * 2 ^ 10 := by
    calc ∑ c, |(xh p c).val| ≤ ∑ _c : Fin 2560, (2:ℝ) ^ 10 := Finset.sum_le_sum fun c _ => hxb c
      _ = 2560 * 2 ^ 10 := by simp
  have hbig : ∑ c, |(TM.Look.A10.g j c).val * (xh p c).val| ≤ (2:ℝ) ^ (120:ℤ) := by
    have : ∑ c, |P c| ≤ (2:ℝ) ^ (120:ℤ) := hA.trans (by norm_num)
    exact this
  obtain ⟨t, ht, hrd⟩ := hK.lin_ok TM.Look.A10.g xh p j hsg (hgf j) hxf hbig
  have herr := ht.err
  have hw2 : ∑ c, (|(TM.Look.A10.g j c).val| + |(xh p c).val|) ≤ 2 ^ 83 + 2560 * 2 ^ 10 := by
    rw [Finset.sum_add_distrib]; linarith [hgb j]
  have ht1 : t ≤ -128 := by
    have e1 : ∑ c, (TM.Look.A10.g j c).val * (xh p c).val = ∑ c, P c := rfl
    have e2 : ∑ c, |(TM.Look.A10.g j c).val * (xh p c).val| = ∑ c, |P c| := rfl
    rw [e1, e2] at herr
    have h3 : (2:ℝ) ^ (-8:ℤ) * ∑ c, |P c| ≤ (2:ℝ) ^ (-8:ℤ) * 2753536 :=
      mul_le_mul_of_nonneg_left hA (by positivity)
    have h4 : (2:ℝ) ^ (-126:ℤ) * ∑ c, (|(TM.Look.A10.g j c).val| + |(xh p c).val|) ≤
        (2:ℝ) ^ (-126:ℤ) * (2 ^ 83 + 2560 * 2 ^ 10) := mul_le_mul_of_nonneg_left hw2 (by positivity)
    have h5 : (2:ℝ) ^ (-8:ℤ) * 2753536 + (2:ℝ) ^ (-126:ℤ) * (2 ^ 83 + 2560 * 2 ^ 10) + (2:ℝ) ^ (-126:ℤ) ≤ 20000 := by
      norm_num
    have h6 := (abs_le.mp herr).2
    linarith
  have hle := hrd.le (b := bv 49920) (by decide) (by rw [vm128]; exact ht1)
  rw [vm128] at hle
  exact ⟨hrd.1, hle⟩

/-- **the up value of an erasure unit** reading column c0: 2^-11 times the normalised entry, when that is 16 y_c0 -/
theorem up_er (hK : K.Ok3 (1 / 1000000) base m0 Tmax Pmax Ws Ns) (hsg : Sh2 Ws (Fin 9728) (Fin 2560))
    (xh : Fin T → Fin 2560 → B16) (p : Fin T) (hxf : ∀ c, (xh p c).fin) (y : B16)
    (hy : y.val = 0 ∨ (15 ≤ y.ex ∧ y.ex ≤ 127)) (j : Fin 9728) (c0 : Fin 2560) {r : RowSpec}
    (hu : uRow j.val = some r) (hv : r.vexp = none) (hrest : r.rest = [(c0.val, 14848)])
    (hx : (xh p c0).val = 16 * y.val) :
    (K.lin TM.Look.A10.u xh p j).fin ∧ (K.lin TM.Look.A10.u xh p j).val = (2:ℝ) ^ (-7:ℤ) * y.val := by
  have hw : ∀ c : Fin 2560, TM.Look.A10.u j c = bv (if c0.val = c.val then 14848 else 0) := by
    intro c; show bentry B.u vq40 j.val c.val = _; rw [bentry_nv hu hv, hrest, restAt_single]
  have hwf : ∀ c, (TM.Look.A10.u j c).fin := by intro c; rw [hw c]; split_ifs <;> decide
  have hz0 : ∀ c, c ≠ c0 → (TM.Look.A10.u j c).val * (xh p c).val = 0 := by
    intro c hc
    rw [hw c, if_neg (fun h => hc (Fin.ext h.symm)), bv_zero, val_zero16, zero_mul]
  have hw0 : TM.Look.A10.u j c0 = bv 14848 := by rw [hw c0, if_pos rfl]
  rcases hy with h0 | ⟨h1, h2⟩
  · -- y = 0: every product is 0
    have hall : ∀ c, (TM.Look.A10.u j c).val * (xh p c).val = 0 := by
      intro c
      by_cases hc : c = c0
      · subst hc; rw [hx, h0, mul_zero, mul_zero]
      · exact hz0 c hc
    obtain ⟨t, ht, hr⟩ := hK.lin_ok TM.Look.A10.u xh p j hsg hwf hxf
      (by simp only [hall, abs_zero, Finset.sum_const_zero]; positivity)
    rw [ht.zero hall] at hr
    exact ⟨hr.1, by rw [hr.zero, h0, mul_zero]⟩
  · set m : ℤ := (if y.neg then -((128 + y.fr : ℕ) : ℤ) else ((128 + y.fr : ℕ) : ℤ) : ℤ) with hm
    have hyv : y.val = (m : ℝ) * (2:ℝ) ^ ((y.ex : ℤ) - 134) := val_mf y (by omega)
    have hmb := mf_abs y
    rw [← hm] at hmb
    let z : Fin 2560 → ℤ := fun c => if c = c0 then m else 0
    have hzc : ∀ c, (TM.Look.A10.u j c).val * (xh p c).val = (z c : ℝ) * (2:ℝ) ^ ((y.ex : ℤ) - 141) := by
      intro c
      by_cases hc : c = c0
      · subst hc
        simp only [z, if_pos rfl]
        rw [hw0, v14848, hx, hyv]
        have : (2:ℝ) ^ (-11:ℤ) * (16 * ((m : ℝ) * (2:ℝ) ^ ((y.ex : ℤ) - 134))) =
            (m : ℝ) * ((2:ℝ) ^ (-11:ℤ) * (2:ℝ) ^ (4:ℤ) * (2:ℝ) ^ ((y.ex : ℤ) - 134)) := by norm_num; ring
        rw [this, ← zpow_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero]; congr 2; ring
      · simp only [z, if_neg hc, Int.cast_zero, zero_mul]; exact hz0 c hc
    have hnrm : ∀ c, z c = 0 ∨ (Nrm (TM.Look.A10.u j c) ∧ Nrm (xh p c)) := by
      intro c
      by_cases hc : c = c0
      · subst hc; right
        refine ⟨Or.inr ?_, Or.inr ?_⟩
        · rw [hw0, v14848]; rw [abs_of_pos (by positivity)]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        · rw [hx, hyv, abs_mul, abs_mul, abs_of_pos (by positivity : (0:ℝ) < (2:ℝ) ^ ((y.ex : ℤ) - 134))]
          have hm1 : (128 : ℝ) ≤ |(m : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast hmb.2
          have hp : (2:ℝ) ^ (-119:ℤ) ≤ (2:ℝ) ^ ((y.ex : ℤ) - 134) := zpow_le_zpow_right₀ (by norm_num) (by omega)
          have h3 : (2:ℝ) ^ (-126:ℤ) ≤ 128 * (2:ℝ) ^ (-119:ℤ) := by norm_num
          calc (2:ℝ) ^ (-126:ℤ) ≤ 128 * (2:ℝ) ^ (-119:ℤ) := h3
            _ ≤ |(16:ℝ)| * (|(m : ℝ)| * (2:ℝ) ^ ((y.ex : ℤ) - 134)) := by
              rw [abs_of_pos (by norm_num : (0:ℝ) < 16)]
              have : 128 * (2:ℝ) ^ (-119:ℤ) ≤ |(m : ℝ)| * (2:ℝ) ^ ((y.ex : ℤ) - 134) :=
                mul_le_mul hm1 hp (by positivity) (abs_nonneg _)
              nlinarith [show (0:ℝ) ≤ |(m : ℝ)| * (2:ℝ) ^ ((y.ex : ℤ) - 134) by positivity]
      · left; simp only [z, if_neg hc]
    have hs1 : ∑ c, z c = m := by simp [z]
    have hs2 : ∑ c, |z c| ≤ 2 ^ 24 := by
      have : ∑ c, |z c| = |m| := by simp [z, apply_ite]
      rw [this]; exact hmb.1.trans (by norm_num)
    have h := M3.lin_exact_val hK TM.Look.A10.u xh p j hsg hwf hxf ((y.ex : ℤ) - 141) (by omega) (by omega) z hzc hnrm hs2
      (by rw [hs1]; exact hmb.1.trans (by norm_num))
    refine ⟨h.1, ?_⟩
    rw [h.2, hs1, hyv, ← mul_assoc, mul_comm ((2:ℝ) ^ (-7:ℤ)), mul_assoc, ← zpow_add₀ two_ne_zero]
    congr 2; ring

/-- **the up value of a record unit**: 2^-10 x 16 = 2^-6 -/
theorem up_rec (hK : K.Ok3 (1 / 1000000) base m0 Tmax Pmax Ws Ns) (hsg : Sh2 Ws (Fin 9728) (Fin 2560))
    (xh : Fin T → Fin 2560 → B16) (p : Fin T) (hxf : ∀ c, (xh p c).fin) (hx10 : (xh p 10).val = 16)
    (j : Fin 9728) {r : RowSpec} (hu : uRow j.val = some r) (hv : r.vexp = none) (hrest : r.rest = [(10, 14976)]) :
    (K.lin TM.Look.A10.u xh p j).fin ∧ (K.lin TM.Look.A10.u xh p j).val = (2:ℝ) ^ (-6:ℤ) := by
  have hw : ∀ c : Fin 2560, TM.Look.A10.u j c = bv (if (10 : ℕ) = c.val then 14976 else 0) := by
    intro c; show bentry B.u vq40 j.val c.val = _; rw [bentry_nv hu hv, hrest, restAt_single]
  have hwf : ∀ c, (TM.Look.A10.u j c).fin := by intro c; rw [hw c]; split_ifs <;> decide
  let z : Fin 2560 → ℤ := fun c => if c = 10 then 1 else 0
  have hzc : ∀ c, (TM.Look.A10.u j c).val * (xh p c).val = (z c : ℝ) * (2:ℝ) ^ (-6:ℤ) := by
    intro c
    by_cases hc : c = 10
    · subst hc; simp only [z, if_pos rfl]
      rw [hw 10, if_pos (show (10:ℕ) = ((10 : Fin 2560) : ℕ) from rfl), v14976, hx10]; norm_num
    · simp only [z, if_neg hc, Int.cast_zero, zero_mul]
      rw [hw c, if_neg (fun h => hc (Fin.ext h.symm)), bv_zero, val_zero16, zero_mul]
  have hnrm : ∀ c, z c = 0 ∨ (Nrm (TM.Look.A10.u j c) ∧ Nrm (xh p c)) := by
    intro c
    by_cases hc : c = 10
    · subst hc; right
      refine ⟨Or.inr ?_, Or.inr ?_⟩
      · rw [hw 10, if_pos (show (10:ℕ) = ((10 : Fin 2560) : ℕ) from rfl), v14976, abs_of_pos (by positivity)]
        exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      · rw [hx10]; norm_num
    · left; simp only [z, if_neg hc]
  have hs1 : ∑ c, z c = 1 := by simp [z]
  have hs2 : ∑ c, |z c| ≤ 2 ^ 24 := by
    have : ∑ c, |z c| = 1 := by simp [z, apply_ite]
    rw [this]; norm_num
  have h := M3.lin_exact_val hK TM.Look.A10.u xh p j hsg hwf hxf (-6) (by norm_num) (by norm_num) z hzc hnrm hs2
    (by rw [hs1]; norm_num)
  exact ⟨h.1, by rw [h.2, hs1]; norm_num⟩

/-- the up value of a unit without an up row is 0 -/
theorem up_none (hK : K.Ok3 (1 / 1000000) base m0 Tmax Pmax Ws Ns) (hsg : Sh2 Ws (Fin 9728) (Fin 2560))
    (xh : Fin T → Fin 2560 → B16) (p : Fin T) (hxf : ∀ c, (xh p c).fin) (j : Fin 9728) (hu : uRow j.val = none) :
    IsRound 0 (K.lin TM.Look.A10.u xh p j) := by
  have hent : ∀ c : Fin 2560, TM.Look.A10.u j c = 0#16 := by
    intro c; show bentry B.u vq40 j.val c.val = _; exact bentry_missing hu
  obtain ⟨t, ht, hr⟩ := hK.lin_ok TM.Look.A10.u xh p j hsg (fun c => by rw [hent c]; decide)
    hxf (by simp only [hent, val_zero16, zero_mul, abs_zero, Finset.sum_const_zero]; positivity)
  rwa [ht.zero (fun c => by rw [hent c, val_zero16, zero_mul])] at hr

/-- the gate of a unit without a gate row is 0 -/
theorem gate_none' (hK : K.Ok3 (1 / 1000000) base m0 Tmax Pmax Ws Ns) (hsg : Sh2 Ws (Fin 9728) (Fin 2560))
    (xh : Fin T → Fin 2560 → B16) (p : Fin T) (hxf : ∀ c, (xh p c).fin) (j : Fin 9728) (hg : gRow j.val = none) :
    IsRound 0 (K.lin TM.Look.A10.g xh p j) := by
  have hent : ∀ c : Fin 2560, TM.Look.A10.g j c = 0#16 := by
    intro c; show bentry B.g vq40 j.val c.val = _; exact bentry_missing hg
  obtain ⟨t, ht, hr⟩ := hK.lin_ok TM.Look.A10.g xh p j hsg (fun c => by rw [hent c]; decide)
    hxf (by simp only [hent, val_zero16, zero_mul, abs_zero, Finset.sum_const_zero]; positivity)
  rwa [ht.zero (fun c => by rw [hent c, val_zero16, zero_mul])] at hr

/-! ## 6. Hidden values, outputs and the residual -/

theorem er_not_rec {r : RowSpec} (h1 : isErGate r = true) (h2 : isRecGate r = true) : False := by
  have a1 : r.vexp = some 7 := by
    unfold isErGate at h1; simp only [Bool.and_eq_true, beq_iff_eq] at h1; exact h1.1
  have a2 : r.vexp = some 56 := by
    unfold isRecGate at h2; rw [Bool.and_eq_true, beq_iff_eq] at h2; exact h2.1
  rw [a1] at a2; exact absurd a2 (by decide)

/-- **the hidden value of every unit** at a MARK row: finite; y_c for an erasure unit reading c; 0 for a record unit and for
a unit without rows -/
theorem hid_mark (hK : K.Ok3 (1 / 1000000) base m0 Tmax Pmax Ws Ns) (hd : Sz2 Ns 2560)
    (hsg : Sh2 Ws (Fin 9728) (Fin 2560))
    (hgf : ∀ j c, (TM.Look.A10.g j c).fin) (hgb : ∀ j, ∑ c, |(TM.Look.A10.g j c).val| ≤ 2 ^ 83)
    (h : Fin T → Fin 2560 → B16) (p : Fin T) (hm : MarkIn (h p)) (j : Fin 9728) :
    (K.hidden TM.Look.A10 (K.norm TM.Look.A10.n2 h) p j).fin ∧
    (∀ c0 : Fin 2560, erUnit j.val c0.val = true →
      (K.hidden TM.Look.A10 (K.norm TM.Look.A10.n2 h) p j).val = (h p c0).val) ∧
    (recUnit j.val = true ∨ (gRow j.val = none ∧ uRow j.val = none) →
      (K.hidden TM.Look.A10 (K.norm TM.Look.A10.n2 h) p j).val = 0) := by
  obtain ⟨xf, xb, xa, xv, xe⟩ := xhat_mark hK hd h p hm
  set xh := K.norm TM.Look.A10.n2 h with hxh
  have hx1 : (xh p 1).val = 16 := xa 1 (by decide)
  have hx10 : (xh p 10).val = 16 := xa 10 (by decide)
  have hx17 : (xh p 17).val = 16 := xa 17 (by decide)
  have hxc : ∀ c : Fin 2560, c.val ∈ Q4.colCopy → |(xh p c).val| ≤ 816 * (2:ℝ) ^ (-47:ℤ) := by
    intro c hc
    rw [xe c (copy_erCols hc), abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 16)]
    have := hm.copy c hc
    have e : (816 : ℝ) * (2:ℝ) ^ (-47:ℤ) = 16 * (51 * (2:ℝ) ^ (-47:ℤ)) := by ring
    rw [e]; exact mul_le_mul_of_nonneg_left this (by norm_num)
  set G : Fin T × Fin 9728 → B16 := fun i => K.lin TM.Look.A10.g xh i.1 i.2 with hG
  set U : Fin T × Fin 9728 → B16 := fun i => K.lin TM.Look.A10.u xh i.1 i.2 with hU
  have hhid : K.hidden TM.Look.A10 xh p j = K.mul (K.silu G) U (p, j) := rfl
  rw [hhid]
  -- a hidden value whose silu value and up value are known
  have hmul : ∀ (s u : ℝ), (K.silu G (p, j)).fin → (K.silu G (p, j)).val = s → (U (p, j)).fin → (U (p, j)).val = u →
      |s * u| ≤ (2:ℝ) ^ (120:ℤ) → IsRound (s * u) (K.mul (K.silu G) U (p, j)) := by
    intro s u h1 h2 h3 h4 h5
    have := hK.mul_ok (K.silu G) U (p, j) h1 h3 (by rw [h2, h4]; exact h5)
    rwa [h2, h4] at this
  rcases unit_cases j.val j.isLt with ⟨hg0, hu0⟩ | hrec | ⟨her, hcol⟩
  · -- no rows
    have hgr := gate_none' hK hsg xh p xf j hg0
    have hur := up_none hK hsg xh p xf j hu0
    have hs := hK.silu_zero G (p, j) hgr.1 hgr.zero
    have hr := hmul 0 0 hs.1 hs.2 hur.1 hur.zero (by norm_num)
    rw [mul_zero] at hr
    refine ⟨hr.1, fun c0 hc0 => ?_, fun _ => hr.zero⟩
    obtain ⟨⟨r, hr', _⟩, _⟩ := er_rows hc0
    rw [hg0] at hr'; exact absurd hr' (by simp)
  · -- a record unit
    obtain ⟨⟨rg, hg, hgk⟩, ⟨ru, hu, huv, hur⟩⟩ := rec_rows hrec
    have hgt := gate_rec hK hsg hgf hgb xh p xf xb hx10 xv hxc j hg hgk
    have hup := up_rec hK hsg xh p xf hx10 j hu huv hur
    have hs := hK.silu_neg G (p, j) hgt.1 hgt.2
    have hr := hmul 0 ((2:ℝ) ^ (-6:ℤ)) hs.1 hs.2 hup.1 hup.2 (by norm_num)
    rw [zero_mul] at hr
    refine ⟨hr.1, fun c0 hc0 => ?_, fun _ => hr.zero⟩
    obtain ⟨⟨r, hr', hre⟩, _⟩ := er_rows hc0
    rw [hg] at hr'; cases hr'
    exact (er_not_rec hre hgk).elim
  · -- an erasure unit reading c1
    have hc1 : upColOf j.val < 2560 := erCols_lt' hcol
    set c1 : Fin 2560 := ⟨upColOf j.val, hc1⟩ with hc1d
    obtain ⟨⟨rg, hg, hgk⟩, ⟨ru, hu, huv, hur⟩⟩ := er_rows her
    have hgt := gate_er hK hsg hgf xh p xf hx1 hx17 xv j hg hgk
    have hup := up_er hK hsg xh p xf (h p c1) (hm.er c1 hcol) j c1 hu huv hur (xe c1 hcol)
    have hs := hK.silu_pos G (p, j) hgt.1 (by rw [show (G (p, j)).val = 128 from hgt.2])
    have hsv : (K.silu G (p, j)).val = 128 := hs.2.trans hgt.2
    have hsmall := markIn_small hm c1
    have hr := hmul 128 ((2:ℝ) ^ (-7:ℤ) * (h p c1).val) hs.1 hsv hup.1 hup.2 (by
      rw [show (128:ℝ) * ((2:ℝ) ^ (-7:ℤ) * (h p c1).val) = (h p c1).val by norm_num; ring]
      exact hsmall.trans (by norm_num))
    rw [show (128:ℝ) * ((2:ℝ) ^ (-7:ℤ) * (h p c1).val) = (h p c1).val by norm_num; ring] at hr
    have hval := hr.exact (hm.fin c1) rfl
    refine ⟨hr.1, fun c0 hc0 => ?_, fun hh => ?_⟩
    · have : c0 = c1 := Fin.ext (by rw [hc1d]; exact (upColOf_of_er hc0).symm)
      rw [hval, this]
    · rcases hh with hh | ⟨hh, _⟩
      · obtain ⟨⟨r, hr', hre⟩, _⟩ := rec_rows hh
        rw [hg] at hr'; cases hr'
        exact (er_not_rec hgk hre).elim
      · rw [hg] at hh; exact absurd hh (by simp)

/-- **the output of the MLP** at a MARK row: -y_c in the copy and payload columns, 0 elsewhere -/
theorem out_mark (hK : K.Ok3 (1 / 1000000) base m0 Tmax Pmax Ws Ns) (hd : Sz2 Ns 2560)
    (hsg : Sh2 Ws (Fin 9728) (Fin 2560)) (hsd : Sh2 Ws (Fin 2560) (Fin 9728))
    (hgf : ∀ j c, (TM.Look.A10.g j c).fin) (hgb : ∀ j, ∑ c, |(TM.Look.A10.g j c).val| ≤ 2 ^ 83)
    (hdf : ∀ c j, (TM.Look.A10.dn c j).fin)
    (h : Fin T → Fin 2560 → B16) (p : Fin T) (hm : MarkIn (h p)) (c : Fin 2560) :
    (K.mlpPart TM.Look.A10 h p c).fin ∧
      (K.mlpPart TM.Look.A10 h p c).val = if c.val ∈ erCols then -(h p c).val else 0 := by
  set hid := K.hidden TM.Look.A10 (K.norm TM.Look.A10.n2 h) with hhid
  have hH := fun j => hid_mark hK hd hsg hgf hgb h p hm j
  have hidf : ∀ j, (hid p j).fin := fun j => (hH j).1
  show (K.lin TM.Look.A10.dn hid p c).fin ∧ (K.lin TM.Look.A10.dn hid p c).val = _
  by_cases hce : c.val ∈ erCols
  · rw [if_pos hce]
    -- the down row of c
    obtain ⟨r, hr⟩ : ∃ r, dRow c.val = some r := by
      have := List.all_eq_true.mp dn_all c.val hce
      exact Option.isSome_iff_exists.mp this
    obtain ⟨hri, hrm⟩ := find_some hr
    have hok := List.all_eq_true.mp dn_ok r hrm
    unfold dnRowOK at hok
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨hv, _⟩, hnd⟩, hfil⟩, hall⟩ := hok
    -- the erasure entry e0
    obtain ⟨e0, hfe, her0⟩ : ∃ e0, r.rest.filter (fun e => e.2 == 49024) = [e0] ∧ erUnit e0.1 r.i = true := by
      revert hfil
      cases hf : r.rest.filter (fun e => e.2 == 49024) with
      | nil => simp
      | cons e es =>
        cases es with
        | nil => intro h1; exact ⟨e, rfl, h1⟩
        | cons _ _ => simp
    rw [hri] at her0
    have he0m : e0 ∈ r.rest ∧ e0.2 = 49024 := by
      have : e0 ∈ r.rest.filter (fun e => e.2 == 49024) := by rw [hfe]; simp
      rw [List.mem_filter, beq_iff_eq] at this; exact this
    have hj0 : e0.1 < 9728 := by
      obtain ⟨⟨rg, hg, _⟩, _⟩ := er_rows her0
      have := g_lt hg; omega
    set J0 : Fin 9728 := ⟨e0.1, hj0⟩ with hJ0
    have hw : ∀ j : Fin 9728, TM.Look.A10.dn c j = bv (restAt r.rest j.val) := by
      intro j; show bentry B.dn vq40 c.val j.val = _; exact bentry_nv hr hv
    have hwJ0 : TM.Look.A10.dn c J0 = bv 49024 := by
      rw [hw J0, show J0.val = e0.1 from rfl, restAt_of_mem hnd he0m.1, he0m.2]
    have hidJ0 : (hid p J0).val = (h p c).val := (hH J0).2.1 c her0
    have hzero : ∀ j : Fin 9728, j ≠ J0 → (TM.Look.A10.dn c j).val * (hid p j).val = 0 := by
      intro j hj
      rw [hw j]
      by_cases h0 : restAt r.rest j.val = 0
      · rw [h0, bv_zero, val_zero16, zero_mul]
      · obtain ⟨e, he, he1, _⟩ := restAt_mem h0
        have hne : e.2 ≠ 49024 := by
          intro h2
          have hin : e ∈ r.rest.filter (fun e => e.2 == 49024) := by
            rw [List.mem_filter, beq_iff_eq]; exact ⟨he, h2⟩
          rw [hfe, List.mem_singleton] at hin
          apply hj; apply Fin.ext; rw [← he1, hin]
        have hrec : recUnit e.1 = true := by
          have := List.all_eq_true.mp hall e he
          simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at this
          rcases this with h1 | ⟨_, h2⟩
          · exact absurd h1 hne
          · exact h2
        rw [he1] at hrec
        rw [(hH j).2.2 (Or.inl hrec), mul_zero]
    rcases hm.er c hce with h0 | ⟨h1, h2⟩
    · -- y_c = 0: every product is 0
      have hall0 : ∀ j, (TM.Look.A10.dn c j).val * (hid p j).val = 0 := by
        intro j
        by_cases hj : j = J0
        · rw [hj, hidJ0, h0, mul_zero]
        · exact hzero j hj
      obtain ⟨t, ht, hrd⟩ := hK.lin_ok TM.Look.A10.dn hid p c hsd (hdf c) hidf
        (by simp only [hall0, abs_zero, Finset.sum_const_zero]; positivity)
      rw [ht.zero hall0] at hrd
      exact ⟨hrd.1, by rw [hrd.zero, h0, neg_zero]⟩
    · set y := h p c
      set m : ℤ := (if y.neg then -((128 + y.fr : ℕ) : ℤ) else ((128 + y.fr : ℕ) : ℤ) : ℤ) with hm'
      have hyv : y.val = (m : ℝ) * (2:ℝ) ^ ((y.ex : ℤ) - 134) := val_mf y (by omega)
      have hmb := mf_abs y
      rw [← hm'] at hmb
      let z : Fin 9728 → ℤ := fun j => if j = J0 then -m else 0
      have hzc : ∀ j, (TM.Look.A10.dn c j).val * (hid p j).val = (z j : ℝ) * (2:ℝ) ^ ((y.ex : ℤ) - 134) := by
        intro j
        by_cases hj : j = J0
        · subst hj; simp only [z, if_pos rfl]
          rw [hwJ0, v49024, hidJ0, hyv]; push_cast; ring
        · simp only [z, if_neg hj, Int.cast_zero, zero_mul]; exact hzero j hj
      have hnrm : ∀ j, z j = 0 ∨ (Nrm (TM.Look.A10.dn c j) ∧ Nrm (hid p j)) := by
        intro j
        by_cases hj : j = J0
        · subst hj; right
          refine ⟨Or.inr ?_, Or.inr ?_⟩
          · rw [hwJ0, v49024]; norm_num
          · rw [hidJ0, hyv, abs_mul, abs_of_pos (by positivity : (0:ℝ) < (2:ℝ) ^ ((y.ex : ℤ) - 134))]
            have hm1 : (128 : ℝ) ≤ |(m : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast hmb.2
            have hp : (2:ℝ) ^ (-119:ℤ) ≤ (2:ℝ) ^ ((y.ex : ℤ) - 134) := zpow_le_zpow_right₀ (by norm_num) (by omega)
            have h3 : (2:ℝ) ^ (-126:ℤ) ≤ 128 * (2:ℝ) ^ (-119:ℤ) := by norm_num
            calc (2:ℝ) ^ (-126:ℤ) ≤ 128 * (2:ℝ) ^ (-119:ℤ) := h3
              _ ≤ |(m : ℝ)| * (2:ℝ) ^ ((y.ex : ℤ) - 134) := mul_le_mul hm1 hp (by positivity) (abs_nonneg _)
        · left; simp only [z, if_neg hj]
      have hs1 : ∑ j, z j = -m := by simp [z]
      have hs2 : ∑ j, |z j| ≤ 2 ^ 24 := by
        have : ∑ j, |z j| = |m| := by simp [z, apply_ite]
        rw [this]; exact hmb.1.trans (by norm_num)
      have hlin := M3.lin_exact_val hK TM.Look.A10.dn hid p c hsd (hdf c) hidf ((y.ex : ℤ) - 134) (by omega) (by omega)
        z hzc hnrm hs2 (by rw [hs1, abs_neg]; exact hmb.1.trans (by norm_num))
      refine ⟨hlin.1, ?_⟩
      rw [hlin.2, hs1, hyv]; push_cast; ring
  · rw [if_neg hce]
    have hnone : dRow c.val = none := by
      cases hdr : dRow c.val with
      | none => rfl
      | some r =>
        exfalso
        obtain ⟨hri, hrm⟩ := find_some hdr
        have hok := List.all_eq_true.mp dn_ok r hrm
        unfold dnRowOK at hok
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
        exact hce (hri ▸ hok.1.1.1.2)
    have hent : ∀ j : Fin 9728, TM.Look.A10.dn c j = 0#16 := by
      intro j; show bentry B.dn vq40 c.val j.val = _; exact bentry_missing hnone
    obtain ⟨t, ht, hrd⟩ := hK.lin_ok TM.Look.A10.dn hid p c hsd (fun j => by rw [hent j]; decide) hidf
      (by simp only [hent, val_zero16, zero_mul, abs_zero, Finset.sum_const_zero]; positivity)
    rw [ht.zero (fun j => by rw [hent j, val_zero16, zero_mul])] at hrd
    exact ⟨hrd.1, hrd.zero⟩

/-- **layer 10's MLP at a MARK row** after its attention: the residual holds 0 in the copy and payload columns and the row's
own value everywhere else -/
theorem mark_mlp {β : ℝ} {v : Fin 2560 → ℝ} {Kv : ℝ} {thr : Fin 2560 → B16}
    (hK : K.Ok3 (1 / 1000000) base m0 Tmax Pmax Ws Ns) (hB : BlockOK Ws Ns TM.Look.A10 β v Kv thr)
    (h : Fin T → Fin 2560 → B16) (p : Fin T) (hm : MarkIn (h p)) (c : Fin 2560) :
    (K.res h (K.mlpPart TM.Look.A10 h) p c).fin ∧
      (K.res h (K.mlpPart TM.Look.A10 h) p c).val = if c.val ∈ erCols then 0 else (h p c).val := by
  have ho := out_mark hK hB.dsz hB.sg hB.sd hB.g hB.gb hB.dn h p hm c
  have hsm := markIn_small hm c
  have hadd := hK.add_ok (fun i : Fin T × Fin 2560 => h i.1 i.2) (fun i => K.mlpPart TM.Look.A10 h i.1 i.2) (p, c)
    (hm.fin c) ho.1 (by
      show |(h p c).val + (K.mlpPart TM.Look.A10 h p c).val| ≤ _
      rw [ho.2]; split_ifs
      · rw [add_neg_cancel, abs_zero]; positivity
      · rw [add_zero]; exact hsm.trans (by norm_num))
  show (K.add (fun i : Fin T × Fin 2560 => h i.1 i.2) (fun i => K.mlpPart TM.Look.A10 h i.1 i.2) (p, c)).fin ∧ _
  refine ⟨hadd.1, ?_⟩
  have e : (h p c).val + (K.mlpPart TM.Look.A10 h p c).val = if c.val ∈ erCols then 0 else (h p c).val := by
    rw [ho.2]; split_ifs
    · exact add_neg_cancel _
    · exact add_zero _
  change IsRound ((h p c).val + (K.mlpPart TM.Look.A10 h p c).val) _ at hadd
  rw [e] at hadd
  split_ifs at hadd ⊢
  · exact hadd.zero
  · exact hadd.exact (hm.fin c) rfl

end TM.Look.P10M
