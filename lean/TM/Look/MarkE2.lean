/-
TM.Look.MarkE2: the integer model of one layer without heads at a MARK row in integer form with the shifts s, and its hidden
values.

Adapted from the parse framework's TM.Parse.IntModel (`xhatQ`, `gateI`, `hidI`, `outI`, `stepI`, `Regime`), TM.Parse.MarkStep
(`up_single`) and TM.Parse.MarkHid (`gate_model`, `hid_model`), for layers without heads (no unit reads a head output column)
and with the shifts s of TM.Look.MarkE1.  The units are read off the data by their up row, the single entry 2^-11 at one column
c0: at anchor 1 (an AND unit) the up value is 2^-7 and the hidden value is G / 128 times 2^-7 times 128 = G / 128 when the gate's
whole number G is 128 n; at another column (an erasure or a copy, gate 128) the up value is z_c0 2^(-21 - s c0) and the hidden
value z_c0 2^(-14 - s c0).  The new integer row is z_c + 2^(14 + s c) times the output at c (`stepIE`).
-/
import TM.Look.MarkE1
import TM.Parse.MarkHid

set_option maxRecDepth 100000

open scoped BigOperators
open B16 NetSem NetSem2

namespace TM.Look

open Cert TM.Parse

variable {K : Kernel} {eps base : ℝ} {m0 Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}

/-- the normalised entry of column c at a MARK row in integer form z with the shifts s: 16 at an anchor, z_c 2^(-10 - s c)
elsewhere -/
def xhatQE (s : ℕ → ℕ) (z : ℕ → ℤ) (c : Nat) : ℚ := if c ∈ anc then 16 else (z c : ℚ) / (1024 * 2 ^ s c)

/-- the whole number the gate of unit j computes at the integer row z -/
def gateIE (s : ℕ → ℕ) (B : BlockData) (z : ℕ → ℤ) (j : Nat) : ℤ :=
  match restOf B.g j with
  | some rest => gateZE s rest z
  | none => 0

/-- **the hidden value of unit j** in the integer model -/
def hidIE (s : ℕ → ℕ) (B : BlockData) (z : ℕ → ℤ) (j : Nat) : ℚ :=
  match restOf B.u j with
  | some [(c0, bu)] => if 128 ≤ gateIE s B z j then (gateIE s B z j : ℚ) * (valQ bu * xhatQE s z c0) else 0
  | _ => 0

/-- **the output of the layer's MLP at column c** in the integer model -/
def outIE (s : ℕ → ℕ) (B : BlockData) (z : ℕ → ℤ) (c : Nat) : ℚ :=
  match restOf B.dn c with
  | some rest => (rest.map fun e => valQ e.2 * hidIE s B z e.1).sum
  | none => 0

/-- **the new integer row** after the layer (a rational number; the regime asks for a whole number) -/
def stepIE (s : ℕ → ℕ) (B : BlockData) (z : ℕ → ℤ) (c : Nat) : ℚ := (z c : ℚ) + 2 ^ (14 + s c) * outIE s B z c

/-- the squares of the non-anchor entries of an integer row with the shifts s, in units of 2^-28 -/
def sqIE (s : ℕ → ℕ) (z : ℕ → ℤ) : ℚ :=
  ((List.range 2560).map fun c => if c ∈ anc then 0 else (z c : ℚ) ^ 2 / 4 ^ s c).sum

/-- **the regime** in which the real layer computes the integer model, for the integer row z before the layer and the new row
z' (z' c = stepIE s B z c as a whole number) -/
structure RegimeE (s : ℕ → ℕ) (B : BlockData) (vq : Nat) (z : ℕ → ℤ) (z' : ℕ → ℤ) : Prop where
  /-- every gate is 0, at most -128, or 128 n with 1 <= n <= 256 -/
  gate : ∀ j < 9728, gateIE s B z j = 0 ∨ gateIE s B z j ≤ -128 ∨ ∃ n : ℤ, 1 ≤ n ∧ n ≤ 256 ∧ gateIE s B z j = 128 * n
  /-- a unit whose up row reads a column other than an anchor (an erasure or a copy) has the gate 0, at most -128, or 128 -/
  copy : ∀ j < 9728, (∀ c0, upCol B j = some c0 → c0 ∉ anc) →
    gateIE s B z j = 0 ∨ gateIE s B z j ≤ -128 ∨ gateIE s B z j = 128
  /-- the new row is the model's, a whole number at every column -/
  step : ∀ c < 2560, (z' c : ℚ) = stepIE s B z c
  /-- every entry of the new row is at most 256 in size, and every change too -/
  small : ∀ c < 2560, |z' c| ≤ 256 ∧ |z' c - z c| ≤ 256
  /-- the new row is 0 on the veto's support -/
  veto : ∀ c < 2560, fld vq c % 32768 ≠ 0 → z' c = 0
  /-- the norm budget of the new row: squares at most 0.0356 (in units of 2^-28: 0.0356 2^28 = 9556302.2) -/
  budget : sqIE s z' ≤ 9556302

theorem zpow_m (k n : ℕ) : (2:ℝ) ^ (-(k:ℤ) - (n : ℤ)) = 1 / (2 ^ k * 2 ^ n) := by
  rw [show (-(k:ℤ) - (n:ℤ)) = -((k + n : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast, pow_add, one_div]

theorem zpow_m10 (n : ℕ) : (2:ℝ) ^ (-10 - (n : ℤ)) = 1 / (1024 * 2 ^ n) := by
  have := zpow_m 10 n; norm_num at this ⊢; exact this

theorem zpow_m14 (n : ℕ) : (2:ℝ) ^ (-14 - (n : ℤ)) = 1 / (16384 * 2 ^ n) := by
  have := zpow_m 14 n; norm_num at this ⊢; exact this

theorem zpow_m15 (n : ℕ) : (2:ℝ) ^ (-15 - (n : ℤ)) = 1 / (32768 * 2 ^ n) := by
  have := zpow_m 15 n; norm_num at this ⊢; exact this

/-- the normalised entry as a real number agrees with the model's xhatQE -/
theorem xhatE_cast (s : ℕ → ℕ) (z : Fin 2560 → ℤ) (c : Fin 2560) :
    (if c.val ∈ anc then (16:ℝ) else (z c : ℝ) * (2:ℝ) ^ (-10 - (s c.val : ℤ))) = ((xhatQE s (zN z) c.val : ℚ) : ℝ) := by
  unfold xhatQE
  rw [zN_fin]
  split_ifs
  · norm_num
  · push_cast; rw [zpow_m10]; ring

/-- **the up value of a unit** whose up row is the single entry 2^-11 at the column c0: 2^-11 times the normalised entry -/
theorem up_singleE (hK : K.Ok3 eps base m0 Tmax Pmax Ws Ns) (hsg : Sh2 Ws (Fin 9728) (Fin 2560)) {B : BlockData} {vq : Nat}
    (hun : B.u.all noVeto = true) {T : ℕ} (b : Fin T → Fin 2560 → B16) (p : Fin T) (z : Fin 2560 → ℤ) {s : ℕ → ℕ}
    (hs : ShiftOK s)
    (hb : ∀ c : Fin 2560, (b p c).fin ∧
      (b p c).val = if c.val ∈ anc then 16 else (z c : ℝ) * (2:ℝ) ^ (-10 - (s c.val : ℤ)))
    (hsmall : ∀ c, |z c| ≤ 256) (j : Fin 9728) {r : RowSpec} (hfind : B.u.find? (fun r => r.i == j.val) = some r)
    (c0 : Fin 2560) (hrest : r.rest = [(c0.val, 14848)]) :
    (K.lin (layerOf B vq 2560 32 8 64 9728).u b p j).fin ∧
      (K.lin (layerOf B vq 2560 32 8 64 9728).u b p j).val = (2:ℝ) ^ (-11:ℤ) * (b p c0).val := by
  set A := layerOf B vq 2560 32 8 64 9728 with hA
  have hent : ∀ c : Fin 2560, A.u j c = bv (if c.val = c0.val then 14848 else 0) := by
    intro c
    show bentry B.u vq j.val c.val = _
    rw [bentry_found hun hfind, hrest]
    by_cases hc : c.val = c0.val
    · rw [if_pos hc]; simp [restAt, hc]
    · rw [if_neg hc]; simp [restAt, Ne.symm hc]
  have hfin : ∀ c, (A.u j c).fin := by
    intro c; rw [hent c]; split_ifs
    · decide
    · decide
  have hz : ∀ c, c ≠ c0 → (A.u j c).val * (b p c).val = 0 := by
    intro c hc
    rw [hent c, if_neg (fun h => hc (Fin.ext h)), bv_zero, val_zero16, zero_mul]
  have hprod : (A.u j c0).val * (b p c0).val = (2:ℝ) ^ (-11:ℤ) * (b p c0).val := by
    rw [hent c0, if_pos rfl, val_14848]
  have hnu : Nrm (A.u j c0) := by
    right; rw [hent c0, if_pos rfl, val_14848, abs_of_pos (by positivity)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hsc := hs c0.val
  by_cases hca : c0.val ∈ anc
  · -- at an anchor: the product is 2^-7
    have hbc : (b p c0).val = 16 := by rw [(hb c0).2, if_pos hca]
    let zu : Fin 2560 → ℤ := fun c => if c = c0 then 1 else 0
    have hzu : ∀ c, (A.u j c).val * (b p c).val = (zu c : ℝ) * (2:ℝ) ^ (-7:ℤ) := by
      intro c
      by_cases hc : c = c0
      · simp only [zu, hc, ite_true, Int.cast_one, one_mul]
        rw [hprod, hbc, show (16:ℝ) = (2:ℝ) ^ (4:ℤ) by norm_num, ← zpow_add₀ two_ne_zero]; norm_num
      · simp only [zu, hc, ite_false, Int.cast_zero, zero_mul]; exact hz c hc
    have hnrm : ∀ c, zu c = 0 ∨ (Nrm (A.u j c) ∧ Nrm (b p c)) := by
      intro c
      by_cases hc : c = c0
      · right; rw [hc]; refine ⟨hnu, ?_⟩
        right; rw [hbc]; norm_num
      · left; simp only [zu, hc, ite_false]
    have hs1 : ∑ c, zu c = 1 := by simp [zu]
    have hs2 : ∑ c, |zu c| ≤ 2 ^ 24 := by
      have : ∑ c, |zu c| = 1 := by simp [zu, apply_ite]
      rw [this]; norm_num
    have h := M3.lin_exact_val hK A.u b p j hsg hfin (fun c => (hb c).1) (-7) (by norm_num) (by norm_num) zu hzu hnrm hs2
      (by rw [hs1]; norm_num)
    refine ⟨h.1, ?_⟩
    rw [h.2, hs1, hbc, show (16:ℝ) = (2:ℝ) ^ (4:ℤ) by norm_num, ← zpow_add₀ two_ne_zero]
    norm_num
  · -- elsewhere: the product is z_c0 2^(-21 - s c0)
    have hbc : (b p c0).val = (z c0 : ℝ) * (2:ℝ) ^ (-10 - (s c0.val : ℤ)) := by rw [(hb c0).2, if_neg hca]
    have e21 : (2:ℝ) ^ (-10 - (s c0.val : ℤ)) * (2:ℝ) ^ (-11:ℤ) = (2:ℝ) ^ (-21 - (s c0.val : ℤ)) := by
      rw [← zpow_add₀ two_ne_zero]; congr 1; ring
    let zu : Fin 2560 → ℤ := fun c => if c = c0 then z c0 else 0
    have hzu : ∀ c, (A.u j c).val * (b p c).val = (zu c : ℝ) * (2:ℝ) ^ (-21 - (s c0.val : ℤ)) := by
      intro c
      by_cases hc : c = c0
      · simp only [zu, hc, ite_true]
        rw [hprod, hbc, mul_comm ((2:ℝ) ^ (-11:ℤ)), mul_assoc, e21]
      · simp only [zu, hc, ite_false, Int.cast_zero, zero_mul]; exact hz c hc
    have hnrm : ∀ c, zu c = 0 ∨ (Nrm (A.u j c) ∧ Nrm (b p c)) := by
      intro c
      by_cases hc : c = c0
      · by_cases hz0 : z c0 = 0
        · left; simp only [zu, hc, ite_true, hz0]
        · right; rw [hc]; refine ⟨hnu, ?_⟩
          right; rw [hbc, abs_mul, abs_of_pos (by positivity : (0:ℝ) < (2:ℝ) ^ (-10 - (s c0.val : ℤ)))]
          have hz1 : (1:ℝ) ≤ |(z c0 : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hz0
          calc (2:ℝ) ^ (-126:ℤ) ≤ (2:ℝ) ^ (-10 - (s c0.val : ℤ)) := zpow_le_zpow_right₀ (by norm_num) (by omega)
            _ = 1 * (2:ℝ) ^ (-10 - (s c0.val : ℤ)) := (one_mul _).symm
            _ ≤ |(z c0 : ℝ)| * (2:ℝ) ^ (-10 - (s c0.val : ℤ)) := mul_le_mul_of_nonneg_right hz1 (by positivity)
      · left; simp only [zu, hc, ite_false]
    have hs1 : ∑ c, zu c = z c0 := by simp [zu]
    have hs2 : ∑ c, |zu c| ≤ 2 ^ 24 := by
      have : ∑ c, |zu c| = |z c0| := by simp [zu, apply_ite]
      rw [this]; exact (hsmall c0).trans (by norm_num)
    have h := M3.lin_exact_val hK A.u b p j hsg hfin (fun c => (hb c).1) (-21 - (s c0.val : ℤ)) (by omega) (by omega) zu hzu
      hnrm hs2 (by rw [hs1]; exact hsmall c0)
    refine ⟨h.1, ?_⟩
    rw [h.2, hs1, hbc, mul_comm ((2:ℝ) ^ (-11:ℤ)), mul_assoc, e21]

/-- the gate of unit j: the rounding of the whole number gateIE -/
theorem gate_modelE (hK : K.Ok3 eps base m0 Tmax Pmax Ws Ns) (heps : eps = 1 / 1000000) (hd : Sz2 Ns 2560)
    (hsg : Sh2 Ws (Fin 9728) (Fin 2560)) {B : BlockData} {vq : Nat}
    (hgf : ∀ (j : Fin 9728) (c : Fin 2560), ((layerOf B vq 2560 32 8 64 9728).g j c).fin)
    (hvanc : ∀ a ∈ anc, fld vq a % 32768 = 0) {s : ℕ → ℕ} (hs : ShiftOK s)
    (hgok : B.g.all (fun r => gateRowOKE s vq r.rest) = true)
    {T : ℕ} (y : Fin T → Fin 2560 → B16) (p : Fin T) {z : Fin 2560 → ℤ} (hy : IntRowE (y p) z s)
    (hzv : ∀ c : Fin 2560, fld vq c.val % 32768 ≠ 0 → z c = 0) (j : Fin 9728) :
    IsRound ((gateIE s B (zN z) j.val : ℤ) : ℝ)
      (K.lin (layerOf B vq 2560 32 8 64 9728).g (K.norm (layerOf B vq 2560 32 8 64 9728).n2 y) p j) := by
  cases hf : B.g.find? (fun r => r.i == j.val) with
  | some rg =>
    have hok : gateRowOKE s vq rg.rest = true := List.all_eq_true.mp hgok rg (find_mem hf)
    have h := gate_intE hK heps hd hsg hgf hvanc hs y p hy hzv j hf hok
    unfold gateIE
    rw [restOf_found hf]
    exact h
  | none =>
    have hw : ∀ c, ((layerOf B vq 2560 32 8 64 9728).n2 c).fin ∧ ((layerOf B vq 2560 32 8 64 9728).n2 c).val = 1 :=
      fun _ => bv_one
    have h := gate_none (vq := vq) hK hsg (K.norm (layerOf B vq 2560 32 8 64 9728).n2 y) p
      (fun c => (norm_intE hK heps hd hw y p hs hy c).1) j hf
    unfold gateIE
    rw [restOf_none hf]
    exact h

/-- **every hidden value of a layer without heads is the integer model's**, in the regime -/
theorem hid_modelE (hK : K.Ok3 eps base m0 Tmax Pmax Ws Ns) (heps : eps = 1 / 1000000) (hd : Sz2 Ns 2560)
    (hsg : Sh2 Ws (Fin 9728) (Fin 2560)) {B : BlockData} {vq : Nat}
    (hgf : ∀ (j : Fin 9728) (c : Fin 2560), ((layerOf B vq 2560 32 8 64 9728).g j c).fin)
    (hvanc : ∀ a ∈ anc, fld vq a % 32768 = 0) {s : ℕ → ℕ} (hs : ShiftOK s)
    (hgok : B.g.all (fun r => gateRowOKE s vq r.rest) = true)
    (hun : B.u.all noVeto = true) (hup : B.u.all upOK = true)
    {T : ℕ} (y : Fin T → Fin 2560 → B16) (p : Fin T) {z : Fin 2560 → ℤ} (hy : IntRowE (y p) z s)
    (hzv : ∀ c : Fin 2560, fld vq c.val % 32768 ≠ 0 → z c = 0)
    {z' : ℕ → ℤ} (hreg : RegimeE s B vq (zN z) z') (j : Fin 9728) :
    (K.hidden (layerOf B vq 2560 32 8 64 9728) (K.norm (layerOf B vq 2560 32 8 64 9728).n2 y) p j).fin ∧
      (K.hidden (layerOf B vq 2560 32 8 64 9728) (K.norm (layerOf B vq 2560 32 8 64 9728).n2 y) p j).val =
        ((hidIE s B (zN z) j.val : ℚ) : ℝ) := by
  set A := layerOf B vq 2560 32 8 64 9728 with hA
  have hw : ∀ c, (A.n2 c).fin ∧ (A.n2 c).val = 1 := fun _ => bv_one
  set b := K.norm A.n2 y with hbdef
  have hb := fun c => norm_intE hK heps hd hw y p hs hy c
  have hG := gate_modelE hK heps hd hsg hgf hvanc hs hgok y p hy hzv j
  set G := gateIE s B (zN z) j.val with hGdef
  cases hfu : B.u.find? (fun r => r.i == j.val) with
  | none =>
    -- no up row: the up value is 0, so the hidden value is 0
    have hent : ∀ c : Fin 2560, A.u j c = 0#16 := by
      intro c; show bentry B.u vq j.val c.val = _; exact bentry_none hun hfu c.val
    have hu := lin_zero2 hK.toOk2 A.u b p j hsg (fun c => by rw [hent c]; decide) (fun c => (hb c).1)
      (fun c => by rw [hent c, val_zero16, zero_mul])
    have hs' := hK.silu_bd (fun i : Fin T × Fin 9728 => K.lin A.g b i.1 i.2) (p, j) hG.fin
    have hm := hK.mul_ok (K.silu (fun i : Fin T × Fin 9728 => K.lin A.g b i.1 i.2))
      (fun i : Fin T × Fin 9728 => K.lin A.u b i.1 i.2) (p, j) hs'.1 hu.1 (by
        show |(K.silu (fun i : Fin T × Fin 9728 => K.lin A.g b i.1 i.2) (p, j)).val * (K.lin A.u b p j).val| ≤ _
        rw [hu.2, mul_zero, abs_zero]; positivity)
    have hm' : IsRound ((K.silu (fun i : Fin T × Fin 9728 => K.lin A.g b i.1 i.2) (p, j)).val * (K.lin A.u b p j).val)
        (K.hidden A b p j) := hm
    rw [hu.2, mul_zero] at hm'
    refine ⟨hm'.fin, ?_⟩
    rw [hm'.zero]
    have : hidIE s B (zN z) j.val = 0 := by
      unfold hidIE; rw [restOf_none hfu]
    rw [this]; simp
  | some ru =>
    have hok := List.all_eq_true.mp hup ru (find_mem hfu)
    unfold upOK at hok
    simp only [Bool.and_eq_true] at hok
    obtain ⟨_, hok2⟩ := hok
    match hr : ru.rest, hok2 with
    | [(c0, bu)], hok2 =>
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true',
        List.contains_iff_mem] at hok2
      obtain ⟨⟨hbu, hc0⟩, hc01⟩ := hok2
      subst hbu
      have hru : restOf B.u j.val = some [(c0, 14848)] := by rw [restOf_found hfu, hr]
      have hhid : hidIE s B (zN z) j.val = if 128 ≤ G then (G : ℚ) * (valQ 14848 * xhatQE s (zN z) c0) else 0 := by
        unfold hidIE
        rw [hru]
      have hup := up_singleE (vq := vq) hK hsg hun b p z hs hb (fun c => hy.small c) j hfu ⟨c0, hc0⟩ hr
      have hgr := hreg.gate j.val j.isLt
      rw [← hGdef] at hgr
      rw [hhid]
      rcases hgr with h0 | hneg | ⟨n, hn1, hn2, hGn⟩
      · have h := hidden_zero_of hK b p j hG (Or.inl h0) hup.1
        refine ⟨h.1, ?_⟩
        rw [h.2, if_neg (by omega)]; simp
      · have h := hidden_zero_of hK b p j hG (Or.inr hneg) hup.1
        refine ⟨h.1, ?_⟩
        rw [h.2, if_neg (by omega)]; simp
      · rw [if_pos (by omega), valQ_14848, hGn]
        rw [hGn] at hG
        by_cases hca : c0 ∈ anc
        · -- an AND unit: the up value is 2^-7, the hidden value n
          have hbc : (b p ⟨c0, hc0⟩).val = 16 := by rw [(hb _).2, if_pos hca]
          have huv : (K.lin A.u b p j).val = (2:ℝ) ^ (-7:ℤ) := by
            rw [hup.2, hbc, show (16:ℝ) = (2:ℝ) ^ (4:ℤ) by norm_num, ← zpow_add₀ two_ne_zero]; norm_num
          obtain ⟨hbn, hbn1, hbn2⟩ := B16.exists_val n 0 (by rw [abs_le]; constructor <;> omega) (by norm_num) (by norm_num)
          have h := hidden_of hK b p j hn1 hn2 hG hup.1 huv hbn1 (by
            rw [hbn2, show (2:ℝ) ^ (-7:ℤ) = 1 / 128 by norm_num]; push_cast; ring) (by
            rw [show (2:ℝ) ^ (-7:ℤ) = 1 / 128 by norm_num]
            have : |(n:ℝ)| ≤ 256 := by exact_mod_cast (show |n| ≤ 256 by rw [abs_le]; constructor <;> omega)
            have e : (128:ℝ) * n * (1 / 128) = n := by ring
            rw [e]; linarith [show (256:ℝ) ≤ 2 ^ 100 by norm_num])
          refine ⟨h.1, ?_⟩
          rw [h.2, hbn2]
          unfold xhatQE
          rw [if_pos hca]
          push_cast; ring
        · -- an erasure or a copy: the gate is 128, the hidden value z_c0 2^(-14 - s c0)
          have hcopy := hreg.copy j.val j.isLt (by
            intro c0' hc0'
            have : upCol B j.val = some c0 := by
              unfold upCol
              rw [hru]
              rfl
            rw [this] at hc0'
            cases hc0'
            exact hca)
          have hn : n = 1 := by
            rw [← hGdef, hGn] at hcopy
            rcases hcopy with h | h | h <;> omega
          subst hn
          have hsc := hs c0
          have hbc : (b p ⟨c0, hc0⟩).val = (z ⟨c0, hc0⟩ : ℝ) * (2:ℝ) ^ (-10 - (s c0 : ℤ)) := by
            rw [(hb _).2, if_neg hca]
          have e21 : (2:ℝ) ^ (-10 - (s c0 : ℤ)) * (2:ℝ) ^ (-11:ℤ) = (2:ℝ) ^ (-21 - (s c0 : ℤ)) := by
            rw [← zpow_add₀ two_ne_zero]; congr 1; ring
          have huv : (K.lin A.u b p j).val = (z ⟨c0, hc0⟩ : ℝ) * (2:ℝ) ^ (-21 - (s c0 : ℤ)) := by
            rw [hup.2, hbc, mul_comm ((2:ℝ) ^ (-11:ℤ)), mul_assoc, e21]
          obtain ⟨hbn, hbn1, hbn2⟩ := B16.exists_val (z ⟨c0, hc0⟩) (-14 - (s c0 : ℤ)) (hy.small _) (by omega) (by omega)
          have e14 : (2:ℝ) ^ (-14 - (s c0 : ℤ)) = 128 * (2:ℝ) ^ (-21 - (s c0 : ℤ)) := by
            rw [show (128:ℝ) = (2:ℝ) ^ (7:ℤ) by norm_num, ← zpow_add₀ two_ne_zero]; congr 1; ring
          have h := hidden_of hK b p j le_rfl (by norm_num) hG hup.1 huv hbn1 (by
            rw [hbn2, e14]
            push_cast
            ring) (by
            have hz := hy.small ⟨c0, hc0⟩
            have hz' : |(z ⟨c0, hc0⟩ : ℝ)| ≤ 256 := by exact_mod_cast hz
            have h2 : (0:ℝ) < (2:ℝ) ^ (-21 - (s c0 : ℤ)) := by positivity
            have h3 : (2:ℝ) ^ (-21 - (s c0 : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
            simp only [Int.cast_one, mul_one]
            rw [abs_mul, abs_mul, abs_of_pos h2]
            norm_num
            nlinarith [abs_nonneg (z ⟨c0, hc0⟩ : ℝ)])
          refine ⟨h.1, ?_⟩
          rw [h.2, hbn2]
          unfold xhatQE
          rw [if_neg hca, zN]
          rw [dif_pos hc0]
          push_cast
          rw [zpow_m14]
          field_simp
          ring
    | [], hok2 => simp at hok2
    | _ :: _ :: _, hok2 => simp at hok2

end TM.Look
