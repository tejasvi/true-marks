/-
TM.Look.MarkE1: a MARK row in integer form with one shift per column, its normalised row, and the gate of a unit there.

Adapted from the parse framework's TM.Parse.MarkInt (`IntRow`, `norm_int`) and TM.Parse.MarkUnit (`coefAt`, `gateZ`, `gateRowOK`,
`prod_coef`, `nrm_of_coef`, `gate_int`), with the code unit of column c equal to 2^(-14 - s c) instead of 2^-14, for shifts
s : ℕ → ℕ of at most 100 (`ShiftOK`).  Layer 12 reads the look-up results that layer 11 writes into LL_temp, 127 times
2^(o - 11) with o = -47 or -48 (the shifts 44 and 45), next to the codes of the interface (shift 0).

A MARK row in integer form with the shifts s (`IntRowE`): 1 at the ten anchors, z_c 2^(-14 - s c) elsewhere with |z_c| <= 256,
and the norm budget.  The norm returns 16 at the anchors and z_c 2^(-10 - s c) elsewhere (`norm_intE`, from TM.Parse.Norm16).
A gate row whose entries are whole multiples of the coefficient units (2^129 at an anchor, 2^(143 + s c) elsewhere, in units of
2^-133) has whole-number products with the normalised row, and its gate is the rounding of the whole number `gateZE` when the
sizes add up to at most 2^24 (`gate_intE`, contract v3's exact 24-bit sums).
-/
import TM.Parse.MarkUnit

set_option maxRecDepth 100000

open scoped BigOperators
open B16 NetSem NetSem2

namespace TM.Look

open Cert TM.Parse

variable {K : Kernel} {eps base : ℝ} {m0 Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}

/-- the shifts of the code units are at most 100 -/
def ShiftOK (s : ℕ → ℕ) : Prop := ∀ c, s c ≤ 100

/-- **a MARK row in integer form with the shifts s**: finite, 1 at the anchors, z_c 2^(-14 - s c) elsewhere, |z_c| <= 256,
within the norm budget -/
structure IntRowE (y : Fin 2560 → B16) (z : Fin 2560 → ℤ) (s : ℕ → ℕ) : Prop where
  fin : ∀ c, (y c).fin
  at_anc : ∀ c : Fin 2560, c.val ∈ anc → (y c).val = 1
  at_code : ∀ c : Fin 2560, c.val ∉ anc → (y c).val = (z c : ℝ) * (2:ℝ) ^ (-14 - (s c.val : ℤ))
  small : ∀ c, |z c| ≤ 256
  budget : restSq y ≤ 356 / 10000

/-- **the normalised row of a MARK row in integer form with the shifts s**: 16 at the anchors, z_c 2^(-10 - s c) elsewhere -/
theorem norm_intE (hK : K.Ok3 eps base m0 Tmax Pmax Ws Ns) (heps : eps = 1 / 1000000) (hd : Sz2 Ns 2560)
    {w : Fin 2560 → B16} (hw : ∀ c, (w c).fin ∧ (w c).val = 1) {T : ℕ} (x : Fin T → Fin 2560 → B16) (p : Fin T)
    {z : Fin 2560 → ℤ} {s : ℕ → ℕ} (hs : ShiftOK s) (hx : IntRowE (x p) z s) (c : Fin 2560) :
    (K.norm w x p c).fin ∧
      (K.norm w x p c).val = if c.val ∈ anc then 16 else (z c : ℝ) * (2:ℝ) ^ (-10 - (s c.val : ℤ)) := by
  obtain ⟨h1, h2, h3⟩ := norm16 hK heps hd hw x p hx.fin hx.at_anc hx.budget c
  refine ⟨h1, ?_⟩
  by_cases hc : c.val ∈ anc
  · rw [if_pos hc]
    obtain ⟨b, hb1, hb2, hb3⟩ := exists_16
    rw [h3 b hb1 hb2 (by rw [hx.at_anc c hc, hb3]; norm_num), hb3]
  · rw [if_neg hc]
    by_cases hz : z c = 0
    · rw [h2 (by rw [hx.at_code c hc, hz]; simp), hz]; simp
    · have hsc := hs c.val
      obtain ⟨b, hb1, hb2, hb3⟩ := exists_code (z c) (hx.small c) (-10 - (s c.val : ℤ)) (by omega) (by omega) hz
      rw [h3 b hb1 hb2 (by
        rw [hx.at_code c hc, hb3, mul_assoc]
        congr 1
        rw [show (16:ℝ) = (2:ℝ) ^ (4:ℤ) by norm_num, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
        congr 1; ring), hb3]

/-- the coefficient of a rest entry at a MARK with the shifts s: at an anchor 16 times the entry, elsewhere 2^(-10 - s c) times
the entry (as whole numbers: the entry's `ivb` over 2^129, or over 2^(143 + s c)) -/
def coefAtE (s : ℕ → ℕ) (c b : Nat) : Int := if c ∈ anc then ivb b / 2 ^ 129 else ivb b / 2 ^ (143 + s c)

/-- the entry is a whole multiple of the coefficient's unit -/
def coefOKE (s : ℕ → ℕ) (c b : Nat) : Bool := if c ∈ anc then ivb b % 2 ^ 129 == 0 else ivb b % 2 ^ (143 + s c) == 0

/-- the integer value of the gate of a rest at a MARK row in integer form z with the shifts s -/
def gateZE (s : ℕ → ℕ) (rest : List (Nat × Nat)) (z : ℕ → ℤ) : ℤ :=
  (rest.map fun e => coefAtE s e.1 e.2 * (if e.1 ∈ anc then 1 else z e.1)).sum

/-- the size budget of a gate at a MARK with |z| <= 256 -/
def gateSizeE (s : ℕ → ℕ) (rest : List (Nat × Nat)) : ℤ := (rest.map fun e => |coefAtE s e.1 e.2| * 256).sum

/-- the checks of one gate row: rest entries distinct, below 2560, off the veto's support, whole multiples of the coefficient
units, and the size budget -/
def gateRowOKE (s : ℕ → ℕ) (vq : Nat) (rest : List (Nat × Nat)) : Bool :=
  decide (rest.map (·.1)).Nodup &&
  rest.all (fun e => decide (e.1 < 2560) && fld vq e.1 % 32768 == 0 && coefOKE s e.1 e.2) &&
  decide (gateSizeE s rest ≤ 2 ^ 24)

theorem two_pow_cast (n : ℕ) : ((2 ^ n : ℤ) : ℝ) = (2:ℝ) ^ (n : ℤ) := by
  rw [zpow_natCast]; push_cast; rfl

/-- the product of an entry with its normalised MARK entry is its coefficient times z (or times 1 at an anchor) -/
theorem prod_coefE {s : ℕ → ℕ} {c b : Nat} (hok : coefOKE s c b = true) (zc : ℤ) :
    (bv b).val * (if c ∈ anc then (16:ℝ) else (zc : ℝ) * (2:ℝ) ^ (-10 - (s c : ℤ))) =
      ((coefAtE s c b * (if c ∈ anc then 1 else zc) : ℤ) : ℝ) := by
  unfold coefOKE at hok
  unfold coefAtE
  rw [val_ivb]
  by_cases hc : c ∈ anc
  · simp only [hc, ite_true, beq_iff_eq] at hok ⊢
    obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hok
    rw [hq, Int.mul_ediv_cancel_left _ (by positivity)]
    have h2 : ((2 ^ 129 : ℤ) : ℝ) = (2:ℝ) ^ (129:ℤ) := by norm_num
    have e : ((2 ^ 129 * q : ℤ) : ℝ) * (2:ℝ) ^ (-133:ℤ) * 16 = (q : ℝ) := by
      rw [Int.cast_mul, h2, show (16:ℝ) = (2:ℝ) ^ (4:ℤ) by norm_num,
        mul_comm ((2:ℝ) ^ (129:ℤ)) (q : ℝ), mul_assoc, mul_assoc, ← zpow_add₀ two_ne_zero,
        ← zpow_add₀ two_ne_zero]
      norm_num
    rw [e]; push_cast; ring
  · simp only [hc, ite_false, beq_iff_eq] at hok ⊢
    obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hok
    rw [hq, Int.mul_ediv_cancel_left _ (by positivity)]
    have h2 := two_pow_cast (143 + s c)
    have e : ((2 ^ (143 + s c) * q : ℤ) : ℝ) * (2:ℝ) ^ (-133:ℤ) * ((zc : ℝ) * (2:ℝ) ^ (-10 - (s c : ℤ))) =
        (q : ℝ) * zc := by
      rw [Int.cast_mul, h2]
      have e1 : (2:ℝ) ^ (((143 + s c : ℕ) : ℤ)) * (2:ℝ) ^ (-133:ℤ) * (2:ℝ) ^ (-10 - (s c : ℤ)) = 1 := by
        rw [← zpow_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero]
        rw [show (((143 + s c : ℕ) : ℤ)) + (-133) + (-10 - (s c : ℤ)) = 0 by push_cast; ring, zpow_zero]
      calc (2:ℝ) ^ (((143 + s c : ℕ) : ℤ)) * (q : ℝ) * (2:ℝ) ^ (-133:ℤ) * ((zc : ℝ) * (2:ℝ) ^ (-10 - (s c : ℤ)))
          = (q : ℝ) * zc * ((2:ℝ) ^ (((143 + s c : ℕ) : ℤ)) * (2:ℝ) ^ (-133:ℤ) * (2:ℝ) ^ (-10 - (s c : ℤ))) := by ring
        _ = (q : ℝ) * zc := by rw [e1, mul_one]
    rw [e]; push_cast; ring

theorem coefOKE_zero (s : ℕ → ℕ) (c : Nat) : coefOKE s c 0 = true := by
  unfold coefOKE
  rw [ivb_zero]
  split_ifs
  · rfl
  · simp

theorem coefAtE_zero (s : ℕ → ℕ) (c : Nat) : coefAtE s c 0 = 0 := by
  unfold coefAtE
  rw [ivb_zero]
  split_ifs
  · rfl
  · simp

theorem gateRowOKE_nodup {s : ℕ → ℕ} {vq : Nat} {rest : List (Nat × Nat)} (h : gateRowOKE s vq rest = true) :
    colsNodup rest := by
  unfold gateRowOKE at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1

theorem gateRowOKE_ent {s : ℕ → ℕ} {vq : Nat} {rest : List (Nat × Nat)} (h : gateRowOKE s vq rest = true) {e : Nat × Nat}
    (he : e ∈ rest) : e.1 < 2560 ∧ fld vq e.1 % 32768 = 0 ∧ coefOKE s e.1 e.2 = true := by
  unfold gateRowOKE at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  have := h.1.2 e he
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
  exact ⟨this.1.1, this.1.2, this.2⟩

theorem gateRowOKE_size {s : ℕ → ℕ} {vq : Nat} {rest : List (Nat × Nat)} (h : gateRowOKE s vq rest = true) :
    gateSizeE s rest ≤ 2 ^ 24 := by
  unfold gateRowOKE at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

theorem coefOKE_restAt {s : ℕ → ℕ} {vq : Nat} {rest : List (Nat × Nat)} (h : gateRowOKE s vq rest = true) (c : Nat) :
    coefOKE s c (restAt rest c) = true := by
  by_cases hc : ∃ e ∈ rest, e.1 = c
  · obtain ⟨e, he, hec⟩ := hc
    have h1 := restAt_eq_of_mem (gateRowOKE_nodup h) (c := e.1) (b := e.2) he
    rw [← hec, h1]
    exact (gateRowOKE_ent h he).2.2
  · push Not at hc
    rw [restAt_eq_zero hc]
    exact coefOKE_zero s c

/-- a nonzero coefficient comes from a normal entry -/
theorem nrm_of_coefE {s : ℕ → ℕ} {c b : Nat} (hok : coefOKE s c b = true) (h : coefAtE s c b ≠ 0) : Nrm (bv b) := by
  right
  unfold coefOKE at hok
  unfold coefAtE at h
  rw [val_ivb, abs_mul, abs_of_pos unit_pos]
  have key : ∀ k : ℕ, k ≥ 129 → ivb b % 2 ^ k = 0 → ivb b / 2 ^ k ≠ 0 →
      (2:ℝ) ^ (-126:ℤ) ≤ |(ivb b : ℝ)| * (2:ℝ) ^ (-133:ℤ) := by
    intro k hk h1 h2
    obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero h1
    rw [hq, Int.mul_ediv_cancel_left _ (by positivity)] at h2
    rw [hq]
    have hq1 : (1:ℝ) ≤ |(q : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h2
    push_cast
    rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 ^ k)]
    have hk' : (2:ℝ) ^ (-126:ℤ) ≤ (2:ℝ) ^ k * (2:ℝ) ^ (-133:ℤ) := by
      rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    calc (2:ℝ) ^ (-126:ℤ) ≤ (2:ℝ) ^ k * (2:ℝ) ^ (-133:ℤ) := hk'
      _ = 2 ^ k * 1 * (2:ℝ) ^ (-133:ℤ) := by ring
      _ ≤ 2 ^ k * |(q : ℝ)| * (2:ℝ) ^ (-133:ℤ) := by gcongr
  split_ifs at hok h with hc
  · exact key 129 le_rfl (by simpa using hok) h
  · exact key (143 + s c) (by omega) (by simpa using hok) h

/-- **the gate of a unit at a MARK row in integer form with the shifts s**: the rounding of the whole number `gateZE` -/
theorem gate_intE (hK : K.Ok3 eps base m0 Tmax Pmax Ws Ns) (heps : eps = 1 / 1000000) (hd : Sz2 Ns 2560)
    (hsg : Sh2 Ws (Fin 9728) (Fin 2560)) {B : BlockData} {vq : Nat}
    (hgf : ∀ (j : Fin 9728) (c : Fin 2560), ((layerOf B vq 2560 32 8 64 9728).g j c).fin)
    (hvanc : ∀ a ∈ anc, fld vq a % 32768 = 0) {s : ℕ → ℕ} (hs : ShiftOK s)
    {T : ℕ} (y : Fin T → Fin 2560 → B16) (p : Fin T) {z : Fin 2560 → ℤ} (hy : IntRowE (y p) z s)
    (hzv : ∀ c : Fin 2560, fld vq c.val % 32768 ≠ 0 → z c = 0)
    (j : Fin 9728) {r : RowSpec} (hfind : B.g.find? (fun r => r.i == j.val) = some r) (hok : gateRowOKE s vq r.rest = true) :
    IsRound ((gateZE s r.rest (zN z) : ℤ) : ℝ)
      (K.lin (layerOf B vq 2560 32 8 64 9728).g (K.norm (layerOf B vq 2560 32 8 64 9728).n2 y) p j) := by
  set A := layerOf B vq 2560 32 8 64 9728 with hA
  have hw : ∀ c, (A.n2 c).fin ∧ (A.n2 c).val = 1 := fun _ => bv_one
  have hb := fun c => norm_intE hK heps hd hw y p hs hy c
  let F : ℕ → ℕ → ℤ := fun c b => coefAtE s c b * (if c ∈ anc then 1 else zN z c)
  have hF : ∀ c, F c 0 = 0 := fun c => by simp only [F, coefAtE_zero, zero_mul]
  set zg : Fin 2560 → ℤ := fun c => F c.val (restAt r.rest c.val) with hzg
  have hprod : ∀ c, (A.g j c).val * (K.norm A.n2 y p c).val = zg c := by
    intro c
    rw [(hb c).2]
    by_cases hv : fld vq c.val % 32768 = 0
    · have he : A.g j c = bv (restAt r.rest c.val) := by
        show bentry B.g vq j.val c.val = _
        unfold bentry
        rw [entry_rest hfind hv]
      rw [he]
      have := prod_coefE (coefOKE_restAt hok c.val) (z c)
      rw [this]
      simp only [zg, F, zN_fin]
    · have hz0 := hzv c hv
      have hca : c.val ∉ anc := fun h => hv (hvanc c.val h)
      simp only [zg, F, hca, ite_false, zN_fin, hz0, Int.cast_zero, zero_mul, mul_zero]
  have hsum : ∑ c, zg c = gateZE s r.rest (zN z) :=
    sum_restAt_gen (d := 2560) F hF r.rest (gateRowOKE_nodup hok) (fun e he => (gateRowOKE_ent hok he).1)
  have hnrm : ∀ c, zg c = 0 ∨ (Nrm (A.g j c) ∧ Nrm (K.norm A.n2 y p c)) := by
    intro c
    by_cases hzc : zg c = 0
    · exact Or.inl hzc
    · right
      have hv : fld vq c.val % 32768 = 0 := by
        by_contra hv
        apply hzc
        have hz0 := hzv c hv
        have hca : c.val ∉ anc := fun h => hv (hvanc c.val h)
        simp only [zg, F, hca, ite_false, zN_fin, hz0, mul_zero]
      have hco : coefAtE s c.val (restAt r.rest c.val) ≠ 0 := by
        intro h0; apply hzc; simp only [zg, F, h0, zero_mul]
      refine ⟨?_, ?_⟩
      · have he : A.g j c = bv (restAt r.rest c.val) := by
          show bentry B.g vq j.val c.val = _
          unfold bentry
          rw [entry_rest hfind hv]
        rw [he]
        exact nrm_of_coefE (coefOKE_restAt hok c.val) hco
      · right
        rw [(hb c).2]
        by_cases hca : c.val ∈ anc
        · rw [if_pos hca]; norm_num
        · rw [if_neg hca]
          have hz : z c ≠ 0 := by
            intro h0; apply hzc; simp only [zg, F, hca, ite_false, zN_fin, h0, mul_zero]
          have hz1 : (1:ℝ) ≤ |(z c : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hz
          have hsc := hs c.val
          rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < (2:ℝ) ^ (-10 - (s c.val : ℤ)))]
          calc (2:ℝ) ^ (-126:ℤ) ≤ (2:ℝ) ^ (-10 - (s c.val : ℤ)) := zpow_le_zpow_right₀ (by norm_num) (by omega)
            _ = 1 * (2:ℝ) ^ (-10 - (s c.val : ℤ)) := (one_mul _).symm
            _ ≤ |(z c : ℝ)| * (2:ℝ) ^ (-10 - (s c.val : ℤ)) := mul_le_mul_of_nonneg_right hz1 (by positivity)
  have hsz : ∑ c, |zg c| ≤ 2 ^ 24 := by
    let G : ℕ → ℕ → ℤ := fun c b => |F c b|
    have hG : ∀ c, G c 0 = 0 := fun c => by simp only [G, hF, abs_zero]
    have h1 := sum_restAt_gen (d := 2560) G hG r.rest (gateRowOKE_nodup hok) (fun e he => (gateRowOKE_ent hok he).1)
    have h2 : ∑ c, |zg c| = (r.rest.map fun e => G e.1 e.2).sum := by rw [← h1]
    rw [h2]
    have h3 : (r.rest.map fun e => G e.1 e.2).sum ≤ gateSizeE s r.rest := by
      unfold gateSizeE
      apply List.sum_le_sum
      intro e he
      simp only [G, F, abs_mul]
      have hlt := (gateRowOKE_ent hok he).1
      have hzb : |(if e.1 ∈ anc then (1:ℤ) else zN z e.1)| ≤ 256 := by
        split_ifs
        · norm_num
        · unfold zN; rw [dif_pos hlt]; exact hy.small _
      exact mul_le_mul_of_nonneg_left hzb (abs_nonneg _)
    exact h3.trans (gateRowOKE_size hok)
  have := M3.gate_exact hK A.g (K.norm A.n2 y) p j hsg (hgf j) (fun c => (hb c).1) zg hprod hnrm hsz
  rwa [hsum] at this

end TM.Look
