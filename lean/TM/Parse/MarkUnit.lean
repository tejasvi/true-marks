/-
TM.Parse.MarkUnit: one unit of a parse layer at a MARK row in integer form.

A gate row of the block format is 2^k times the veto on the veto's support plus a sparse rest elsewhere.  At a MARK row in integer
form (TM.Parse.MarkInt) that is 0 on the veto's support, with every rest entry off the support and
* on an anchor column: 16 times the entry a whole number (the entry's whole number `ivb` divisible by 2^129),
* on any other column: 2^-10 times the entry a whole number (divisible by 2^143),
every product of the gate row with the normalised row is a whole number, and the gate is the rounding of the whole number
`gateZ rest z` (`gate_int`, contract v3's exact 24-bit sums).  With the up row 2^-11 at anchor 1 (an AND unit) the hidden value
is then n when the gate is 128 n, 1 <= n <= 256, and 0 when it is 0 or at most -128 (M3.MlpCore).
-/
import TM.Parse.MarkInt
import TM.Parse.MarkSum
import M3.MlpCore

set_option maxRecDepth 100000

open scoped BigOperators
open B16 NetSem NetSem2

namespace TM.Parse

open Cert

variable {K : Kernel} {eps base : ℝ} {m0 Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}

/-- the whole number of a bit pattern: value = ivb b * 2^-133 -/
def ivb (b : Nat) : Int := (bv b).ival

theorem val_ivb (b : Nat) : (bv b).val = (ivb b : ℝ) * (2:ℝ) ^ (-133:ℤ) := rfl

theorem ivb_zero : ivb 0 = 0 := by decide

/-- the coefficient of a rest entry at a MARK: at an anchor 16 times the entry, elsewhere 2^-10 times the entry -/
def coefAt (c b : Nat) : Int := if c ∈ anc then ivb b / 2 ^ 129 else ivb b / 2 ^ 143

/-- the entry is a whole multiple of the coefficient's unit -/
def coefOK (c b : Nat) : Bool := if c ∈ anc then ivb b % 2 ^ 129 == 0 else ivb b % 2 ^ 143 == 0

/-- the integer value of the gate of a rest at a MARK row in integer form z -/
def gateZ (rest : List (Nat × Nat)) (z : ℕ → ℤ) : ℤ :=
  (rest.map fun e => coefAt e.1 e.2 * (if e.1 ∈ anc then 1 else z e.1)).sum

/-- the size budget of a gate at a MARK with |z| <= 256 -/
def gateSize (rest : List (Nat × Nat)) : ℤ := (rest.map fun e => |coefAt e.1 e.2| * 256).sum

/-- the checks of one gate row for the integer MARK step: rest entries distinct, below 2560, off the veto's support, whole
multiples of the coefficient units, and the size budget -/
def gateRowOK (vq : Nat) (rest : List (Nat × Nat)) : Bool :=
  decide (rest.map (·.1)).Nodup &&
  rest.all (fun e => decide (e.1 < 2560) && fld vq e.1 % 32768 == 0 && coefOK e.1 e.2) &&
  decide (gateSize rest ≤ 2 ^ 24)

/-- the product of an entry with its normalised MARK entry is its coefficient times z (or times 1 at an anchor) -/
theorem prod_coef {c b : Nat} (hok : coefOK c b = true) (zc : ℤ) :
    (bv b).val * (if c ∈ anc then (16:ℝ) else (zc : ℝ) * (2:ℝ) ^ (-10:ℤ)) =
      ((coefAt c b * (if c ∈ anc then 1 else zc) : ℤ) : ℝ) := by
  unfold coefOK at hok
  unfold coefAt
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
    have h2 : ((2 ^ 143 : ℤ) : ℝ) = (2:ℝ) ^ (143:ℤ) := by norm_num
    have e : ((2 ^ 143 * q : ℤ) : ℝ) * (2:ℝ) ^ (-133:ℤ) * ((zc : ℝ) * (2:ℝ) ^ (-10:ℤ)) = (q : ℝ) * zc := by
      rw [Int.cast_mul, h2]
      have e1 : (2:ℝ) ^ (143:ℤ) * (2:ℝ) ^ (-133:ℤ) * (2:ℝ) ^ (-10:ℤ) = 1 := by
        rw [← zpow_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero]; norm_num
      calc (2:ℝ) ^ (143:ℤ) * (q : ℝ) * (2:ℝ) ^ (-133:ℤ) * ((zc : ℝ) * (2:ℝ) ^ (-10:ℤ))
          = (q : ℝ) * zc * ((2:ℝ) ^ (143:ℤ) * (2:ℝ) ^ (-133:ℤ) * (2:ℝ) ^ (-10:ℤ)) := by ring
        _ = (q : ℝ) * zc := by rw [e1, mul_one]
    rw [e]; push_cast; ring

/-- z on the natural numbers (0 beyond the width) -/
def zN (z : Fin 2560 → ℤ) (c : ℕ) : ℤ := if h : c < 2560 then z ⟨c, h⟩ else 0

theorem zN_fin (z : Fin 2560 → ℤ) (c : Fin 2560) : zN z c.val = z c := by
  unfold zN; rw [dif_pos c.isLt]

/-- the entry of a found row on a column where the veto is 0 is the rest's -/
theorem entry_rest {rows : List RowSpec} {vq i c : Nat} {r : RowSpec} (h : rows.find? (fun r => r.i == i) = some r)
    (hv : fld vq c % 32768 = 0) : entryBits rows vq i c = restAt r.rest c := by
  unfold entryBits
  rw [h]
  simp only
  cases r.vexp with
  | none => rfl
  | some k => simp [hv]

theorem coefOK_zero (c : Nat) : coefOK c 0 = true := by
  unfold coefOK
  rw [ivb_zero]
  split_ifs
  · rfl
  · rfl

theorem coefAt_zero (c : Nat) : coefAt c 0 = 0 := by
  unfold coefAt
  rw [ivb_zero]
  split_ifs
  · rfl
  · rfl

theorem gateRowOK_nodup {vq : Nat} {rest : List (Nat × Nat)} (h : gateRowOK vq rest = true) : colsNodup rest := by
  unfold gateRowOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1

theorem gateRowOK_ent {vq : Nat} {rest : List (Nat × Nat)} (h : gateRowOK vq rest = true) {e : Nat × Nat} (he : e ∈ rest) :
    e.1 < 2560 ∧ fld vq e.1 % 32768 = 0 ∧ coefOK e.1 e.2 = true := by
  unfold gateRowOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  have := h.1.2 e he
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
  exact ⟨this.1.1, this.1.2, this.2⟩

theorem gateRowOK_size {vq : Nat} {rest : List (Nat × Nat)} (h : gateRowOK vq rest = true) : gateSize rest ≤ 2 ^ 24 := by
  unfold gateRowOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

theorem coefOK_restAt {vq : Nat} {rest : List (Nat × Nat)} (h : gateRowOK vq rest = true) (c : Nat) :
    coefOK c (restAt rest c) = true := by
  by_cases hc : ∃ e ∈ rest, e.1 = c
  · obtain ⟨e, he, hec⟩ := hc
    have h1 := restAt_eq_of_mem (gateRowOK_nodup h) (c := e.1) (b := e.2) he
    rw [← hec, h1]
    exact (gateRowOK_ent h he).2.2
  · push Not at hc
    rw [restAt_eq_zero hc]
    exact coefOK_zero c

/-- a nonzero coefficient comes from an entry of size at least 2^-4 -/
theorem nrm_of_coef {c b : Nat} (hok : coefOK c b = true) (h : coefAt c b ≠ 0) : Nrm (bv b) := by
  right
  unfold coefOK at hok
  unfold coefAt at h
  rw [val_ivb, abs_mul, abs_of_pos unit_pos]
  have key : ∀ k : ℕ, k ≥ 129 → ivb b % 2 ^ k = 0 → ivb b / 2 ^ k ≠ 0 → (2:ℝ) ^ (-126:ℤ) ≤ |(ivb b : ℝ)| * (2:ℝ) ^ (-133:ℤ) := by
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
  · exact key 143 (by norm_num) (by simpa using hok) h

/-- **the gate of a unit at a MARK row in integer form**: the rounding of the whole number `gateZ` -/
theorem gate_int (hK : K.Ok3 eps base m0 Tmax Pmax Ws Ns) (heps : eps = 1 / 1000000) (hd : Sz2 Ns 2560)
    (hsg : Sh2 Ws (Fin 9728) (Fin 2560)) {B : BlockData} {vq : Nat}
    (hgf : ∀ (j : Fin 9728) (c : Fin 2560), ((layerOf B vq 2560 32 8 64 9728).g j c).fin)
    (hvanc : ∀ a ∈ anc, fld vq a % 32768 = 0)
    {T : ℕ} (y : Fin T → Fin 2560 → B16) (p : Fin T) {z : Fin 2560 → ℤ} (hy : IntRow (y p) z)
    (hzv : ∀ c : Fin 2560, fld vq c.val % 32768 ≠ 0 → z c = 0)
    (j : Fin 9728) {r : RowSpec} (hfind : B.g.find? (fun r => r.i == j.val) = some r) (hok : gateRowOK vq r.rest = true) :
    IsRound ((gateZ r.rest (zN z) : ℤ) : ℝ)
      (K.lin (layerOf B vq 2560 32 8 64 9728).g (K.norm (layerOf B vq 2560 32 8 64 9728).n2 y) p j) := by
  set A := layerOf B vq 2560 32 8 64 9728 with hA
  have hw : ∀ c, (A.n2 c).fin ∧ (A.n2 c).val = 1 := fun _ => bv_one
  have hb := fun c => norm_int hK heps hd hw y p hy c
  let F : ℕ → ℕ → ℤ := fun c b => coefAt c b * (if c ∈ anc then 1 else zN z c)
  have hF : ∀ c, F c 0 = 0 := fun c => by simp only [F, coefAt_zero, zero_mul]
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
      have := prod_coef (coefOK_restAt hok c.val) (z c)
      rw [this]
      simp only [zg, F, zN_fin]
    · have hz0 := hzv c hv
      have hca : c.val ∉ anc := fun h => hv (hvanc c.val h)
      simp only [zg, F, hca, ite_false, zN_fin, hz0, Int.cast_zero, zero_mul, mul_zero]
  have hsum : ∑ c, zg c = gateZ r.rest (zN z) :=
    sum_restAt_gen (d := 2560) F hF r.rest (gateRowOK_nodup hok) (fun e he => (gateRowOK_ent hok he).1)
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
      have hco : coefAt c.val (restAt r.rest c.val) ≠ 0 := by
        intro h0; apply hzc; simp only [zg, F, h0, zero_mul]
      refine ⟨?_, ?_⟩
      · have he : A.g j c = bv (restAt r.rest c.val) := by
          show bentry B.g vq j.val c.val = _
          unfold bentry
          rw [entry_rest hfind hv]
        rw [he]
        exact nrm_of_coef (coefOK_restAt hok c.val) hco
      · right
        rw [(hb c).2]
        by_cases hca : c.val ∈ anc
        · rw [if_pos hca]; norm_num
        · rw [if_neg hca]
          have hz : z c ≠ 0 := by
            intro h0; apply hzc; simp only [zg, F, hca, ite_false, zN_fin, h0, mul_zero]
          have hz1 : (1:ℝ) ≤ |(z c : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hz
          rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < (2:ℝ) ^ (-10:ℤ))]
          calc (2:ℝ) ^ (-126:ℤ) ≤ (2:ℝ) ^ (-10:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
            _ = 1 * (2:ℝ) ^ (-10:ℤ) := (one_mul _).symm
            _ ≤ |(z c : ℝ)| * (2:ℝ) ^ (-10:ℤ) := mul_le_mul_of_nonneg_right hz1 (by positivity)
  have hsz : ∑ c, |zg c| ≤ 2 ^ 24 := by
    let G : ℕ → ℕ → ℤ := fun c b => |F c b|
    have hG : ∀ c, G c 0 = 0 := fun c => by simp only [G, hF, abs_zero]
    have h1 := sum_restAt_gen (d := 2560) G hG r.rest (gateRowOK_nodup hok) (fun e he => (gateRowOK_ent hok he).1)
    have h2 : ∑ c, |zg c| = (r.rest.map fun e => G e.1 e.2).sum := by rw [← h1]
    rw [h2]
    have h3 : (r.rest.map fun e => G e.1 e.2).sum ≤ gateSize r.rest := by
      unfold gateSize
      apply List.sum_le_sum
      intro e he
      simp only [G, F, abs_mul]
      have hlt := (gateRowOK_ent hok he).1
      have hzb : |(if e.1 ∈ anc then (1:ℤ) else zN z e.1)| ≤ 256 := by
        split_ifs
        · norm_num
        · unfold zN; rw [dif_pos hlt]; exact hy.small _
      exact mul_le_mul_of_nonneg_left hzb (abs_nonneg _)
    exact h3.trans (gateRowOK_size hok)
  have := M3.gate_exact hK A.g (K.norm A.n2 y) p j hsg (hgf j) (fun c => (hb c).1) zg hprod hnrm hsz
  rwa [hsum] at this

/-- a gate that rounds a whole number 0 or at most -128 leaves the hidden value 0 -/
theorem hidden_zero_of (hK : K.Ok3 eps base m0 Tmax Pmax Ws Ns) {L : Layer 2560 32 8 64 9728} {T : ℕ}
    (b : Fin T → Fin 2560 → B16) (p : Fin T) (j : Fin 9728) {G : ℤ} (hG : IsRound (G : ℝ) (K.lin L.g b p j))
    (hoff : G = 0 ∨ G ≤ -128) (hu : (K.lin L.u b p j).fin) :
    (K.hidden L b p j).fin ∧ (K.hidden L b p j).val = 0 := by
  have h := M3.round_off hG (by
    rcases hoff with h | h
    · left; rw [h]; simp
    · right; exact_mod_cast h)
  exact M3.hidden_off hK.toOk2 b p j h.1 h.2 hu

/-- a gate that rounds the whole number 128 n (1 <= n) and an up value u with 128 n u a bf16 number b: the hidden value is b -/
theorem hidden_of (hK : K.Ok3 eps base m0 Tmax Pmax Ws Ns) {L : Layer 2560 32 8 64 9728} {T : ℕ}
    (b : Fin T → Fin 2560 → B16) (p : Fin T) (j : Fin 9728) {n : ℤ} (hn1 : 1 ≤ n) (hn2 : n ≤ 256)
    (hG : IsRound ((128 * n : ℤ) : ℝ) (K.lin L.g b p j)) (hu : (K.lin L.u b p j).fin) {u : ℝ}
    (huv : (K.lin L.u b p j).val = u) {hb : B16} (hbf : hb.fin) (hbv : hb.val = 128 * n * u) (hsmall : |128 * n * u| ≤ 2 ^ 100) :
    (K.hidden L b p j).fin ∧ (K.hidden L b p j).val = hb.val := by
  have hgv : (K.lin L.g b p j).val = (n : ℝ) * (2:ℝ) ^ (7:ℤ) :=
    hG.of_int n 7 (by rw [abs_le]; constructor <;> omega) (by norm_num) (by norm_num)
      (by push_cast; rw [show (2:ℝ) ^ (7:ℤ) = 128 by norm_num]; ring)
  have h128 : (128:ℝ) ≤ (K.lin L.g b p j).val := by
    rw [hgv]
    have : (1:ℝ) ≤ n := by exact_mod_cast hn1
    rw [show (2:ℝ) ^ (7:ℤ) = 128 by norm_num]
    linarith
  have hs := hK.silu_pos (fun i : Fin T × Fin 9728 => K.lin L.g b i.1 i.2) (p, j) hG.fin h128
  have e : (K.silu (fun i : Fin T × Fin 9728 => K.lin L.g b i.1 i.2) (p, j)).val * (K.lin L.u b p j).val = hb.val := by
    rw [hs.2]
    show (K.lin L.g b p j).val * (K.lin L.u b p j).val = hb.val
    rw [hgv, huv, hbv, show (2:ℝ) ^ (7:ℤ) = 128 by norm_num]
    ring
  have hm := hK.mul_ok (K.silu (fun i : Fin T × Fin 9728 => K.lin L.g b i.1 i.2))
    (fun i : Fin T × Fin 9728 => K.lin L.u b i.1 i.2) (p, j) hs.1 hu (by
      show |(K.silu (fun i : Fin T × Fin 9728 => K.lin L.g b i.1 i.2) (p, j)).val * (K.lin L.u b p j).val| ≤ _
      rw [e, hbv]
      calc |128 * (n : ℝ) * u| ≤ 2 ^ 100 := hsmall
        _ ≤ (2:ℝ) ^ (120:ℤ) := by norm_num)
  have hm' : IsRound ((K.silu (fun i : Fin T × Fin 9728 => K.lin L.g b i.1 i.2) (p, j)).val * (K.lin L.u b p j).val)
      (K.hidden L b p j) := hm
  rw [e] at hm'
  exact ⟨hm'.fin, hm'.exact hbf rfl⟩

end TM.Parse
