/-
TM.Look.P10Y: rows of width 2560 known by their bits after the input norm (weight 1, eps = 10^-6), and the row PYES of YES and
GIVEN (layer 10's input row there).
* `chkNormW`: the kernel check of such a row: finite entries at most 2^20, a scale bracket R (R / 2^40 <= rho <= (R + 1) / 2^40),
  and every entry outside the list `bad` normalised to the claimed bits (contract v3's tight norm clause with the joint paper's
  `knw` and `knw_up` margins; zeros give zeros);
* `norm_known`: the norm of such a row returns the claimed bits outside `bad`, and everywhere it is within 1/200 of x / rho;
* `pyes_norm`: PYES normalises to `pyesHat` outside the 22 entries of `pyesBad` (TM.Look.Data.PY); in particular column 1 to
  9/8, column 966 to 2, column 17 to 0, and every column of the support of v40 to 0.
-/
import TM.Look.Data.PY
import TM.Parse.Rows
import TM.Look.Veto40
import M3.ExactData
import M3.DesThm
import NetSem2.Exact3

set_option maxRecDepth 100000

open scoped BigOperators
open B16 NetSem NetSem2

namespace TM.Look.P10Y

open Cert NetSem2.M3 TM.Look.Data.PY

variable {K : Kernel} {eps base : ℝ} {m0 Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}

/-- the check of one entry c (bits b, claimed normalised bits h) -/
def entOK (R : Int) (bad : List Nat) (c b h : Nat) : Bool :=
  if iv b = 0 then iv h == 0 && finB h else decide (c ∈ bad) || knw b h R || knw_up b h R

/-- the entries from column c on, in one pass over the two lists -/
def entsOK (R : Int) (bad : List Nat) : Nat → List Nat → List Nat → Bool
  | _, [], [] => true
  | c, b :: bs, h :: hs => entOK R bad c b h && entsOK R bad (c + 1) bs hs
  | _, _, _ => false

theorem entsOK_spec (R : Int) (bad : List Nat) : ∀ (v hat : List Nat) (c0 : Nat), entsOK R bad c0 v hat = true →
    ∀ i < v.length, entOK R bad (c0 + i) (v.getD i 0) (hat.getD i 0) = true := by
  intro v
  induction v with
  | nil => intro hat c0 _ i hi; simp at hi
  | cons b bs ih =>
    intro hat c0 h i hi
    cases hat with
    | nil => simp [entsOK] at h
    | cons h0 hs =>
      simp only [entsOK, Bool.and_eq_true] at h
      cases i with
      | zero => simpa using h.1
      | succ i =>
        have := ih hs (c0 + 1) h.2 i (by simpa using hi)
        simpa [Nat.add_assoc, Nat.add_comm 1 i] using this

/-- the kernel check of a normalised row of width 2560 whose entries outside `bad` are settled -/
def chkNormW (v hat : List Nat) (R : Int) (bad : List Nat) : Bool :=
  decide (v.length = 2560) && v.all (fun b => finB b && decide (|iv b| ≤ 2 ^ 153)) && brk v 2560 1 1000000 R &&
  entsOK R bad 0 v hat

theorem sum_getD2560 (g : ℕ → ℤ) (l : List ℕ) (hl : l.length = 2560) :
    ∑ c : Fin 2560, g (l.getD c.val 0) = (l.map g).sum := by
  have := sum_getD g l 2560 hl
  simpa using this

/-- **a row known by its bits, after the norm with weight 1** -/
theorem norm_known (hK : K.Ok3 eps base m0 Tmax Pmax Ws Ns) (heps : eps = ((1:ℕ):ℝ) / ((1000000:ℕ):ℝ)) (hd : Sz2 Ns 2560)
    {v hat : List Nat} {R : Int} {bad : List Nat} (hc : chkNormW v hat R bad = true)
    {T : ℕ} (w : Fin 2560 → B16) (hw : ∀ c, (w c).fin ∧ (w c).val = 1) (x : Fin T → Fin 2560 → B16) (p : Fin T)
    (hx : ∀ c : Fin 2560, x p c = bv (v.getD c.val 0)) :
    (∀ c, (x p c).fin ∧ |(x p c).val| ≤ 2 ^ 20) ∧
    (∀ c : Fin 2560, c.val ∉ bad → (K.norm w x p c).fin ∧ (K.norm w x p c).val = (bv (hat.getD c.val 0)).val) ∧
    (∀ c, (K.norm w x p c).fin ∧
      |(K.norm w x p c).val - (x p c).val / rho eps (x p)| ≤ |(x p c).val / rho eps (x p)| / 200 + (2:ℝ) ^ (-134:ℤ)) ∧
    ((R:ℝ) / 2 ^ 40 ≤ rho eps (x p) ∧ rho eps (x p) ≤ (R + 1 : ℝ) / 2 ^ 40) := by
  have heps0 : 0 < eps := by rw [heps]; norm_num
  simp only [chkNormW, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hl, hall⟩, hbrk⟩, hent⟩ := hc
  have hen : ∀ c : Fin 2560, finB (v.getD c.val 0) = true ∧ |iv (v.getD c.val 0)| ≤ 2 ^ 153 := by
    intro c
    have := List.all_eq_true.mp hall _ (getD_mem_of_lt (by rw [hl]; exact c.isLt))
    simpa [Bool.and_eq_true, decide_eq_true_eq] using this
  have hxf : ∀ c, (x p c).fin ∧ |(x p c).val| ≤ 2 ^ 20 := by
    intro c
    rw [hx c]
    refine ⟨bv_fin (hen c).1, ?_⟩
    have := abs_val_le (a := bv (v.getD c.val 0)) (n := 153) (hen c).2
    have e : (2:ℝ) ^ ((153:ℕ) - 133 : ℤ) = 2 ^ 20 := by norm_num
    rw [e] at this; exact this
  have hxf56 : ∀ c, |(x p c).val| ≤ (2:ℝ) ^ (56:ℤ) := fun c => (hxf c).2.trans (by norm_num)
  have hcard : Sz2 Ns (Fintype.card (Fin 2560)) := by rw [Fintype.card_fin]; exact hd
  have hone := fun c => norm_one2 hK.toOk2 heps0 w x p c (hw c) (fun c => (hxf c).1) hxf56 hcard
  have hsum : ∑ c, (x p c).ival ^ 2 = (v.map fun b => iv b ^ 2).sum := by
    rw [← sum_getD2560 (fun b => iv b ^ 2) v hl]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hx c]; rfl
  obtain ⟨hb1, hb2⟩ := brk_rho (by norm_num) (x p) (Fintype.card_fin 2560) v R hsum hbrk
  rw [← heps] at hb1 hb2
  have hR0 : 0 < R := by
    simp only [brk, Bool.and_eq_true, decide_eq_true_eq] at hbrk; exact hbrk.1.1
  refine ⟨hxf, fun c hcb => ?_, fun c => ⟨(hone c).1, (hone c).2.2⟩, hb1, hb2⟩
  have he := entsOK_spec R bad v hat 0 hent c.val (by rw [hl]; exact c.isLt)
  rw [Nat.zero_add] at he
  unfold entOK at he
  rw [(hone c).2.1]
  refine ⟨(hone c).1, ?_⟩
  split_ifs at he with h0
  · simp only [Bool.and_eq_true, beq_iff_eq] at he
    rw [(rms_zero hK.toOk2 x p c hcard (fun c => (hxf c).1) hxf56 (by rw [hx c]; exact val_eq_zero_of_iv h0)).2]
    rw [val_eq_zero_of_iv he.1]
  · simp only [Bool.or_eq_true, decide_eq_true_eq] at he
    rcases he with (hb | hk) | hk
    · exact absurd hb hcb
    · exact (rms_knw hK x p c hcard (fun c => (hxf c).1) hxf56 hb1 hb2 hR0 (v.getD c.val 0) (hat.getD c.val 0)
        (by rw [hx c]) hk).2
    · exact (rms_knw_up hK x p c hcard (fun c => (hxf c).1) hxf56 hb1 hb2 hR0 (v.getD c.val 0) (hat.getD c.val 0)
        (by rw [hx c]) hk).2

/-! ## PYES -/

theorem pyes_bits : pyesBits = (List.range 2560).map (fun c => fld TM.Parse.PYES c) := by decide +kernel

theorem pyes_chk : chkNormW pyesBits pyesHat pyesR pyesBad = true := by decide +kernel

theorem pyes_len : pyesBits.length = 2560 := by decide

theorem pyes_row (c : Fin 2560) : Cert.rowE TM.Parse.PYES 2560 c = bv (pyesBits.getD c.val 0) := by
  rw [pyes_bits, List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range]
  rfl

/-- the facts of the normalised PYES that layer 10 uses: column 1 is 9/8 (bits 16272), column 966 is 2 (bits 16384),
column 17 and every column of the support of v40 hold 0 -/
theorem pyes_hat_chk : pyesHat.getD 1 0 = 16272 ∧ pyesHat.getD 966 0 = 16384 ∧ pyesBits.getD 17 0 = 0 ∧
    (List.range 2560).all (fun c => fld vq40 c % 32768 == 0 || pyesBits.getD c 0 == 0) = true ∧
    1 ∉ pyesBad ∧ 966 ∉ pyesBad := by
  decide +kernel

end TM.Look.P10Y
