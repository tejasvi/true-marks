/-
TM.Look.P10Mk2: layer 10 at a MARK row (P10, the MARK rows): `Mark10`.
* the copy head's output at p in value dimension k < 60 is exactly the normalised entry of the source column srcL[k] at p - 1
  (TM.Look.P10Pick.head0_pick with TM.Look.P10Att.val_one; the entry is `GoodV`, TM.Look.P10Mk1);
* the output rows: the copy column colCopy[k] has the single entry 2^-47 at head 0, dimension k; every other column has no
  output row.  So the attention part is 2^-47 times that entry in the copy columns and 0 elsewhere, exactly (`attn_mark`);
* the residual holds the copies (0, or between 2^-93 and 51 x 2^-47 in size) in the copy columns, where the MARK row after the
  parse holds 0, and the MARK row's own entries elsewhere; it meets `MarkIn` (TM.Look.P10Mark);
* TM.Look.P10Mark.mark_mlp: the MLP clears the copy and payload columns and keeps the rest (`p10_mark`).
-/
import TM.Look.P10Mk1
import TM.Look.P10Mark

set_option maxRecDepth 100000

open scoped BigOperators
open B16 NetSem NetSem2 TM.System1

namespace TM.Look.P10A

open Cert NetSem2.M3 TM.Look.P10C Models.Qwen3_4B TM.Look.P10M

/-! ## 1. The output rows -/

/-- the output row of the copy column colCopy[k]: no veto part, the single entry 2^-47 at head 0, dimension k -/
def oOK (k : ℕ) : Bool := match TM.Look.Data.L10.o.find? (fun r => r.i == Q4.colCopy.getD k 0) with
  | some r => r.vexp.isNone && r.rest == [(k, 10240)]
  | none => false

theorem chk_o : (List.range 60).all oOK = true ∧ TM.Look.Data.L10.o.all (fun r => decide (r.i ∈ Q4.colCopy)) = true ∧
    Q4.colCopy.length = 60 := by decide +kernel

theorem v10240 : (bv 10240).val = (2:ℝ) ^ (-47:ℤ) := by
  rw [val_iv, show iv 10240 = 2 ^ 86 by decide]
  rw [show ((2 ^ 86 : ℤ) : ℝ) = (2:ℝ) ^ (86:ℤ) by norm_num, ← zpow_add₀ two_ne_zero]; norm_num

/-- the value dimension k of head 0 -/
def fk (k : ℕ) (hk : k < 60) : HD 64 := (⟨k / 64, by omega⟩, ⟨k % 64, by omega⟩)

theorem flatF_fk (k : ℕ) (hk : k < 60) : flatF (fk k hk) = k := by
  show k / 64 * 64 + k % 64 = k; omega

theorem flatQ_eq_k {i : Fin 32 × HD 64} {k : ℕ} (hk : k < 60) (h : flatQ i = k) : i = ((0 : Fin 32), fk k hk) := by
  obtain ⟨h0, f⟩ := i
  rw [flatQ_eq'] at h
  have hf := flatF_lt f
  have hh0 : h0.val = 0 := by omega
  have hff : flatF f = k := by omega
  have e1 : h0 = 0 := Fin.ext hh0
  have e2 : f = fk k hk := by
    obtain ⟨f1, f2⟩ := f
    unfold flatF at hff
    simp only at hff
    have hf1 := f1.isLt
    have hf2 := f2.isLt
    unfold fk
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · show f1.val = k / 64; omega
    · show f2.val = k % 64; omega
  rw [e1, e2]

theorem flatQ_fk (k : ℕ) (hk : k < 60) : flatQ (((0 : Fin 32), fk k hk) : Fin 32 × HD 64) = k := by
  rw [flatQ_eq', flatF_fk]; simp

/-- the entries of the output row of colCopy[k] -/
theorem o_copy (k : ℕ) (hk : k < 60) (c : Fin 2560) (hc : c.val = Q4.colCopy.getD k 0) (i : Fin 32 × HD 64) :
    TM.Look.A10.o c i = bv (if flatQ i = k then 10240 else 0) := by
  obtain ⟨ho, -, -⟩ := chk_o
  have hok := all_range ho k hk
  unfold oOK at hok
  show bentry TM.Look.Data.L10.o vq40 c.val (flatQ i) = _
  unfold bentry entryBits
  rw [hc]
  cases hf : TM.Look.Data.L10.o.find? (fun r => r.i == Q4.colCopy.getD k 0) with
  | none => rw [hf] at hok; exact absurd hok (by simp)
  | some r =>
    rw [hf] at hok
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, beq_iff_eq] at hok
    simp only [hok.1, hok.2, restAt]
    by_cases h : flatQ i = k
    · rw [if_pos h.symm, if_pos h]
    · rw [if_neg (fun e => h e.symm), if_neg h]

/-- a column that is no copy column has no output row -/
theorem o_none (c : Fin 2560) (hc : c.val ∉ Q4.colCopy) (i : Fin 32 × HD 64) : TM.Look.A10.o c i = 0#16 := by
  obtain ⟨-, hall, -⟩ := chk_o
  show bentry TM.Look.Data.L10.o vq40 c.val (flatQ i) = _
  have hnone : TM.Look.Data.L10.o.find? (fun r => r.i == c.val) = none := by
    rw [List.find?_eq_none]
    intro r hr
    have := List.all_eq_true.mp hall r hr
    simp only [decide_eq_true_eq] at this
    simp only [beq_iff_eq]
    intro he; rw [he] at this; exact hc this
  exact bentry_missing hnone

/-! ## 2. The attention part at the row p -/

variable {K : Kernel} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}

/-- a bf16 number z with GoodV: 2^-47 z is a bf16 number of exponent field at least 34 (or 0) -/
theorem scale47 (v : B16) (hv : GoodV v.val) (hv0 : v.val ≠ 0) :
    ∃ b : B16, b.fin ∧ 34 ≤ b.ex ∧ b.val = (2:ℝ) ^ (-47:ℤ) * v.val := by
  rcases hv with h0 | ⟨h1, h2⟩
  · exact absurd h0 hv0
  have hex : 81 ≤ v.ex := ex_ge v 81 (by norm_num) (by rw [show ((81:ℕ):ℤ) - 127 = -46 by norm_num]; exact h1)
  have hlt := v.ex_lt
  have hmf := val_mf v (by omega)
  have hma := mf_abs v
  set m : ℤ := (if v.neg then -((128 + v.fr : ℕ) : ℤ) else ((128 + v.fr : ℕ) : ℤ) : ℤ) with hm
  obtain ⟨b, hbf, hbv⟩ := exists_val m ((v.ex : ℤ) - 181) (hma.1.trans (by norm_num)) (by omega) (by omega)
  refine ⟨b, hbf, ?_, ?_⟩
  · apply ex_ge b 34 (by norm_num)
    rw [hbv, abs_mul, abs_of_pos (by positivity : (0:ℝ) < (2:ℝ) ^ ((v.ex : ℤ) - 181))]
    have hm1 : (128 : ℝ) ≤ |(m : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast hma.2
    have hp : (2:ℝ) ^ (-100:ℤ) ≤ (2:ℝ) ^ ((v.ex : ℤ) - 181) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    calc (2:ℝ) ^ ((34:ℕ) - 127 : ℤ) = 128 * (2:ℝ) ^ (-100:ℤ) := by norm_num [zpow_neg]
      _ ≤ |(m : ℝ)| * (2:ℝ) ^ ((v.ex : ℤ) - 181) := mul_le_mul hm1 hp (by positivity) (abs_nonneg _)
  · rw [hbv, hmf, ← mul_assoc, mul_comm ((2:ℝ) ^ (-47:ℤ)), mul_assoc, ← zpow_add₀ two_ne_zero]
    congr 2; ring

/-- **the attention part at p in a copy column** colCopy[k]: 2^-47 times the head output of dimension k, when that is GoodV;
every head output finite -/
theorem attn_copy (hK : K.Ok3 (1 / 1000000) 1000000 64 4096 4096 Ws Ns) (hso : Sh2 Ws (Fin 2560) (Fin 32 × HD 64))
    {grp : Fin 32 → Fin 8} {T : ℕ} (x : Fin T → Fin 2560 → B16) (p : Fin T)
    (hhf : ∀ i : Fin 32 × HD 64, (K.heads grp TM.Look.A10 (K.norm TM.Look.A10.n1 x) i.1 p i.2).fin)
    (k : ℕ) (hk : k < 60) (c : Fin 2560) (hc : c.val = Q4.colCopy.getD k 0)
    (hv : GoodV (K.heads grp TM.Look.A10 (K.norm TM.Look.A10.n1 x) 0 p (fk k hk)).val) :
    (K.attnPart grp TM.Look.A10 x p c).fin ∧
      (K.attnPart grp TM.Look.A10 x p c).val = (2:ℝ) ^ (-47:ℤ) * (K.heads grp TM.Look.A10 (K.norm TM.Look.A10.n1 x) 0 p (fk k hk)).val := by
  set hd : Fin T → Fin 32 × HD 64 → B16 := fun p i => K.heads grp TM.Look.A10 (K.norm TM.Look.A10.n1 x) i.1 p i.2 with hhd
  show (K.lin TM.Look.A10.o hd p c).fin ∧ (K.lin TM.Look.A10.o hd p c).val = _
  set i0 : Fin 32 × HD 64 := ((0 : Fin 32), fk k hk) with hi0
  have hw : ∀ i, TM.Look.A10.o c i = bv (if flatQ i = k then 10240 else 0) := o_copy k hk c hc
  have hwf : ∀ i, (TM.Look.A10.o c i).fin := by intro i; rw [hw i]; split_ifs <;> decide
  have hz : ∀ i, i ≠ i0 → (TM.Look.A10.o c i).val * (hd p i).val = 0 := by
    intro i hi
    have : flatQ i ≠ k := fun h => hi (flatQ_eq_k hk h)
    rw [hw i, if_neg this, bv_zero, NetSem2.val_zero16, zero_mul]
  have hw0 : (TM.Look.A10.o c i0).val = (2:ℝ) ^ (-47:ℤ) := by rw [hw i0, if_pos (flatQ_fk k hk), v10240]
  set v := hd p i0 with hvdef
  have hvv : v = K.heads grp TM.Look.A10 (K.norm TM.Look.A10.n1 x) 0 p (fk k hk) := rfl
  by_cases h0 : v.val = 0
  · have hall : ∀ i, (TM.Look.A10.o c i).val * (hd p i).val = 0 := by
      intro i
      by_cases hi : i = i0
      · rw [hi, ← hvdef, h0, mul_zero]
      · exact hz i hi
    obtain ⟨h1, h2⟩ := lin_zero2 hK.toOk2 TM.Look.A10.o hd p c hso hwf (fun i => hhf i) hall
    refine ⟨h1, ?_⟩
    rw [h2, ← hvv, h0, mul_zero]
  · obtain ⟨b, hbf, hbex, hbv⟩ := scale47 v (by rw [hvv]; exact hv) h0
    have hbig : ∑ i, |(TM.Look.A10.o c i).val * (hd p i).val| ≤ (2:ℝ) ^ (120:ℤ) := by
      have : ∑ i, |(TM.Look.A10.o c i).val * (hd p i).val| = |(TM.Look.A10.o c i0).val * v.val| := by
        rw [Finset.sum_eq_single i0 (fun i _ hi => by rw [hz i hi, abs_zero]) (by simp)]
      rw [this, hw0]
      have hvb : |v.val| ≤ 51 := by
        rcases (show GoodV v.val by rw [hvv]; exact hv) with h | ⟨_, h⟩
        · rw [h]; norm_num
        · exact h
      rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < (2:ℝ) ^ (-47:ℤ))]
      calc (2:ℝ) ^ (-47:ℤ) * |v.val| ≤ 1 * 51 := mul_le_mul (by norm_num [zpow_neg]) hvb (abs_nonneg _) (by norm_num)
        _ ≤ (2:ℝ) ^ (120:ℤ) := by norm_num
    have hNv : Nrm v := by
      rcases (show GoodV v.val by rw [hvv]; exact hv) with h | ⟨h1, _⟩
      · exact Or.inl h
      · right; exact le_trans (by norm_num [zpow_neg]) h1
    have hN : Nrm (TM.Look.A10.o c i0) ∧ Nrm v := ⟨Or.inr (by rw [hw0, abs_of_pos (by positivity)]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)), hNv⟩
    have h := lin_one hK.toOk2 TM.Look.A10.o hd p c hso hwf (fun i => hhf i) hbig i0 hz b hbf (by omega)
      (by rw [hw0, hbv]) hN
    exact ⟨h.1, by rw [h.2, hbv]⟩

/-- the attention part at p in a column that is no copy column: 0 -/
theorem attn_other (hK : K.Ok3 (1 / 1000000) 1000000 64 4096 4096 Ws Ns) (hso : Sh2 Ws (Fin 2560) (Fin 32 × HD 64))
    {grp : Fin 32 → Fin 8} {T : ℕ} (x : Fin T → Fin 2560 → B16) (p : Fin T)
    (hhf : ∀ i : Fin 32 × HD 64, (K.heads grp TM.Look.A10 (K.norm TM.Look.A10.n1 x) i.1 p i.2).fin)
    (c : Fin 2560) (hc : c.val ∉ Q4.colCopy) :
    (K.attnPart grp TM.Look.A10 x p c).fin ∧ (K.attnPart grp TM.Look.A10 x p c).val = 0 := by
  set hd : Fin T → Fin 32 × HD 64 → B16 := fun p i => K.heads grp TM.Look.A10 (K.norm TM.Look.A10.n1 x) i.1 p i.2 with hhd
  show (K.lin TM.Look.A10.o hd p c).fin ∧ (K.lin TM.Look.A10.o hd p c).val = 0
  have hw := o_none c hc
  exact lin_zero2 hK.toOk2 TM.Look.A10.o hd p c hso (fun i => by rw [hw i]; decide) (fun i => hhf i)
    (fun i => by rw [hw i, NetSem2.val_zero16, zero_mul])

end TM.Look.P10A
