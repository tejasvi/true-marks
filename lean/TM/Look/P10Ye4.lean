/-
TM.Look.P10Ye4: the MLP of layer 10 at a YES or GIVEN row behind a MARK (the record regime).
The normalised row (`RecRegime`): 9/8 at column 1, 197/64 at column 10, 0 at column 17 and on the support of v40, the found
copy 51 x 2^-43, the DF copy 51 x 2^-49 df, every bit copy 51 x 2^-49 bit (no bit without df).  Then (kernel checks of
TM.Look.P10Ye3):
* every record unit's gate is exactly 16 g16 (contract v3's exact sums, in units of 16): 208 for a unit that fires, at most
  -128 otherwise; its up value is 2^-10 x 197/64; a firing unit's hidden value is round(208 x 197 / 2^16) = 5/8, every other
  record unit's 0;
* every erasure unit's gate is -120 x 9/8 = -135, so its hidden value is 0; every unit without rows has hidden value 0;
* the down row of the copy column i gives exactly 5/4096 times the record's code in column i (`expectOut`); every other column
  gets 0.
-/
import TM.Look.P10Ye3

set_option maxRecDepth 100000
set_option exponentiation.threshold 600

open scoped BigOperators
open B16 NetSem NetSem2 TM.System1

namespace TM.Look.P10A

open Cert NetSem2.M3 TM.Look.P10C Models.Qwen3_4B TM.Look.P10M

/-- sums over Fin n of a function of the listed bits -/
theorem sum_restAt {n : ℕ} {R : Type} [AddCommMonoid R] (f : ℕ → ℕ → R) (hf0 : ∀ c, f c 0 = 0) :
    ∀ (rest : List (ℕ × ℕ)), (rest.map (·.1)).Nodup → (∀ e ∈ rest, e.1 < n) →
      ∑ c : Fin n, f c.val (restAt rest c.val) = (rest.map (fun e => f e.1 e.2)).sum := by
  intro rest
  induction rest with
  | nil => intro _ _; simp [restAt, hf0]
  | cons e es ih =>
    intro hnd hlt
    rw [List.map_cons, List.nodup_cons] at hnd
    have hlt' : ∀ e' ∈ es, e'.1 < n := fun e' he' => hlt e' (List.mem_cons_of_mem _ he')
    have he0 : restAt es e.1 = 0 := restAt_zero es e.1 (fun e' he' h => hnd.1 (by rw [← h]; exact List.mem_map.mpr ⟨e', he', rfl⟩))
    have hsplit : ∀ c : Fin n, f c.val (restAt (e :: es) c.val) =
        (if c = ⟨e.1, hlt e (List.mem_cons_self ..)⟩ then f e.1 e.2 else 0) + f c.val (restAt es c.val) := by
      intro c
      by_cases hc : c = ⟨e.1, hlt e (List.mem_cons_self ..)⟩
      · have hcv : c.val = e.1 := by rw [hc]
        rw [if_pos hc, hcv, he0, hf0, add_zero]
        simp [restAt]
      · have hcv : e.1 ≠ c.val := fun h => hc (Fin.ext h.symm)
        rw [if_neg hc, zero_add]
        simp [restAt, hcv]
    rw [Finset.sum_congr rfl (fun c _ => hsplit c), Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ _),
      ih hnd.2 hlt', List.map_cons, List.sum_cons]

/-! ## 1. The normalised row -/

/-- the normalised row at a YES or GIVEN position behind a MARK, after the attention -/
structure RecRegime (xh : Fin 2560 → B16) (df : Bool) (bitc : ℕ → Bool) : Prop where
  fin : ∀ c, (xh c).fin
  bd : ∀ c, |(xh c).val| ≤ 2 ^ 10
  v1 : (xh 1).val = 9 / 8
  v10 : (xh 10).val = 197 / 64
  v17 : (xh 17).val = 0
  v40 : ∀ c : Fin 2560, fld vq40 c.val % 32768 ≠ 0 → (xh c).val = 0
  found : (xh 154).val = 51 * (2:ℝ) ^ (-43:ℤ)
  dfv : (xh 161).val = if df then 51 * (2:ℝ) ^ (-49:ℤ) else 0
  bits : ∀ c : Fin 2560, c.val ∈ Q4.colCopy.drop 2 → (xh c).val = if bitc c.val then 51 * (2:ℝ) ^ (-49:ℤ) else 0
  nodf : df = false → ∀ c, c ∈ Q4.colCopy.drop 2 → bitc c = false

/-- the bit a record unit reads -/
def bitFor (bitc : ℕ → Bool) (rest : List (ℕ × ℕ)) : Bool := match extraCol rest with
  | some c => bitc c
  | none => false

theorem drop2_facts : (Q4.colCopy.drop 2).all (fun c => decide (c ≠ 10) && decide (c ≠ 154) && decide (c ≠ 161) &&
    decide (c < 2560) && fld vq40 c % 32768 == 0) = true := by decide +kernel

theorem drop2_fact {c : ℕ} (hc : c ∈ Q4.colCopy.drop 2) : c ≠ 10 ∧ c ≠ 154 ∧ c ≠ 161 ∧ c < 2560 ∧ fld vq40 c % 32768 = 0 := by
  have := List.all_eq_true.mp drop2_facts c hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
  exact ⟨this.1.1.1.1, this.1.1.1.2, this.1.1.2, this.1.2, this.2⟩

theorem vb51205 : (bv 51205).val = -136192 := v51205
theorem vb23424 : (bv 23424).val = (2:ℝ) ^ (56:ℤ) := by rw [val_iv, show iv 23424 = 2 ^ 189 by decide]; norm_num [zpow_neg]
theorem vb23168 : (bv 23168).val = (2:ℝ) ^ (54:ℤ) := by rw [val_iv, show iv 23168 = 2 ^ 187 by decide]; norm_num [zpow_neg]
theorem vb23040 : (bv 23040).val = (2:ℝ) ^ (53:ℤ) := by rw [val_iv, show iv 23040 = 2 ^ 186 by decide]; norm_num [zpow_neg]
theorem vb55808 : (bv 55808).val = -(2:ℝ) ^ (53:ℤ) := by rw [val_iv, show iv 55808 = -(2 ^ 186) by decide]; norm_num [zpow_neg]

variable {K : Kernel} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ} {T : ℕ}

/-- **the gate of a record unit** in the record regime: exactly 16 g16 -/
theorem rec_gate (hK : K.Ok3 (1 / 1000000) 1000000 64 4096 4096 Ws Ns) (hsg : Sh2 Ws (Fin 9728) (Fin 2560))
    (hgf : ∀ j c, (TM.Look.A10.g j c).fin) (xh : Fin T → Fin 2560 → B16) (p : Fin T) {df : Bool} {bitc : ℕ → Bool}
    (hR : RecRegime (xh p) df bitc) (j : Fin 9728) {r : RowSpec} (hg : gRow j.val = some r) (hr : recGateOK r = true)
    (hcase : (df, bitFor bitc r.rest) ∈ cases3) :
    (K.lin TM.Look.A10.g xh p j).fin ∧ (K.lin TM.Look.A10.g xh p j).val = 16 * (g16 r.rest df (bitFor bitc r.rest) : ℝ) := by
  set b := bitFor bitc r.rest with hb
  unfold recGateOK at hr
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hr
  obtain ⟨⟨⟨_, hrest⟩, hlen⟩, hcs⟩ := hr
  unfold recRestOK at hrest
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hrest
  obtain ⟨⟨⟨⟨⟨hent, hnd⟩, _⟩, _⟩, _⟩, hext⟩ := hrest
  have hcb := List.all_eq_true.mp hcs _ hcase
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hcb
  have hg16 : |g16 r.rest df b| ≤ 256 := hcb.2
  -- every entry of the row
  have hentry : ∀ e ∈ r.rest, e.1 < 2560 ∧ fld vq40 e.1 % 32768 = 0 ∧ e.2 ≠ 0 ∧ |prod16 df b e| ≤ 26201 ∧
      ∀ c : Fin 2560, c.val = e.1 → (bv e.2).val * (xh p c).val = (prod16 df b e : ℝ) * (2:ℝ) ^ (4:ℤ) ∧
        (prod16 df b e ≠ 0 → Nrm (bv e.2) ∧ Nrm (xh p c)) := by
    intro e he
    have h1 := List.all_eq_true.mp hent e he
    unfold entOK16 at h1
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
    rcases h1 with ((h10 | h154) | ⟨h161, hw⟩) | ⟨hcp, hw⟩
    · subst h10
      refine ⟨by norm_num, anc_off' (by simp), by norm_num, by simp [prod16], fun c hc => ?_⟩
      have : c = 10 := Fin.ext hc
      subst this
      refine ⟨?_, fun _ => ⟨nrm_of_ex (by decide), Or.inr (by rw [hR.v10]; norm_num [zpow_neg])⟩⟩
      rw [vb51205, hR.v10]; simp [prod16]; norm_num
    · subst h154
      refine ⟨by norm_num, erCols_off' (copy_erCols (by decide)), by norm_num, by simp [prod16], fun c hc => ?_⟩
      have : c = 154 := Fin.ext hc
      subst this
      refine ⟨?_, fun _ => ⟨nrm_of_ex (by decide), Or.inr (by rw [hR.found]; norm_num [zpow_neg])⟩⟩
      rw [vb23424, hR.found]; simp [prod16]; norm_num [zpow_neg]
    · have hoff : fld vq40 161 % 32768 = 0 := erCols_off' (copy_erCols (by decide))
      have hx161 := hR.dfv
      have hp : prod16 df b e = (if e.2 = 23168 then 102 else 51) * (if df then 1 else 0) := by
        unfold prod16; rw [if_neg (by rw [h161]; norm_num), if_neg (by rw [h161]; norm_num), if_pos h161]
      refine ⟨by rw [h161]; norm_num, by rw [h161]; exact hoff, ?_, ?_, fun c hc => ?_⟩
      · rcases hw with h | h
        · rw [h]; norm_num
        · rw [h]; norm_num
      · rw [hp]; split_ifs <;> norm_num
      · have hc161 : c = 161 := Fin.ext (by rw [hc, h161]; rfl)
        rw [hc161, hp]
        rcases hw with h | h
        · rw [h, vb23168, if_pos rfl]
          cases df with
          | false =>
            have h0 : (xh p 161).val = 0 := hx161
            rw [h0]; simp
          | true =>
            have h1 : (xh p 161).val = 51 * (2:ℝ) ^ (-49:ℤ) := hx161
            rw [h1]
            refine ⟨by norm_num [zpow_neg], fun _ => ⟨nrm_of_ex (by decide), Or.inr ?_⟩⟩
            rw [h1]; norm_num [zpow_neg]
        · rw [h, vb23040, if_neg (by norm_num)]
          cases df with
          | false =>
            have h0 : (xh p 161).val = 0 := hx161
            rw [h0]; simp
          | true =>
            have h1 : (xh p 161).val = 51 * (2:ℝ) ^ (-49:ℤ) := hx161
            rw [h1]
            refine ⟨by norm_num [zpow_neg], fun _ => ⟨nrm_of_ex (by decide), Or.inr ?_⟩⟩
            rw [h1]; norm_num [zpow_neg]
    · obtain ⟨hn10, hn154, hn161, hlt, hoff⟩ := drop2_fact hcp
      have hbe : b = bitc e.1 := by
        have := List.all_eq_true.mp hext e he
        simp only [Bool.or_eq_true, beq_iff_eq] at this
        rcases this with ((h | h) | h) | h
        · exact absurd h hn10
        · exact absurd h hn154
        · exact absurd h hn161
        · rw [hb]; unfold bitFor; rw [h]
      have hp : prod16 df b e = (if e.2 = 23040 then 51 else -51) * (if bitc e.1 then 1 else 0) := by
        unfold prod16; rw [if_neg hn10, if_neg hn154, if_neg hn161, hbe]
      refine ⟨hlt, hoff, ?_, ?_, fun c hc => ?_⟩
      · rcases hw with h | h
        · rw [h]; norm_num
        · rw [h]; norm_num
      · rw [hp]; split_ifs <;> norm_num
      · have hcv := hR.bits c (by rw [hc]; exact hcp)
        rw [hc] at hcv
        rw [hp]
        rcases hw with h | h
        · rw [h, vb23040, if_pos rfl]
          cases hbit : bitc e.1 with
          | false =>
            rw [hbit] at hcv
            have h0 : (xh p c).val = 0 := hcv
            rw [h0]; simp
          | true =>
            rw [hbit] at hcv
            have h1 : (xh p c).val = 51 * (2:ℝ) ^ (-49:ℤ) := hcv
            rw [h1]
            refine ⟨by norm_num [zpow_neg], fun _ => ⟨nrm_of_ex (by decide), Or.inr ?_⟩⟩
            rw [h1]; norm_num [zpow_neg]
        · rw [h, vb55808, if_neg (by norm_num)]
          cases hbit : bitc e.1 with
          | false =>
            rw [hbit] at hcv
            have h0 : (xh p c).val = 0 := hcv
            rw [h0]; simp
          | true =>
            rw [hbit] at hcv
            have h1 : (xh p c).val = 51 * (2:ℝ) ^ (-49:ℤ) := hcv
            rw [h1]
            refine ⟨by norm_num [zpow_neg], fun _ => ⟨nrm_of_ex (by decide), Or.inr ?_⟩⟩
            rw [h1]; norm_num [zpow_neg]
  -- the weights and products
  have hw : ∀ c : Fin 2560, (TM.Look.A10.g j c).val * (xh p c).val = (bv (restAt r.rest c.val)).val * (xh p c).val := by
    intro c
    by_cases hv : fld vq40 c.val % 32768 = 0
    · have : TM.Look.A10.g j c = bv (restAt r.rest c.val) := by
        show bentry B.g vq40 j.val c.val = _; exact bentry_off hg hv
      rw [this]
    · rw [hR.v40 c hv, mul_zero, mul_zero]
  let z : Fin 2560 → ℤ := fun c => if restAt r.rest c.val = 0 then 0 else prod16 df b (c.val, restAt r.rest c.val)
  have hzc : ∀ c, (TM.Look.A10.g j c).val * (xh p c).val = (z c : ℝ) * (2:ℝ) ^ (4:ℤ) ∧
      (z c = 0 ∨ (Nrm (TM.Look.A10.g j c) ∧ Nrm (xh p c))) := by
    intro c
    rw [hw c]
    by_cases h0 : restAt r.rest c.val = 0
    · have hz0 : z c = 0 := by simp only [z, if_pos h0]
      rw [hz0, Int.cast_zero, zero_mul, h0, bv_zero, NetSem2.val_zero16, zero_mul]
      exact ⟨rfl, Or.inl rfl⟩
    · obtain ⟨e, he, he1, he2⟩ := restAt_mem h0
      have hE := hentry e he
      have hz : z c = prod16 df b e := by
        simp only [z, if_neg h0]; rw [he2, ← he1]
      rw [hz, he2]
      refine ⟨(hE.2.2.2.2 c he1.symm).1, ?_⟩
      by_cases hp0 : prod16 df b e = 0
      · exact Or.inl hp0
      · right
        have hv : fld vq40 c.val % 32768 = 0 := by rw [← he1]; exact hE.2.1
        have : TM.Look.A10.g j c = bv e.2 := by
          show bentry B.g vq40 j.val c.val = _; rw [bentry_off hg hv, he2]
        rw [this]; exact (hE.2.2.2.2 c he1.symm).2 hp0
  have hsumz : ∑ c, z c = g16 r.rest df b := by
    have := sum_restAt (n := 2560) (fun c bits => if bits = 0 then (0:ℤ) else prod16 df b (c, bits)) (fun c => by simp)
      r.rest hnd (fun e he => (hentry e he).1)
    rw [this]
    unfold g16
    congr 1
    refine List.map_congr_left (fun e he => ?_)
    rw [if_neg (hentry e he).2.2.1]
  have hsz : ∑ c, |z c| ≤ 2 ^ 24 := by
    have := sum_restAt (n := 2560) (fun c bits => |if bits = 0 then (0:ℤ) else prod16 df b (c, bits)|) (fun c => by simp)
      r.rest hnd (fun e he => (hentry e he).1)
    have e1 : ∑ c, |z c| = ∑ c : Fin 2560,
        (fun c bits => |if bits = 0 then (0:ℤ) else prod16 df b (c, bits)|) c.val (restAt r.rest c.val) := rfl
    rw [e1, this]
    have hb' : ∀ e ∈ r.rest, |if e.2 = 0 then (0:ℤ) else prod16 df b (e.1, e.2)| ≤ 26201 := by
      intro e he; rw [if_neg (hentry e he).2.2.1]; exact (hentry e he).2.2.2.1
    have := List.sum_le_length_nsmul (r.rest.map fun e => |if e.2 = 0 then (0:ℤ) else prod16 df b (e.1, e.2)|) 26201
      (fun a ha => by obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha; exact hb' e he)
    rw [List.length_map, nsmul_eq_mul] at this
    have h4 : (r.rest.length : ℤ) * 26201 ≤ 4 * 26201 := by exact_mod_cast Nat.mul_le_mul_right 26201 hlen
    linarith
  have h := M3.lin_exact_val hK TM.Look.A10.g xh p j hsg (hgf j) hR.fin 4 (by norm_num) (by norm_num) z (fun c => (hzc c).1)
    (fun c => (hzc c).2) hsz (by rw [hsumz]; exact hg16)
  refine ⟨h.1, ?_⟩
  rw [h.2, hsumz]; push_cast; ring

end TM.Look.P10A
