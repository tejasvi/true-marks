/-
TM.Look.P10Ye6: the outputs of layer 10's MLP at a YES or GIVEN row behind a MARK (the record regime): the copy column i gets
exactly 5/4096 times the record's code in column i (`expectOut`, TM.Look.P10Ye3), every other column gets 0 (`out_yes`).
-/
import TM.Look.P10Ye5

set_option maxRecDepth 100000
set_option exponentiation.threshold 600

open scoped BigOperators
open B16 NetSem NetSem2 TM.System1

namespace TM.Look.P10A

open Cert NetSem2.M3 TM.Look.P10C Models.Qwen3_4B TM.Look.P10M

variable {K : Kernel} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ} {T : ℕ}

theorem v15104' : (bv 15104).val = 8 * (2:ℝ) ^ (-12:ℤ) := by rw [v15104]; norm_num [zpow_neg]
theorem v47872' : (bv 47872).val = -(8 * (2:ℝ) ^ (-12:ℤ)) := by rw [v47872]; norm_num [zpow_neg]

/-- every unit of a down row has an index below 200 -/
theorem dn_units : TM.Look.Data.L10.B.dn.all (fun r => r.rest.all (fun e => decide (e.1 < 200))) = true := by decide +kernel

theorem dn_row_of {c : ℕ} {r : RowSpec} (h : dRow c = some r) : r.i = c ∧ dnRowOK r = true := by
  obtain ⟨hi, hm⟩ := find_some h
  exact ⟨hi, List.all_eq_true.mp dn_ok r hm⟩

/-- **the outputs of the MLP** at a YES or GIVEN row behind a MARK -/
theorem out_yes (hK : K.Ok3 (1 / 1000000) 1000000 64 4096 4096 Ws Ns) (hsg : Sh2 Ws (Fin 9728) (Fin 2560))
    (hsd : Sh2 Ws (Fin 2560) (Fin 9728)) (hgf : ∀ j c, (TM.Look.A10.g j c).fin)
    (hgb : ∀ j, ∑ c, |(TM.Look.A10.g j c).val| ≤ 2 ^ 83) (hub : ∀ j, ∑ c, |(TM.Look.A10.u j c).val| ≤ 2 ^ 83)
    (huf : ∀ j c, (TM.Look.A10.u j c).fin) (hdf : ∀ c j, (TM.Look.A10.dn c j).fin)
    (xh : Fin T → Fin 2560 → B16) (p : Fin T) {df : Bool} {bitc : ℕ → Bool} (hR : RecRegime (xh p) df bitc) (c : Fin 2560) :
    (K.lin TM.Look.A10.dn (K.hidden TM.Look.A10 xh) p c).fin ∧
    (∀ i < 60, c.val = Q4.colCopy.getD i 0 → (K.lin TM.Look.A10.dn (K.hidden TM.Look.A10 xh) p c).val =
      ((5 * expectOut i df (if i < 2 then false else bitc c.val) : ℤ) : ℝ) * (2:ℝ) ^ (-12:ℤ)) ∧
    (c.val ∉ Q4.colCopy → (K.lin TM.Look.A10.dn (K.hidden TM.Look.A10 xh) p c).val = 0) := by
  set hid := K.hidden TM.Look.A10 xh with hhid
  have hH := fun j => hid_yes hK hsg hgf hgb hub huf xh p hR j
  have hidf : ∀ j, (hid p j).fin := fun j => (hH j).1
  -- every entry of a down row whose unit is no record unit contributes 0
  have hzero_nonrec : ∀ j : Fin 9728, recUnit j.val = false → (hid p j).val = 0 := fun j h => (hH j).2.2 h
  by_cases hcc : c.val ∈ Q4.colCopy
  · obtain ⟨k, hk, hke⟩ := index_of_mem hcc
    have hk60 : k < 60 := by have := chk_o.2.2; omega
    have hce : c.val ∈ erCols := copy_erCols hcc
    obtain ⟨r, hr⟩ : ∃ r, dRow c.val = some r := Option.isSome_iff_exists.mp (List.all_eq_true.mp dn_all c.val hce)
    obtain ⟨hri, hok⟩ := dn_row_of hr
    unfold dnRowOK at hok
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨hv, _⟩, hnd⟩, _⟩, hall⟩ := hok
    have hrec := all_range dn_rec_ok k hk60
    unfold dnRecOK at hrec
    rw [hke, hr] at hrec
    simp only [Bool.and_eq_true] at hrec
    obtain ⟨hrecE, hrecC⟩ := hrec
    set bi : Bool := if k < 2 then false else bitc c.val with hbi
    -- the case (df, bi) lies in cases3
    have hcase : (df, bi) ∈ cases3 := by
      unfold cases3
      by_cases hk2 : k < 2
      · rw [hbi, if_pos hk2]; cases df <;> simp
      · rw [hbi, if_neg hk2]
        have hdrop : c.val ∈ Q4.colCopy.drop 2 := by
          rw [← hke]
          have hl : Q4.colCopy.length = 60 := chk_o.2.2
          rw [List.getD_eq_getElem _ _ (by omega)]
          rw [List.mem_iff_getElem]
          exact ⟨k - 2, by simp; omega, by simp; congr 1; omega⟩
        cases hdf' : df
        · rw [hR.nodf hdf' c.val hdrop]; simp
        · cases bitc c.val <;> simp
    -- the hidden value of a record writer
    have hwr : ∀ e ∈ r.rest, recUnit e.1 = true → ∀ j : Fin 9728, j.val = e.1 →
        (hid p j).val = if fires e.1 df bi then 5 / 8 else 0 := by
      intro e he hre j hj
      have h1 := List.all_eq_true.mp hrecE e he
      simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, beq_iff_eq] at h1
      rcases h1 with h | ⟨_, h2⟩
      · rw [hre] at h; exact absurd h (by simp)
      · cases hg : gRow e.1 with
        | none => rw [hg] at h2; exact absurd h2 (by simp)
        | some g =>
          rw [hg] at h2
          simp only at h2
          have hbf : bitFor bitc g.rest = bi := by
            unfold bitFor
            by_cases hk0 : k = 0
            · rw [if_pos hk0] at h2; rw [eq_of_beq h2, hbi, if_pos (by omega)]
            · rw [if_neg hk0] at h2
              have h2e := eq_of_beq h2
              rw [h2e]
              by_cases hk1 : k = 1
              · exfalso
                obtain ⟨e', _, he1, _, _, h161⟩ := extraCol_mem h2e
                apply h161
                rw [← hke, hk1]; decide
              · rw [hbi, if_neg (by omega)]
          rw [(hH j).2.1 g (by rw [hj]; exact hg) (by rw [hj]; exact hre)]
          unfold fires; rw [hg, hbf]
          simp only [beq_iff_eq]
    -- the products
    have hw : ∀ j : Fin 9728, TM.Look.A10.dn c j = bv (restAt r.rest j.val) := by
      intro j; show bentry B.dn vq40 c.val j.val = _; exact bentry_nv hr hv
    let z : Fin 9728 → ℤ := fun j => if restAt r.rest j.val = 0 then 0 else
      (if recUnit j.val then (if restAt r.rest j.val = 15104 then 5 else -5) * (if fires j.val df bi then 1 else 0) else 0)
    have hzc : ∀ j, (TM.Look.A10.dn c j).val * (hid p j).val = (z j : ℝ) * (2:ℝ) ^ (-12:ℤ) ∧
        (z j = 0 ∨ (Nrm (TM.Look.A10.dn c j) ∧ Nrm (hid p j))) := by
      intro j
      rw [hw j]
      by_cases h0 : restAt r.rest j.val = 0
      · have hz0 : z j = 0 := by simp only [z, if_pos h0]
        rw [hz0, h0, bv_zero, val_zero16, zero_mul, Int.cast_zero, zero_mul]
        exact ⟨rfl, Or.inl rfl⟩
      · obtain ⟨e, he, he1, he2⟩ := restAt_mem h0
        have hent := List.all_eq_true.mp hall e he
        simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at hent
        by_cases hre : recUnit j.val
        · have hre' : recUnit e.1 = true := by rw [he1]; exact hre
          have hhv := hwr e he hre' j he1.symm
          rw [he1] at hhv
          have hw2 : e.2 = 15104 ∨ e.2 = 47872 := by
            rcases hent with h | ⟨h, _⟩
            · exfalso
              have := (hH j).2.1
              -- a record unit's entry has bits +-2^-9, never -1
              have hchk := List.all_eq_true.mp hrecE e he
              simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, beq_iff_eq] at hchk
              rcases hchk with h' | ⟨h' | h', _⟩
              · rw [hre'] at h'; exact absurd h' (by simp)
              · rw [h] at h'; exact absurd h' (by norm_num)
              · rw [h] at h'; exact absurd h' (by norm_num)
            · exact h
          have hz : z j = (if e.2 = 15104 then 5 else -5) * (if fires j.val df bi then 1 else 0) := by
            simp only [z, if_neg h0, if_pos hre]; rw [he2]
          rw [hz, he2]
          by_cases hfire : fires j.val df bi = true
          · have hh : (hid p j).val = 5 / 8 := by rw [hhv, if_pos hfire]
            rw [hh, if_pos hfire]
            rcases hw2 with h15 | h47
            · rw [h15, v15104', if_pos rfl]
              refine ⟨by push_cast; norm_num [zpow_neg], Or.inr ⟨nrm_of_ex (by decide), Or.inr ?_⟩⟩
              rw [hh]; norm_num [zpow_neg]
            · rw [h47, v47872', if_neg (by norm_num)]
              refine ⟨by push_cast; norm_num [zpow_neg], Or.inr ⟨nrm_of_ex (by decide), Or.inr ?_⟩⟩
              rw [hh]; norm_num [zpow_neg]
          · have hh : (hid p j).val = 0 := by rw [hhv, if_neg hfire]
            rw [hh, if_neg hfire, mul_zero, mul_zero, Int.cast_zero, zero_mul]
            exact ⟨rfl, Or.inl rfl⟩
        · have hz : z j = 0 := by simp only [z, if_neg h0, if_neg hre]
          rw [hz, hzero_nonrec j (by simpa using hre), mul_zero, Int.cast_zero, zero_mul]
          exact ⟨rfl, Or.inl rfl⟩
    have hsumz : ∑ j, z j = 5 * outSum r.rest df bi := by
      have hlt : ∀ e ∈ r.rest, e.1 < 9728 := by
        intro e he
        have h1 := List.all_eq_true.mp dn_units r (find_some hr).2
        have h2 := List.all_eq_true.mp h1 e he
        simp only [decide_eq_true_eq] at h2
        omega
      have := sum_restAt (n := 9728) (fun j bits => if bits = 0 then (0:ℤ) else
        (if recUnit j then (if bits = 15104 then 5 else -5) * (if fires j df bi then 1 else 0) else 0)) (fun j => by simp) r.rest hnd hlt
      have e1 : ∑ j, z j = ∑ j : Fin 9728, (fun j bits => if bits = 0 then (0:ℤ) else
          (if recUnit j then (if bits = 15104 then 5 else -5) * (if fires j df bi then 1 else 0) else 0)) j.val (restAt r.rest j.val) := rfl
      rw [e1, this]
      unfold outSum
      rw [← List.sum_map_mul_left]
      congr 1
      refine List.map_congr_left (fun e he => ?_)
      have hne : e.2 ≠ 0 := by
        have hent := List.all_eq_true.mp hall e he
        simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at hent
        rcases hent with h | ⟨h | h, _⟩ <;> rw [h] <;> norm_num
      rw [if_neg hne]
      split_ifs <;> ring
    have hexp : outSum r.rest df bi = expectOut k df bi := by
      have := List.all_eq_true.mp hrecC _ hcase
      simpa using this
    have hsz : ∑ j, |z j| ≤ 2 ^ 24 := by
      have hzb : ∀ j, |z j| ≤ 5 := by
        intro j; simp only [z]; split_ifs <;> simp
      have hcount : ∑ j, |z j| ≤ ∑ _j : Fin 9728, (5:ℤ) := Finset.sum_le_sum fun j _ => hzb j
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hcount
      push_cast at hcount
      linarith
    have hrep : |∑ j, z j| ≤ 256 := by
      rw [hsumz, hexp]
      unfold expectOut
      split_ifs <;> simp
    have h := M3.lin_exact_val hK TM.Look.A10.dn hid p c hsd (hdf c) hidf (-12) (by norm_num) (by norm_num) z
      (fun j => (hzc j).1) (fun j => (hzc j).2) hsz hrep
    refine ⟨h.1, fun i hi hci => ?_, fun h' => absurd hcc h'⟩
    have hik : i = k := by
      have hnd' : Q4.colCopy.Nodup := by decide
      have hl : Q4.colCopy.length = 60 := chk_o.2.2
      rw [List.getD_eq_getElem _ _ (by omega)] at hci hke
      exact (List.Nodup.getElem_inj_iff hnd').mp (by rw [← hci, hke])
    subst hik
    rw [h.2, hsumz, hexp]
  · -- no copy column: every product is 0
    have hall0 : ∀ j, (TM.Look.A10.dn c j).val * (hid p j).val = 0 := by
      intro j
      cases hdr : dRow c.val with
      | none =>
        have : TM.Look.A10.dn c j = 0#16 := by show bentry B.dn vq40 c.val j.val = _; exact bentry_missing hdr
        rw [this, val_zero16, zero_mul]
      | some r =>
        obtain ⟨hri, hok⟩ := dn_row_of hdr
        unfold dnRowOK at hok
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
        have hpay : c.val ∈ payloadCols := by
          have h1 := hok.1.1.1.2
          rw [hri] at h1
          unfold erCols at h1
          rcases List.mem_append.mp h1 with h | h
          · exact absurd h hcc
          · exact h
        have hnr := List.all_eq_true.mp dn_short.2 c.val hpay
        rw [hdr] at hnr
        simp only at hnr
        have hw : TM.Look.A10.dn c j = bv (restAt r.rest j.val) := by
          show bentry B.dn vq40 c.val j.val = _; exact bentry_nv hdr hok.1.1.1.1
        rw [hw]
        by_cases h0 : restAt r.rest j.val = 0
        · rw [h0, bv_zero, val_zero16, zero_mul]
        · obtain ⟨e, he, he1, _⟩ := restAt_mem h0
          have := List.all_eq_true.mp hnr e he
          simp only [Bool.not_eq_true'] at this
          rw [hzero_nonrec j (by rw [← he1]; exact this), mul_zero]
    obtain ⟨t, ht, hrd⟩ := hK.lin_ok TM.Look.A10.dn hid p c hsd (hdf c) hidf
      (by simp only [hall0, abs_zero, Finset.sum_const_zero]; positivity)
    rw [ht.zero hall0] at hrd
    exact ⟨hrd.1, fun i hi hci => absurd (by rw [hci]; exact getD_mem_of_lt (by have := chk_o.2.2; omega)) hcc,
      fun _ => hrd.zero⟩

end TM.Look.P10A
