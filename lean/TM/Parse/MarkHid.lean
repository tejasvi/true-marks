/-
TM.Parse.MarkHid: every hidden value of a parse layer without heads at a MARK row in integer form is the integer model's
(TM.Parse.IntModel.hidI), in the regime (`hid_model`).
-/
import TM.Parse.MarkStep

set_option maxRecDepth 100000

open scoped BigOperators
open B16 NetSem NetSem2

namespace TM.Parse

open Cert

variable {K : Kernel} {eps base : ℝ} {m0 Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}

theorem restOf_found {rows : List RowSpec} {i : Nat} {r : RowSpec} (h : rows.find? (fun r => r.i == i) = some r) :
    restOf rows i = some r.rest := by
  unfold restOf; rw [h]; rfl

theorem restOf_none {rows : List RowSpec} {i : Nat} (h : rows.find? (fun r => r.i == i) = none) : restOf rows i = none := by
  unfold restOf; rw [h]; rfl

theorem readsHead_nil {B : BlockData} (h : hcols B = []) (j : Nat) : readsHead B j = false := by
  unfold readsHead
  cases restOf B.g j with
  | none => rfl
  | some rest => simp [h]

/-- the gate of unit j: the rounding of the whole number gateI -/
theorem gate_model (hK : K.Ok3 eps base m0 Tmax Pmax Ws Ns) (heps : eps = 1 / 1000000) (hd : Sz2 Ns 2560)
    (hsg : Sh2 Ws (Fin 9728) (Fin 2560)) {B : BlockData} {vq : Nat}
    (hgf : ∀ (j : Fin 9728) (c : Fin 2560), ((layerOf B vq 2560 32 8 64 9728).g j c).fin)
    (hvanc : ∀ a ∈ anc, fld vq a % 32768 = 0) (hgok : B.g.all (fun r => gateRowOK vq r.rest) = true)
    {T : ℕ} (y : Fin T → Fin 2560 → B16) (p : Fin T) {z : Fin 2560 → ℤ} (hy : IntRow (y p) z)
    (hzv : ∀ c : Fin 2560, fld vq c.val % 32768 ≠ 0 → z c = 0) (j : Fin 9728) :
    IsRound ((gateI B (zN z) j.val : ℤ) : ℝ)
      (K.lin (layerOf B vq 2560 32 8 64 9728).g (K.norm (layerOf B vq 2560 32 8 64 9728).n2 y) p j) := by
  cases hf : B.g.find? (fun r => r.i == j.val) with
  | some rg =>
    have hok : gateRowOK vq rg.rest = true := List.all_eq_true.mp hgok rg (find_mem hf)
    have h := gate_int hK heps hd hsg hgf hvanc y p hy hzv j hf hok
    unfold gateI
    rw [restOf_found hf]
    exact h
  | none =>
    have hw : ∀ c, ((layerOf B vq 2560 32 8 64 9728).n2 c).fin ∧ ((layerOf B vq 2560 32 8 64 9728).n2 c).val = 1 :=
      fun _ => bv_one
    have h := gate_none (vq := vq) hK hsg (K.norm (layerOf B vq 2560 32 8 64 9728).n2 y) p
      (fun c => (norm_int hK heps hd hw y p hy c).1) j hf
    unfold gateI
    rw [restOf_none hf]
    exact h

/-- **every hidden value of a parse layer without heads is the integer model's**, in the regime -/
theorem hid_model (hK : K.Ok3 eps base m0 Tmax Pmax Ws Ns) (heps : eps = 1 / 1000000) (hd : Sz2 Ns 2560)
    (hsg : Sh2 Ws (Fin 9728) (Fin 2560)) {B : BlockData} {vq : Nat}
    (hgf : ∀ (j : Fin 9728) (c : Fin 2560), ((layerOf B vq 2560 32 8 64 9728).g j c).fin)
    (hvanc : ∀ a ∈ anc, fld vq a % 32768 = 0) (hgok : B.g.all (fun r => gateRowOK vq r.rest) = true)
    (hun : B.u.all noVeto = true) (hup : B.u.all upOK = true) (hnohead : hcols B = [])
    {T : ℕ} (y : Fin T → Fin 2560 → B16) (p : Fin T) {z : Fin 2560 → ℤ} (hy : IntRow (y p) z)
    (hzv : ∀ c : Fin 2560, fld vq c.val % 32768 ≠ 0 → z c = 0)
    {fired : ℕ → Bool} {z' : ℕ → ℤ} (hreg : Regime B vq (zN z) fired z') (j : Fin 9728) :
    (K.hidden (layerOf B vq 2560 32 8 64 9728) (K.norm (layerOf B vq 2560 32 8 64 9728).n2 y) p j).fin ∧
      (K.hidden (layerOf B vq 2560 32 8 64 9728) (K.norm (layerOf B vq 2560 32 8 64 9728).n2 y) p j).val =
        ((hidI B (zN z) fired j.val : ℚ) : ℝ) := by
  set A := layerOf B vq 2560 32 8 64 9728 with hA
  have hw : ∀ c, (A.n2 c).fin ∧ (A.n2 c).val = 1 := fun _ => bv_one
  set b := K.norm A.n2 y with hbdef
  have hb := fun c => norm_int hK heps hd hw y p hy c
  have hG := gate_model hK heps hd hsg hgf hvanc hgok y p hy hzv j
  set G := gateI B (zN z) j.val with hGdef
  have hrh := readsHead_nil hnohead j.val
  cases hfu : B.u.find? (fun r => r.i == j.val) with
  | none =>
    -- no up row: the up value is 0, so the hidden value is 0
    have hent : ∀ c : Fin 2560, A.u j c = 0#16 := by
      intro c; show bentry B.u vq j.val c.val = _; exact bentry_none hun hfu c.val
    have hu := lin_zero2 hK.toOk2 A.u b p j hsg (fun c => by rw [hent c]; decide) (fun c => (hb c).1)
      (fun c => by rw [hent c, val_zero16, zero_mul])
    have hs := hK.silu_bd (fun i : Fin T × Fin 9728 => K.lin A.g b i.1 i.2) (p, j) hG.fin
    have hm := hK.mul_ok (K.silu (fun i : Fin T × Fin 9728 => K.lin A.g b i.1 i.2))
      (fun i : Fin T × Fin 9728 => K.lin A.u b i.1 i.2) (p, j) hs.1 hu.1 (by
        show |(K.silu (fun i : Fin T × Fin 9728 => K.lin A.g b i.1 i.2) (p, j)).val * (K.lin A.u b p j).val| ≤ _
        rw [hu.2, mul_zero, abs_zero]; positivity)
    have hm' : IsRound ((K.silu (fun i : Fin T × Fin 9728 => K.lin A.g b i.1 i.2) (p, j)).val * (K.lin A.u b p j).val)
        (K.hidden A b p j) := hm
    rw [hu.2, mul_zero] at hm'
    refine ⟨hm'.fin, ?_⟩
    rw [hm'.zero]
    have : hidI B (zN z) fired j.val = 0 := by
      unfold hidI; rw [restOf_none hfu]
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
      have hhid : hidI B (zN z) fired j.val = if 128 ≤ G then (G : ℚ) * (valQ 14848 * xhatQ (zN z) c0) else 0 := by
        unfold hidI
        rw [hru]
        simp only [hrh, hnohead, List.contains_nil, Bool.false_eq_true, ite_false]
        rfl
      have hup := up_single (vq := vq) hK hsg hun b p z hb (fun c => hy.small c) j hfu ⟨c0, hc0⟩ hr
      have hgr := hreg.gate j.val j.isLt hrh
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
          have hc1 : c0 = 1 := by
            rcases hc01 with h | h
            · exact h
            · exact absurd (List.contains_iff_mem.mpr hca) (by rw [h]; exact Bool.false_ne_true)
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
          unfold xhatQ
          rw [if_pos hca]
          push_cast; ring
        · -- an erasure or a copy: the gate is 128, the hidden value z_c0 2^-14
          have hcopy := hreg.copy j.val j.isLt hrh (by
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
          have hbc : (b p ⟨c0, hc0⟩).val = (z ⟨c0, hc0⟩ : ℝ) * (2:ℝ) ^ (-10:ℤ) := by rw [(hb _).2, if_neg hca]
          have huv : (K.lin A.u b p j).val = (z ⟨c0, hc0⟩ : ℝ) * (2:ℝ) ^ (-21:ℤ) := by
            rw [hup.2, hbc, mul_comm ((2:ℝ) ^ (-11:ℤ)), mul_assoc, ← zpow_add₀ two_ne_zero]; norm_num
          obtain ⟨hbn, hbn1, hbn2⟩ := B16.exists_val (z ⟨c0, hc0⟩) (-14) (hy.small _) (by norm_num) (by norm_num)
          have h := hidden_of hK b p j le_rfl (by norm_num) hG hup.1 huv hbn1 (by
            rw [hbn2, mul_comm ((z ⟨c0, hc0⟩ : ℝ)), ← mul_assoc]
            push_cast
            rw [show (2:ℝ) ^ (-14:ℤ) = 128 * (2:ℝ) ^ (-21:ℤ) by
              rw [show (128:ℝ) = (2:ℝ) ^ (7:ℤ) by norm_num, ← zpow_add₀ two_ne_zero]; norm_num]
            ring) (by
            have hz := hy.small ⟨c0, hc0⟩
            have hz' : |(z ⟨c0, hc0⟩ : ℝ)| ≤ 256 := by exact_mod_cast hz
            have h2 : (0:ℝ) < (2:ℝ) ^ (-21:ℤ) := by positivity
            have h3 : (2:ℝ) ^ (-21:ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
            simp only [Int.cast_one, mul_one]
            rw [abs_mul, abs_mul, abs_of_pos h2]
            norm_num
            nlinarith [abs_nonneg (z ⟨c0, hc0⟩ : ℝ)])
          refine ⟨h.1, ?_⟩
          rw [h.2, hbn2]
          unfold xhatQ
          rw [if_neg hca, zN]
          rw [dif_pos hc0]
          push_cast
          rw [show (2:ℝ) ^ (-14:ℤ) = 1 / 16384 by norm_num]
          ring
    | [], hok2 => simp at hok2
    | _ :: _ :: _, hok2 => simp at hok2

end TM.Parse
