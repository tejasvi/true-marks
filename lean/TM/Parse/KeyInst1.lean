/-
TM.Parse.KeyInst1: the keys of layer 1 (TM.Parse.Lay1.A): at every ordinary row (the veto condition with margin Kv >= 456) and at
a MARK's input row (1 at the 10 anchors, +0 elsewhere), every key entry of every group is exactly -1 after QK-norm (R1.Keys4A with
the layer facts of TM.Parse.Lay1), as R1.KeyInst4B does for the joint paper's read layer.
-/
import TM.Parse.Lay1
import R1.Keys4A

set_option maxRecDepth 100000

open scoped BigOperators
open B16 NetSem

namespace TM.Parse.KeyInst1

open NetSem NetSem2 NetSem2.M3 Cert M6att R1 TM.Parse.Lay1 Models.Qwen3_4B

theorem chk_vsum : decide (vSum vq 12 ≤ 2 ^ 24) = true := by decide +kernel

theorem V0 : ∑ c : Fin 2560, |vecV vq 2560 c| ≤ 2 ^ 24 := by
  have h := sum_abs_vInt_le vq 12 2560 (by norm_num)
  have h2 : (vSum vq 12 : ℝ) ≤ 2 ^ 24 := by exact_mod_cast (of_decide_eq_true chk_vsum)
  have e : ∀ c : Fin 2560, vecV vq 2560 c = (vInt vq c : ℝ) := fun c => by unfold vecV; rw [vdec_eq_vInt]
  simp only [e]; linarith

/-- the 10 anchor columns of a MARK's input row -/
def ancF : Finset (Fin 2560) := {1, 3, 6, 8, 9, 10, 11, 13, 15, 17}

theorem ancF_card : ancF.card = 10 := by decide

theorem ca1_mem : ca1 ∈ ancF := by decide

theorem chk_vanc : ∀ c ∈ ancF, fld vq c.val % 32768 = 0 := by decide +kernel

theorem iv_m8 : iv 49408 = -(2 ^ 136) := by decide

theorem bv_m8 : (bv 49408).fin ∧ (bv 49408).val = -8 := by
  refine ⟨by decide, ?_⟩
  rw [val_iv, iv_m8]
  norm_num [zpow_neg]

variable {K : Kernel} {eps base : ℝ} {Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}

/-- **every key entry of an ordinary row is exactly -1** (layer 1, every group) -/
theorem key_ord (hK : K.Ok3 eps base 64 Tmax Pmax Ws Ns) (heps0 : 0 < eps) (heps1 : eps ≤ 1 / 10 ^ 5) (hE : K.EqRowsW Ws Tmax)
    (hd : Sz2 Ns 2560) (hm : Sz2 Ns 128) (hsk : Sh2 Ws (Fin 8 × HD 64) (Fin 2560)) {T : ℕ} (hT : T ≤ Tmax)
    (g : Fin 8) (x : Fin T → Fin 2560 → B16) (j : Fin T)
    (hxf : ∀ c, (x j c).fin ∧ |(x j c).val| ≤ 2 ^ 20) {Kv : ℝ} (hKv : 456 ≤ Kv)
    (hveto : ∑ c, vecV vq 2560 c * (x j c).val + (∑ c, |vecV vq 2560 c * (x j c).val|) / 100 ≤ -Kv * rho eps (x j))
    (f : HD 64) :
    (K.norm A.kn (fun (i : Fin 8 × Fin T) f => K.lin A.k (K.norm A.n1 x) i.2 (i.1, f)) (g, j) f).fin ∧
    (K.norm A.kn (fun (i : Fin 8 × Fin T) f => K.lin A.k (K.norm A.n1 x) i.2 (i.1, f)) (g, j) f).val = -1 :=
  key_ord4 hK heps0 heps1 hE hd hm hsk hT A A_n1 A_kn g (A_keq g) (s := (2:ℝ) ^ (-4:ℤ)) (w := -(1 / 2))
    (by positivity) (by norm_num [zpow_neg]) (by norm_num) ca1 A_kv V0 x j hxf
    (by
      have : (2:ℝ) ^ (-4:ℤ) = 1 / 16 := by norm_num [zpow_neg]
      rw [this]; norm_num; linarith)
    hveto f

/-- **every key entry of a MARK's input row is exactly -1** (layer 1, every group) -/
theorem key_mark (hK : K.Ok3 eps base 64 Tmax Pmax Ws Ns) (heps0 : 0 < eps) (heps1 : eps ≤ 1 / 10 ^ 5) (hE : K.EqRowsW Ws Tmax)
    (hd : Sz2 Ns 2560) (hm : Sz2 Ns 128) (hsk : Sh2 Ws (Fin 8 × HD 64) (Fin 2560)) {T : ℕ} (hT : T ≤ Tmax)
    (g : Fin 8) (x : Fin T → Fin 2560 → B16) (j : Fin T)
    (hx : ∀ c, x j c = if c ∈ ancF then bv 16256 else 0#16) (f : HD 64) :
    (K.norm A.kn (fun (i : Fin 8 × Fin T) f => K.lin A.k (K.norm A.n1 x) i.2 (i.1, f)) (g, j) f).fin ∧
    (K.norm A.kn (fun (i : Fin 8 × Fin T) f => K.lin A.k (K.norm A.n1 x) i.2 (i.1, f)) (g, j) f).val = -1 := by
  have hkz : ∀ c, c ∈ ancF → c ≠ ca1 → (A.k (0, (0, 0)) c).val = 0 := by
    intro c hc hne
    rw [(A_kv c).2, if_neg hne, add_zero]
    have hv : vecV vq 2560 c = 0 := by
      unfold vecV; rw [vdec_eq_vInt]
      have h0 := chk_vanc c hc
      unfold vInt; rw [h0]; simp
    rw [hv, mul_zero]
  have hk1 : (A.k (0, (0, 0)) ca1).val = -(1 / 2) := by
    rw [(A_kv ca1).2, if_pos rfl]
    have hv : vecV vq 2560 ca1 = 0 := by
      unfold vecV; rw [vdec_eq_vInt]
      have h0 := chk_vanc ca1 ca1_mem
      unfold vInt; rw [h0]; simp
    rw [hv]; ring
  obtain ⟨hbf, hbv⟩ := bv_m8
  exact key_mark4 hK heps0 heps1 hE hd hm hsk hT A A_n1 A_kn g (A_keq g) (fun c => (A_kv c).1) ancF ancF_card ca1
    ca1_mem hkz (Or.inr (by rw [hk1]; norm_num [zpow_neg])) hbf (by decide) (by decide) (by rw [hk1, hbv]; norm_num)
    (by rw [hbv]; norm_num) (by rw [hbv]; norm_num) x j hx f

end TM.Parse.KeyInst1
