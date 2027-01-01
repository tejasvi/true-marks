/-
TM.Parse.Slot.Keys: the keys of the slot layers 8 and 9 (TM.Parse.Data.L08, L09), as TM.Parse.Lay1 / KeyInst1 do for layer 1.
* `KeyData`: the kernel checks of a slot layer's key rows (groups 0 and 1, rows 0..255: 2^-4 v + (-1/2 at the anchor column 1))
  and of kn = 1; `keyData8`, `keyData9`.
* `key_ordS`: at every ordinary row (the veto margin Kv >= 456) every key entry of groups 0 and 1 is exactly -1 (R1.key_ord4).
* `key_markS`: at a MARK row in integer form whose codes are 0 on the veto's support, every key entry of groups 0 and 1 is
  exactly -1: the normalised row is 16 at the anchors and z_c 2^-10 elsewhere (MarkInt.norm_int), the key row meets it only at
  anchor 1 (-1/2 * 16 = -8, one product: R1.raw_key_one4), and the equal rows normalise to -1 (R1.key_eq4).
The head of slot s reads group (s - base) / 4, which is 0 or 1 for the seven heads of a slot layer.
-/
import TM.Parse.KeyInst1
import TM.Parse.MarkChain
import TM.Parse.Data.L08
import TM.Parse.Data.L09

set_option maxRecDepth 100000

open scoped BigOperators
open B16 NetSem

namespace TM.Parse.Slot

open NetSem NetSem2 NetSem2.M3 Cert M6att R1 Models.Qwen3_4B

variable {K : Kernel} {eps base : ℝ} {Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}

/-- a slot layer as a layer of the 4B shapes -/
abbrev AL (B : BlockData) : Layer 2560 32 8 64 9728 := layerOf B vq 2560 32 8 64 9728

/-- **the key-row checks of a slot layer**: rows 0..255 (groups 0 and 1) are 2^-4 v with -1/2 at column 1; kn = 1 -/
structure KeyData (B : BlockData) : Prop where
  krows : B.k.all (fun r => r.vexp == some (-4) && r.rest == [(1, 48896)]) = true
  kidx : (List.range 256).all (fun i => (B.k.find? (fun r => r.i == i)).isSome) = true
  kn : (List.range 128).all (fun i => B.kn.getD i 0 == 16256) = true

theorem keyData8 : KeyData Data.L08.B := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem keyData9 : KeyData Data.L09.B := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem flatQ_lt256 (g : Fin 8) (hg : g.val < 2) (f : HD 64) : flatQ (g, f) < 256 := by
  show g.val * (2 * 64) + f.1.val * 64 + f.2.val < 256
  have := f.1.isLt; have := f.2.isLt; omega

theorem AL_n1 (B : BlockData) (c : Fin 2560) : (AL B).n1 c = bv 16256 := rfl

theorem AL_kn {B : BlockData} (hD : KeyData B) (f : HD 64) : (AL B).kn f = bv 16256 := by
  show bv (B.kn.getD (flatF f) 0) = bv 16256
  have h := all_range hD.kn (flatF f) (flatF_lt f)
  simp only [beq_iff_eq] at h
  rw [h]

/-- **every key row of groups 0 and 1 equals the first** -/
theorem AL_keq {B : BlockData} (hD : KeyData B) (g : Fin 8) (hg : g.val < 2) (f : HD 64) (c : Fin 2560) :
    (AL B).k (g, f) c = (AL B).k (0, (0, 0)) c := by
  show bentry B.k vq (flatQ (g, f)) c = bentry B.k vq (flatQ ((0 : Fin 8), ((0 : Fin 2), (0 : Fin 64)))) c
  have h0 : flatQ ((0 : Fin 8), ((0 : Fin 2), (0 : Fin 64))) = 0 := rfl
  rw [h0]
  exact (key_rows4 hD.krows hD.kidx Lay1.chk_kenc Lay1.chk_v1 (flatQ (g, f)) (flatQ_lt256 g hg f) (by norm_num) c).1

/-- **the key row**: 2^-4 v_c, and -1/2 at the anchor column 1 -/
theorem AL_kv {B : BlockData} (hD : KeyData B) (c : Fin 2560) : ((AL B).k (0, (0, 0)) c).fin ∧
    ((AL B).k (0, (0, 0)) c).val = (2:ℝ) ^ (-4:ℤ) * vecV vq 2560 c + (if c = Lay1.ca1 then -(1 / 2) else 0) := by
  show (bentry B.k vq (flatQ ((0 : Fin 8), ((0 : Fin 2), (0 : Fin 64)))) c).fin ∧
    (bentry B.k vq (flatQ ((0 : Fin 8), ((0 : Fin 2), (0 : Fin 64)))) c).val = _
  have h0 : flatQ ((0 : Fin 8), ((0 : Fin 2), (0 : Fin 64))) = 0 := rfl
  rw [h0]
  obtain ⟨-, h1, h2⟩ := key_rows4 hD.krows hD.kidx Lay1.chk_kenc Lay1.chk_v1 0 (by norm_num) (by norm_num) c
  refine ⟨h1, ?_⟩
  rw [h2]
  have e : (c = Lay1.ca1) ↔ c.val = 1 := by simp [Lay1.ca1, Fin.ext_iff]
  by_cases hc : c.val = 1
  · rw [if_pos hc, if_pos (e.mpr hc)]
  · rw [if_neg hc, if_neg (fun h => hc (e.mp h))]

/-- **every key entry of groups 0 and 1 at an ordinary row is exactly -1** (the veto margin Kv >= 456) -/
theorem key_ordS (hK : K.Ok3 eps base 64 Tmax Pmax Ws Ns) (heps0 : 0 < eps) (heps1 : eps ≤ 1 / 10 ^ 5) (hE : K.EqRowsW Ws Tmax)
    (hd : Sz2 Ns 2560) (hm : Sz2 Ns 128) (hsk : Sh2 Ws (Fin 8 × HD 64) (Fin 2560)) {T : ℕ} (hT : T ≤ Tmax)
    {B : BlockData} (hD : KeyData B) (g : Fin 8) (hg : g.val < 2) (x : Fin T → Fin 2560 → B16) (j : Fin T)
    (hxf : ∀ c, (x j c).fin ∧ |(x j c).val| ≤ 2 ^ 20) {Kv : ℝ} (hKv : 456 ≤ Kv)
    (hveto : ∑ c, vecV vq 2560 c * (x j c).val + (∑ c, |vecV vq 2560 c * (x j c).val|) / 100 ≤ -Kv * rho eps (x j))
    (f : HD 64) :
    (K.norm (AL B).kn (fun (i : Fin 8 × Fin T) f => K.lin (AL B).k (K.norm (AL B).n1 x) i.2 (i.1, f)) (g, j) f).fin ∧
    (K.norm (AL B).kn (fun (i : Fin 8 × Fin T) f => K.lin (AL B).k (K.norm (AL B).n1 x) i.2 (i.1, f)) (g, j) f).val = -1 :=
  key_ord4 hK heps0 heps1 hE hd hm hsk hT (AL B) (AL_n1 B) (AL_kn hD) g (AL_keq hD g hg) (s := (2:ℝ) ^ (-4:ℤ))
    (w := -(1 / 2)) (by positivity) (by norm_num [zpow_neg]) (by norm_num) Lay1.ca1 (AL_kv hD) KeyInst1.V0 x j hxf
    (by
      have : (2:ℝ) ^ (-4:ℤ) = 1 / 16 := by norm_num [zpow_neg]
      rw [this]; norm_num; linarith)
    hveto f

/-- **every key entry of groups 0 and 1 at a MARK row in integer form is exactly -1** (codes 0 on the veto's support) -/
theorem key_markS (hK : K.Ok3 eps base 64 Tmax Pmax Ws Ns) (heps : eps = 1 / 1000000) (hE : K.EqRowsW Ws Tmax)
    (hd : Sz2 Ns 2560) (hm : Sz2 Ns 128) (hsk : Sh2 Ws (Fin 8 × HD 64) (Fin 2560)) {T : ℕ} (hT : T ≤ Tmax)
    {B : BlockData} (hD : KeyData B) (g : Fin 8) (hg : g.val < 2) (x : Fin T → Fin 2560 → B16) (j : Fin T)
    {z : Fin 2560 → ℤ} (hx : IntRow (x j) z) (hzv : ∀ c : Fin 2560, fld vq c.val % 32768 ≠ 0 → z c = 0) (f : HD 64) :
    (K.norm (AL B).kn (fun (i : Fin 8 × Fin T) f => K.lin (AL B).k (K.norm (AL B).n1 x) i.2 (i.1, f)) (g, j) f).fin ∧
    (K.norm (AL B).kn (fun (i : Fin 8 × Fin T) f => K.lin (AL B).k (K.norm (AL B).n1 x) i.2 (i.1, f)) (g, j) f).val = -1 := by
  have heps0 : 0 < eps := by rw [heps]; norm_num
  have heps1 : eps ≤ 1 / 10 ^ 5 := by rw [heps]; norm_num
  have hw : ∀ c, ((AL B).n1 c).fin ∧ ((AL B).n1 c).val = 1 := fun _ => bv_one
  set a := K.norm (AL B).n1 x with ha
  have hnorm := fun c => norm_int hK heps hd hw x j hx c
  have haf : ∀ c, (a j c).fin := fun c => (hnorm c).1
  have ha1 : (a j Lay1.ca1).val = 16 := by
    rw [(hnorm Lay1.ca1).2, if_pos (by decide)]
  have hv0 : ∀ c : Fin 2560, fld vq c.val % 32768 = 0 → vecV vq 2560 c = 0 := by
    intro c hc
    unfold vecV; rw [vdec_eq_vInt]
    unfold vInt; rw [hc]; simp
  have hz : ∀ c, c ≠ Lay1.ca1 → ((AL B).k (0, (0, 0)) c).val * (a j c).val = 0 := by
    intro c hc
    rw [(AL_kv hD c).2, if_neg hc, add_zero]
    by_cases hf0 : fld vq c.val % 32768 = 0
    · rw [hv0 c hf0, mul_zero, zero_mul]
    · have hzc := hzv c hf0
      have hca : c.val ∉ anc := fun hm => hf0 (TM.Parse.vq_anc c.val hm)
      rw [(hnorm c).2, if_neg hca, hzc]
      simp
  have hprod : ((AL B).k (0, (0, 0)) Lay1.ca1).val * (a j Lay1.ca1).val = (bv 49408).val := by
    rw [(AL_kv hD Lay1.ca1).2, if_pos rfl, ha1, KeyInst1.bv_m8.2]
    have hv := hv0 Lay1.ca1 Lay1.chk_v1
    rw [hv]; norm_num
  have hkn0 : Nrm ((AL B).k (0, (0, 0)) Lay1.ca1) := by
    unfold Nrm
    right
    rw [(AL_kv hD Lay1.ca1).2, if_pos rfl, hv0 Lay1.ca1 Lay1.chk_v1]
    norm_num [zpow_neg]
  have hna : Nrm (a j Lay1.ca1) := by
    unfold Nrm; right; rw [ha1]; norm_num [zpow_neg]
  obtain ⟨r1, r2⟩ := raw_key_one4 hK hsk (AL B) a j (0, (0, 0)) (fun c => (AL_kv hD c).1) haf Lay1.ca1 hz
    KeyInst1.bv_m8.1 (by decide) (by decide) hprod ⟨hkn0, hna⟩
  exact key_eq4 hK heps0 heps1 hE hm hsk hT (AL B) (AL_kn hD) g (AL_keq hD g hg) a j r1
    (by rw [r2, KeyInst1.bv_m8.2]; norm_num) (by rw [r2, KeyInst1.bv_m8.2]; norm_num) f

end TM.Parse.Slot

#print axioms TM.Parse.Slot.key_ordS
#print axioms TM.Parse.Slot.key_markS
