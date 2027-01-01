/-
Cert.BlockFinal: if the computable check `blockChkB` says yes, the block meets BlockOK relative to the table certificate's veto,
margin and thresholds.
-/
import Cert.BlockOKThm

open scoped BigOperators
open B16 NetSem NetSem2

namespace Cert

theorem pow_scale (X : Nat) (e : ℤ) (h : e = (X : ℤ) - 300) : (2:ℝ) ^ X * (2:ℝ) ^ (-300:ℤ) = (2:ℝ) ^ e := by
  rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]; congr 1; omega

theorem le_of_rowBound {R X : Nat} (hR : R ≤ 2 ^ X) {s : ℝ} (hs : s ≤ (R : ℝ) * (2:ℝ) ^ (-300:ℤ)) :
    s ≤ (2:ℝ) ^ ((X : ℤ) - 300) := by
  have : (R : ℝ) ≤ 2 ^ X := by exact_mod_cast hR
  calc s ≤ (R : ℝ) * (2:ℝ) ^ (-300:ℤ) := hs
    _ ≤ (2:ℝ) ^ X * (2:ℝ) ^ (-300:ℤ) := mul_le_mul_of_nonneg_right this (by positivity)
    _ = _ := pow_scale X _ rfl

theorem found_i {rows : List RowSpec} {i : Nat} {r : RowSpec} (h : rows.find? (fun r => r.i == i) = some r) : r.i = i := by
  have := List.find?_some h; simpa using this

theorem blockOK_of_chk {B : BlockData} {vq tq d H G m F Kn Ks K : Nat} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}
    (h : blockChkB B vq tq d Kn Ks K = true) (hK : d ≤ 2 ^ K)
    (hdpos : 0 < d) (hdsz : Sz2 Ns d) (hmsz : Sz2 Ns (2 * m)) (hhsz : 2 * m ≤ 1024)
    (hsq : Sh2 Ws (Fin H × HD m) (Fin d)) (hsk : Sh2 Ws (Fin G × HD m) (Fin d)) (hso : Sh2 Ws (Fin d) (Fin H × HD m))
    (hsg : Sh2 Ws (Fin F) (Fin d)) (hsd : Sh2 Ws (Fin d) (Fin F)) :
    BlockOK Ws Ns (layerOf B vq d H G m F) ((B.bN : ℝ) / B.bD) (vecV vq d) ((Kn : ℝ) / 2 ^ Ks) (rowE tq d) := by
  unfold blockChkB matOK at h
  simp only [Bool.and_eq_true, and_assoc] at h
  obtain ⟨hq1, hq2, hk1, hk2, hv1, hv2, ho1, ho2, hg1, hg2, hu1, hu2, hd1, hd2, hvn, hon, hun, hdn, hqb, hkb, hqn, hkn, hvb,
    hb1, hb2, hb3, hoa, hga, hua⟩ := h
  simp only [Nat.ble_eq, Nat.blt_eq] at hb1 hb2 hb3
  have hbD : (0:ℝ) < B.bD := by exact_mod_cast hb3
  have hRle : ∀ {rows : List RowSpec} {X : Nat}, rows.all (fun r => Nat.ble (rowBound rows vq K r.i) (2 ^ X)) = true →
      ∀ i, rowBound rows vq K i ≤ 2 ^ X := by
    intro rows X hh i
    have := rowBound_le (P := fun x => Nat.ble x (2 ^ X)) hh (by simp) i
    simpa using this
  have h20 : (2:ℝ) ^ ((320:ℕ) - 300 : ℤ) = 2 ^ 20 := by norm_num
  have h80 : (2:ℝ) ^ ((383:ℕ) - 300 : ℤ) = 2 ^ 83 := by norm_num
  have h14 : (2:ℝ) ^ ((314:ℕ) - 300 : ℤ) = 2 ^ 14 := by norm_num
  refine {
    dpos := hdpos, dsz := hdsz, msz := hmsz, hsz := hhsz, sq := hsq, sk := hsk, so := hso, sg := hsg, sd := hsd,
    n1 := fun _ => bv_one, n2 := fun _ => bv_one,
    q := fun i c => bentry_fin hK hq1 (flatQ i) c,
    qb := fun i => by
      have := le_of_rowBound (hRle hqb (flatQ i)) (sum_bentry_le (d := d) hK hq1 hq2 (flatQ i)); rw [h14] at this; exact this,
    k := fun i c => bentry_fin hK hk1 (flatQ i) c,
    kb := fun i => by
      have := le_of_rowBound (hRle hkb (flatQ i)) (sum_bentry_le (d := d) hK hk1 hk2 (flatQ i)); rw [h14] at this; exact this,
    qn := fun f => qn_ok hqn (flatF f),
    kn := fun f => qn_ok hkn (flatF f),
    vf := fun i c => bentry_fin hK hv1 (flatQ i) c,
    vb := fun i => ?_,
    βlo := ?_, βhi := ?_,
    o := fun c i => bentry_fin_noveto hon ho1 c (flatQ i),
    ob := fun c => ?_,
    oz := fun c => ?_,
    g := fun j c => bentry_fin hK hg1 j c,
    gb := fun j => ?_,
    u := fun j c => bentry_fin hK hu1 j c,
    ub := fun j => ?_,
    dn := fun c j => bentry_fin_noveto hdn hd1 c j,
    gate := fun j => ?_ }
  · -- value rows
    have hs := sum_bentry_le (d := d) hK hv1 hv2 (flatQ i)
    have hR := rowBound_le (P := fun x => Nat.ble (x * (2 * d) * B.bD) (B.bN * 2 ^ 300)) hvb (by simp) (flatQ i)
    simp only [Nat.ble_eq] at hR
    have hR' : ((rowBound B.v vq K (flatQ i) : ℕ) : ℝ) * (2 * d) * B.bD ≤ B.bN * 2 ^ 300 := by exact_mod_cast hR
    show (∑ c : Fin d, |(bentry B.v vq (flatQ i) c).val|) * (2 * d) ≤ (B.bN : ℝ) / B.bD
    rw [le_div_iff₀ hbD]
    have h300 : (2:ℝ) ^ (-300:ℤ) * 2 ^ 300 = 1 := by rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]; norm_num
    have hd0 : (0:ℝ) ≤ 2 * d := by positivity
    calc (∑ c : Fin d, |(bentry B.v vq (flatQ i) c).val|) * (2 * d) * B.bD
        ≤ ((rowBound B.v vq K (flatQ i) : ℝ) * (2:ℝ) ^ (-300:ℤ)) * (2 * d) * B.bD := by gcongr
      _ = (((rowBound B.v vq K (flatQ i) : ℕ) : ℝ) * (2 * d) * B.bD) * (2:ℝ) ^ (-300:ℤ) := by ring
      _ ≤ (B.bN * 2 ^ 300) * (2:ℝ) ^ (-300:ℤ) := mul_le_mul_of_nonneg_right hR' (by positivity)
      _ = B.bN := by rw [mul_assoc, mul_comm ((2:ℝ) ^ 300), h300, mul_one]
  · -- beta at least 2^-50
    have hb1' : (B.bD : ℝ) ≤ B.bN * 2 ^ 50 := by exact_mod_cast hb1
    rw [le_div_iff₀ hbD]
    have : (2:ℝ) ^ (-50:ℤ) * 2 ^ 50 = 1 := by rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]; norm_num
    nlinarith
  · -- beta at most 2^30
    have hb2' : (B.bN : ℝ) ≤ 2 ^ 30 * B.bD := by exact_mod_cast hb2
    rw [div_le_iff₀ hbD]; linarith
  · -- output rows: total size
    have hR : rowBound B.o vq K c ≤ 2 ^ 320 := hRle (X := 320) (List.all_eq_true.mpr fun r hr => by
      have := List.all_eq_true.mp hoa r hr; simp only [Bool.and_eq_true] at this; exact this.1) c
    have hs := sum_bentry_noveto (vq := vq) (K := K) (ι := Fin H × HD m) hon flatQ flatQ_inj c
    have := le_of_rowBound hR hs
    rw [h20] at this; exact this
  · -- output rows: zero or below the threshold
    have hsum := sum_bentry_noveto (vq := vq) (K := K) (ι := Fin H × HD m) hon flatQ flatQ_inj c
    cases hf : B.o.find? (fun r => r.i == (c : ℕ)) with
    | none =>
      left; intro i
      show (bentry B.o vq c (flatQ i)).val = 0
      rw [bentry_noveto hon, hf, bv_zero, NetSem2.val_zero16]
    | some r =>
      have hr := List.all_eq_true.mp hoa r (find_mem hf)
      simp only [Bool.and_eq_true] at hr
      have hri := found_i hf
      unfold ozOK at hr
      simp only [Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq] at hr
      rw [hri] at hr
      rcases hr.2 with h0 | h1
      · left; intro i
        rw [h0, Nat.cast_zero, zero_mul] at hsum
        exact zero_of_sum_le hsum i
      · right
        have hthr : |(rowE tq d c).val| = (magU (fld tq c) : ℝ) * (2:ℝ) ^ (-300:ℤ) := abs_val_bv (fld tq c)
        rw [hthr]
        have h1' : (10240 : ℝ) * B.bN * (rowBound B.o vq K c : ℕ) + 1024 * B.bD * 2 ^ 250 ≤ (magU (fld tq c) : ℕ) * B.bD := by
          exact_mod_cast h1
        set S := ∑ i, |(B16.val (bentry B.o vq c (flatQ i)))| with hS
        show 10 * ((B.bN : ℝ) / B.bD) * S + (2:ℝ) ^ (-50:ℤ) ≤ (magU (fld tq c) : ℝ) * (2:ℝ) ^ (-300:ℤ) / 1024
        have hp : (0:ℝ) < (2:ℝ) ^ (-300:ℤ) := by positivity
        have e50 : (2:ℝ) ^ (-50:ℤ) = 2 ^ 250 * (2:ℝ) ^ (-300:ℤ) := by
          rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]; norm_num
        rw [e50]
        have key : 10 * ((B.bN : ℝ) / B.bD) * S ≤ 10 * ((B.bN : ℝ) / B.bD) * ((rowBound B.o vq K c : ℝ) * (2:ℝ) ^ (-300:ℤ)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
        have hX : 10 * ((B.bN : ℝ) / B.bD) * (rowBound B.o vq K c : ℝ) + 2 ^ 250 ≤ (magU (fld tq c) : ℝ) / 1024 := by
          rw [show 10 * ((B.bN : ℝ) / B.bD) * (rowBound B.o vq K c : ℝ) = 10 * B.bN * (rowBound B.o vq K c : ℝ) / B.bD by ring]
          rw [div_add' _ _ _ hbD.ne', div_le_div_iff₀ hbD (by norm_num)]
          linarith [h1']
        calc 10 * ((B.bN : ℝ) / B.bD) * S + 2 ^ 250 * (2:ℝ) ^ (-300:ℤ)
            ≤ 10 * ((B.bN : ℝ) / B.bD) * ((rowBound B.o vq K c : ℝ) * (2:ℝ) ^ (-300:ℤ)) + 2 ^ 250 * (2:ℝ) ^ (-300:ℤ) := by linarith
          _ = (10 * ((B.bN : ℝ) / B.bD) * (rowBound B.o vq K c : ℝ) + 2 ^ 250) * (2:ℝ) ^ (-300:ℤ) := by ring
          _ ≤ ((magU (fld tq c) : ℝ) / 1024) * (2:ℝ) ^ (-300:ℤ) := mul_le_mul_of_nonneg_right hX hp.le
          _ = (magU (fld tq c) : ℝ) * (2:ℝ) ^ (-300:ℤ) / 1024 := by ring
  · -- gate rows: total size
    have hR : rowBound B.g vq K j ≤ 2 ^ 383 := hRle (X := 383) (List.all_eq_true.mpr fun r hr => by
      have := List.all_eq_true.mp hga r hr; simp only [Bool.and_eq_true] at this; exact this.1) j
    have hs := sum_bentry_le (d := d) hK hg1 hg2 j
    have := le_of_rowBound hR hs
    rw [h80] at this; exact this
  · -- up rows: total size
    have := le_of_rowBound (hRle hua j) (sum_bentry_le (d := d) hK hu1 hu2 j)
    rw [h80] at this; exact this
  · -- gate rows: zero, or the veto scaled up plus a small rest
    have hsum := sum_bentry_le (d := d) hK hg1 hg2 j
    cases hf : B.g.find? (fun r => r.i == (j : ℕ)) with
    | none =>
      left; intro c
      show (bentry B.g vq j c).val = 0
      unfold bentry entryBits; rw [hf, bv_zero, NetSem2.val_zero16]
    | some r =>
      have hr := List.all_eq_true.mp hga r (find_mem hf)
      simp only [Bool.and_eq_true] at hr
      have hri := found_i hf
      unfold gateOK at hr
      rw [hri] at hr
      simp only [Bool.or_eq_true, Nat.beq_eq] at hr
      rcases hr.2 with h0 | h1
      · left; intro c
        rw [h0, Nat.cast_zero, zero_mul] at hsum
        exact zero_of_sum_le hsum c
      · right
        cases hk : r.vexp with
        | none => rw [hk] at h1; simp at h1
        | some k =>
          rw [hk] at h1
          simp only [Nat.ble_eq] at h1
          have hkk : -300 ≤ k := by
            have := List.all_eq_true.mp hg2 r (find_mem hf); unfold vexpOK at this; rw [hk] at this; simpa using this
          refine ⟨(2:ℝ) ^ k, (restSum r.rest : ℝ) * (2:ℝ) ^ (-300:ℤ), by positivity, sum_bentry_sub_le hK hg1 hf hk, ?_⟩
          have h1' : ((200 * 2 ^ 300 + 2 * d * restSum r.rest) * 2 ^ Ks : ℝ) ≤ 2 ^ (k + 300).toNat * Kn := by
            exact_mod_cast h1
          have e : (2:ℝ) ^ k = (2:ℝ) ^ ((k + 300).toNat : ℕ) * (2:ℝ) ^ (-300:ℤ) := by
            rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]; congr 1; omega
          have hKs : (0:ℝ) < 2 ^ Ks := by positivity
          rw [e, mul_div_assoc', le_div_iff₀ hKs]
          have h300 : (2:ℝ) ^ (300:ℕ) * (2:ℝ) ^ (-300:ℤ) = 1 := by
            rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]; norm_num
          have hp : (0:ℝ) < (2:ℝ) ^ (-300:ℤ) := by positivity
          calc (200 + 2 * (d : ℝ) * ((restSum r.rest : ℝ) * (2:ℝ) ^ (-300:ℤ))) * 2 ^ Ks
              = ((200 * 2 ^ 300 + 2 * d * restSum r.rest) * 2 ^ Ks) * (2:ℝ) ^ (-300:ℤ) := by
                have e : ((200 * 2 ^ 300 + 2 * d * restSum r.rest) * 2 ^ Ks) * (2:ℝ) ^ (-300:ℤ) =
                    (200 * ((2:ℝ) ^ (300:ℕ) * (2:ℝ) ^ (-300:ℤ)) + 2 * d * ((restSum r.rest : ℝ) * (2:ℝ) ^ (-300:ℤ))) * 2 ^ Ks := by
                  ring
                rw [e, h300, mul_one]
            _ ≤ (2 ^ (k + 300).toNat * Kn) * (2:ℝ) ^ (-300:ℤ) := mul_le_mul_of_nonneg_right h1' hp.le
            _ = (2:ℝ) ^ ((k + 300).toNat : ℕ) * (2:ℝ) ^ (-300:ℤ) * Kn := by ring

end Cert
