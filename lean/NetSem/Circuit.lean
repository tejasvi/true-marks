/-
NetSem.Circuit: what the added layer computes at the marker.  All numbers are whole multiples of powers of two, so every sum is exact
in any order: the sum of the values that were read, the ramps of the hidden units, and the vector that is written.
-/
import NetSem.Copy

open scoped BigOperators
open B16

namespace NetSem

variable {K : Kernel} {eps base : ℝ} {m0 Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ} {V d H G m F T N : ℕ}

theorem two_ne : (2:ℝ) ≠ 0 := by norm_num

/-- a linear layer entry whose exact value lies very close to a whole multiple of a power of two is rounded to that multiple -/
theorem lin_snap (hK : K.Ok eps base m0 Pmax Ws Ns) {T : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] (w : ι → κ → B16) (x : Fin T → κ → B16) (p : Fin T) (i : ι)
    (hnN : Sh Ws ι κ) (hw : ∀ j, (w i j).fin) (hx : ∀ j, (x p j).fin) (z e : ℤ) (hz : |z| ≤ 256) (hz0 : z ≠ 0)
    (he : -120 ≤ e) (he' : e ≤ 90) {S : ℝ} (hS : ∑ j, (w i j).val * (x p j).val = S)
    (hA : |S - z * (2:ℝ) ^ e| + (Fintype.card κ : ℝ) / 8388608 * ∑ j, |(w i j).val * (x p j).val| + (2:ℝ) ^ (-90:ℤ) ≤ |z * (2:ℝ) ^ e| / 1024)
    (hAb : ∑ j, |(w i j).val * (x p j).val| ≤ 2 ^ 100) (hsz : ∑ j, (|(w i j).val| + |(x p j).val|) ≤ (2:ℝ) ^ (34:ℤ)) :
    (K.lin w x p i).fin ∧ (K.lin w x p i).val = z * (2:ℝ) ^ e := by
  have h120 : (2:ℝ) ^ (120:ℤ) = 2 ^ 120 := by norm_num
  obtain ⟨t, ht, hr⟩ := hK.lin_ok w x p i hnN hw hx (by rw [h120]; linarith [show (2:ℝ) ^ 100 ≤ 2 ^ 120 by norm_num])
  obtain ⟨b, hb1, hb2⟩ := exists_val z e hz (by omega) (by omega)
  have hbne : b.val ≠ 0 := by rw [hb2]; exact mul_ne_zero (by exact_mod_cast hz0) (by positivity)
  have h2 := ht.close hnN.1 (by norm_num) hsz
  rw [hS] at h2
  have h3 : (2:ℝ) ^ (34 - 125 : ℤ) ≤ (2:ℝ) ^ (-90:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  refine ⟨hr.fin, ?_⟩
  rw [hr.snap hb1 hbne ?_, hb2]
  rw [hb2]
  have := abs_sub_le t S (z * (2:ℝ) ^ e)
  linarith

/-- The conditions on the arithmetic part of the added layer.  `2^k` is the anchor after a norm, `2^eτ` the unit of the sum that attention
writes into channel `c1`, `2^eR` the unit of the gates, `2^eZ` the unit of the answer vector `U s`. -/
structure CalcSpec (A : Layer d H G m F) (c0 c1 : Fin d) (k eτ eR eU eZ : ℤ) (rd : Fin N → Fin H) (sl : Fin N → HD m)
    (act : Fin F → Prop) [DecidablePred act] (θ : Fin F → ℤ) (dz : Fin d → Fin F → ℤ) (U : ℤ → Fin d → ℤ) (lo hi : ℤ) : Prop where
  c01 : c0 ≠ c1
  k10 : k ≤ 10
  dk : (d:ℝ) = ((2:ℝ) ^ k) ^ 2
  k0 : 0 ≤ k
  o1 : ∀ j, (A.o c1 (rd j, sl j)).val = 1
  o1z : ∀ i, (∀ j, i ≠ (rd j, sl j)) → (A.o c1 i).val = 0
  oz : ∀ c, c ≠ c1 → ∀ i, (A.o c i).val = 0
  inj : Function.Injective fun j => (rd j, sl j)
  g0 : ∀ u, act u → (A.g u c0).val * (2:ℝ) ^ k = ((-(θ u) : ℤ) : ℝ) * (2:ℝ) ^ eR
  g1 : ∀ u, act u → (A.g u c1).val * (2:ℝ) ^ (eτ - 3) = (2:ℝ) ^ eR
  gz : ∀ u, ¬ act u → ∀ c, (A.g u c).val = 0
  u0 : ∀ u, act u → (A.u u c0).val * (2:ℝ) ^ k = (2:ℝ) ^ eU
  u1 : ∀ u, act u → (A.u u c1).val = 0
  dn : ∀ c u, act u → (A.dn c u).val = (dz c u : ℝ) * (2:ℝ) ^ (eZ - eR - eU)
  eτ1 : -100 ≤ eτ
  eτ2 : eτ ≤ -20
  eR1 : 7 ≤ eR
  eR2 : eR ≤ 40
  eU1 : 0 ≤ eU
  eU2 : eU ≤ 40
  eZ1 : 0 ≤ eZ
  eZ2 : eZ ≤ 80
  lo0 : 0 ≤ lo
  hi0 : hi ≤ 255
  θb : ∀ u, act u → |θ u| ≤ 256 ∧ ∀ s, lo ≤ s → s ≤ hi → |s - θ u| ≤ 256
  U_eq : ∀ s, lo ≤ s → s ≤ hi → ∀ c, ∑ u, (if act u then dz c u * max (s - θ u) 0 else 0) = U s c
  U_abs : ∀ s, lo ≤ s → s ≤ hi → ∀ c, ∑ u, |if act u then dz c u * max (s - θ u) 0 else 0| ≤ 2 ^ 24
  U_bd : ∀ s, lo ≤ s → s ≤ hi → ∀ c, |U s c| ≤ 256
  U0 : ∀ s, lo ≤ s → s ≤ hi → U s c0 = 0
  U1 : ∀ s, lo ≤ s → s ≤ hi → U s c1 = 0

/-- the attention part writes the sum of the values that were read, exactly, into channel `c1`, and nothing anywhere else -/
theorem attn_sum (hK : K.Ok eps base m0 Pmax Ws Ns) {grp : Fin H → Fin G} {A : Layer d H G m F} {E : Fin V → Fin d → B16} {M : Fin V} {β : ℝ}
    (hQ : Quiet Ws Ns grp A E M eps β) {c0 c1 : Fin d} {k eτ eR eU eZ : ℤ} {rd : Fin N → Fin H} {sl : Fin N → HD m} {act : Fin F → Prop}
    [DecidablePred act] {θ : Fin F → ℤ} {dz : Fin d → Fin F → ℤ} {U : ℤ → Fin d → ℤ} {lo hi : ℤ}
    (hC : CalcSpec A c0 c1 k eτ eR eU eZ rd sl act θ dz U lo hi) (a : Fin T → Fin d → B16) (p : Fin T)
    (hfin : ∀ h f, (K.heads grp A a h p f).fin) (v : Fin N → ℤ) (hv : ∀ j, (K.heads grp A a (rd j) p (sl j)).val = v j * (2:ℝ) ^ eτ)
    (hv0 : ∀ j, 0 ≤ v j) (hsum : ∑ j, v j ≤ 256) (c : Fin d) :
    (K.lin A.o (fun p (i : Fin H × HD m) => K.heads grp A a i.1 p i.2) p c).fin ∧
    (K.lin A.o (fun p (i : Fin H × HD m) => K.heads grp A a i.1 p i.2) p c).val = if c = c1 then ((∑ j, v j : ℤ) : ℝ) * (2:ℝ) ^ eτ else 0 := by
  have hcard := hQ.so
  split_ifs with hc
  · rw [hc]
    set z : Fin H × HD m → ℤ := fun i => ∑ j, if i = (rd j, sl j) then v j else 0 with hz
    have hz0 : ∀ i, 0 ≤ z i := fun i => Finset.sum_nonneg fun j _ => by split_ifs; exacts [hv0 j, le_rfl]
    have hzs : ∑ i, z i = ∑ j, v j := by
      rw [hz, Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => by simp
    have hza : ∑ i, |z i| = ∑ j, v j := by rw [← hzs]; exact Finset.sum_congr rfl fun i _ => abs_of_nonneg (hz0 i)
    have hpos : 0 ≤ ∑ j, v j := Finset.sum_nonneg fun j _ => hv0 j
    have := lin_int hK A.o (fun p (i : Fin H × HD m) => K.heads grp A a i.1 p i.2) p c1 hcard (fun i => hQ.o c1 i) (fun i => hfin i.1 i.2)
      eτ (by have := hC.eτ1; omega) (by have := hC.eτ2; omega) z (by
        intro i
        by_cases hi : ∃ j, i = (rd j, sl j)
        · obtain ⟨j, rfl⟩ := hi
          right
          exact ⟨nrm_int 1 0 (by norm_num) (by rw [hC.o1 j]; norm_num), nrm_int (v j) eτ (by have := hC.eτ1; omega) (hv j)⟩
        · rw [not_exists] at hi; left; rw [hC.o1z i hi, zero_mul]) (by
        intro i
        by_cases hi : ∃ j, i = (rd j, sl j)
        · obtain ⟨j, rfl⟩ := hi
          have e : z (rd j, sl j) = v j := by
            rw [hz]; simp only
            rw [Finset.sum_eq_single j (fun j' _ hne => by
              rw [ite_eq_right]; intro hh; exact hne (hC.inj hh).symm) (by simp)]
            simp
          rw [e, hC.o1 j, one_mul]; exact hv j
        · rw [not_exists] at hi
          have e : z i = 0 := by rw [hz]; exact Finset.sum_eq_zero fun j _ => by rw [ite_eq_right (hi j)]
          rw [e, hC.o1z i hi, zero_mul]; simp) (by rw [hza]; omega) (by rw [hzs, abs_of_nonneg hpos]; exact hsum)
    rw [hzs] at this
    exact this
  · exact lin_zero hK A.o _ p c hcard (fun i => hQ.o c i) (fun i => hfin i.1 i.2) (fun i => by rw [hC.oz c hc i, zero_mul])

/-- one hidden unit at the marker: the ramp `max (s - θ) 0`, exactly -/
theorem hidden_ramp (hK : K.Ok eps base m0 Pmax Ws Ns) {grp : Fin H → Fin G} {A : Layer d H G m F} {E : Fin V → Fin d → B16} {M : Fin V} {β : ℝ}
    (hQ : Quiet Ws Ns grp A E M eps β) {c0 c1 : Fin d} {k eτ eR eU eZ : ℤ} {rd : Fin N → Fin H} {sl : Fin N → HD m} {act : Fin F → Prop}
    [DecidablePred act] {θ : Fin F → ℤ} {dz : Fin d → Fin F → ℤ} {U : ℤ → Fin d → ℤ} {lo hi : ℤ}
    (hC : CalcSpec A c0 c1 k eτ eR eU eZ rd sl act θ dz U lo hi) (b : Fin T → Fin d → B16) (p : Fin T) (s : ℤ) (hs1 : lo ≤ s) (hs2 : s ≤ hi)
    (hbf : ∀ c, (b p c).fin) (hb0 : (b p c0).val = (2:ℝ) ^ k) (hb1 : (b p c1).val = (s:ℝ) * (2:ℝ) ^ (eτ - 3))
    (hbz : ∀ c, c ≠ c0 → c ≠ c1 → (b p c).val = 0) (u : Fin F) :
    (K.hidden A b p u).fin ∧ (K.hidden A b p u).val = if act u then ((max (s - θ u) 0 : ℤ) : ℝ) * (2:ℝ) ^ (eR + eU) else 0 := by
  have hcard := hQ.sg
  have h120 : (2:ℝ) ^ (120:ℤ) = 2 ^ 120 := by norm_num
  have two : ∀ (f : Fin d → ℤ), (∀ c, c ≠ c0 → c ≠ c1 → f c = 0) → ∑ c, f c = f c0 + f c1 := by
    intro f hf
    rw [← Finset.sum_subset (Finset.subset_univ {c0, c1}) (fun c _ hc => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc; exact hf c hc.1 hc.2), Finset.sum_pair hC.c01]
  by_cases ha : act u
  · rw [ite_eq_left ha]
    obtain ⟨hθ1, hθ2⟩ := hC.θb u ha
    have hsθ := hθ2 s hs1 hs2
    -- the gate
    have hg := lin_int hK A.g b p u hcard (fun c => hQ.g u c) hbf eR (by have := hC.eR1; omega) (by have := hC.eR2; omega)
      (fun c => if c = c0 then -(θ u) else if c = c1 then s else 0) (by
        intro c
        by_cases h0 : c = c0
        · right; rw [h0]
          refine ⟨nrm_int (-(θ u)) (eR - k) (by have := hC.eR1; have := hC.k10; omega) ?_, nrm_int 1 k (by have := hC.k0; omega) (by rw [hb0]; simp)⟩
          have h2 := hC.g0 u ha
          have h3 : (2:ℝ) ^ k ≠ 0 := by positivity
          rw [zpow_sub₀ two_ne, mul_div_assoc', eq_div_iff h3]; exact h2
        · by_cases h1 : c = c1
          · right; rw [h1]
            refine ⟨nrm_int 1 (eR - (eτ - 3)) (by have := hC.eR1; have := hC.eτ2; omega) ?_, nrm_int s (eτ - 3) (by have := hC.eτ1; omega) hb1⟩
            have h2 := hC.g1 u ha
            have h3 : (2:ℝ) ^ (eτ - 3) ≠ 0 := by positivity
            rw [zpow_sub₀ two_ne eR, mul_div_assoc', eq_div_iff h3, h2]; simp
          · left; rw [hbz c h0 h1, mul_zero]) (by
        intro c
        by_cases h0 : c = c0
        · rw [h0, hb0, hC.g0 u ha]; simp
        · by_cases h1 : c = c1
          · rw [h1, hb1]
            have : (A.g u c1).val * ((s:ℝ) * (2:ℝ) ^ (eτ - 3)) = s * ((A.g u c1).val * (2:ℝ) ^ (eτ - 3)) := by ring
            rw [this, hC.g1 u ha]; simp [hC.c01.symm]
          · rw [hbz c h0 h1]; simp [h0, h1])
      (by
        rw [two _ (fun c h0 h1 => by simp [h0, h1])]
        have := hC.lo0; have := hC.hi0
        simp only [ite_true, if_neg hC.c01.symm, abs_neg]
        rw [abs_of_nonneg (show 0 ≤ s by omega)]
        omega)
      (by rw [two _ (fun c h0 h1 => by simp [h0, h1])]; simp only [ite_true, if_neg hC.c01.symm]; rw [neg_add_eq_sub]; exact hsθ)
    rw [two _ (fun c h0 h1 => by simp [h0, h1])] at hg
    simp only [ite_true, if_neg hC.c01.symm] at hg
    rw [neg_add_eq_sub] at hg
    have hR : (128:ℝ) ≤ (2:ℝ) ^ eR := by
      calc (128:ℝ) = (2:ℝ) ^ (7:ℤ) := by norm_num
        _ ≤ _ := zpow_le_zpow_right₀ (by norm_num) hC.eR1
    have hR0 : (0:ℝ) < (2:ℝ) ^ eR := by positivity
    have hsl : (K.silu (fun i : Fin T × Fin F => K.lin A.g b i.1 i.2) (p, u)).fin ∧
        (K.silu (fun i : Fin T × Fin F => K.lin A.g b i.1 i.2) (p, u)).val = ((max (s - θ u) 0 : ℤ) : ℝ) * (2:ℝ) ^ eR := by
      rcases lt_trichotomy (s - θ u) 0 with hlt | heq | hgt
      · have h1 : ((s - θ u : ℤ) : ℝ) ≤ -1 := by exact_mod_cast (by omega : s - θ u ≤ -1)
        have h2 := hK.silu_neg (fun i : Fin T × Fin F => K.lin A.g b i.1 i.2) (p, u) hg.1 (by
          simp only; rw [hg.2]; nlinarith)
        exact ⟨h2.1, by rw [h2.2, max_eq_right hlt.le]; simp⟩
      · have h2 := hK.silu_zero (fun i : Fin T × Fin F => K.lin A.g b i.1 i.2) (p, u) hg.1 (by
          simp only; rw [hg.2, heq]; simp)
        exact ⟨h2.1, by rw [h2.2, heq]; simp⟩
      · have h1 : (1:ℝ) ≤ ((s - θ u : ℤ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ s - θ u)
        have h2 := hK.silu_pos (fun i : Fin T × Fin F => K.lin A.g b i.1 i.2) (p, u) hg.1 (by
          simp only; rw [hg.2]; nlinarith)
        exact ⟨h2.1, by rw [h2.2, max_eq_left hgt.le]; exact hg.2⟩
    -- the constant factor
    have hu := lin_int hK A.u b p u hcard (fun c => hQ.u u c) hbf eU (by have := hC.eU1; omega) (by have := hC.eU2; omega)
      (fun c => if c = c0 then 1 else 0) (by
        intro c
        by_cases h0 : c = c0
        · right; rw [h0]
          refine ⟨nrm_int 1 (eU - k) (by have := hC.eU1; have := hC.k10; omega) ?_, nrm_int 1 k (by have := hC.k0; omega) (by rw [hb0]; simp)⟩
          have h2 := hC.u0 u ha
          have h3 : (2:ℝ) ^ k ≠ 0 := by positivity
          rw [zpow_sub₀ two_ne, mul_div_assoc', eq_div_iff h3, h2]; simp
        · by_cases h1 : c = c1
          · left; rw [h1, hC.u1 u ha, zero_mul]
          · left; rw [hbz c h0 h1, mul_zero]) (by
        intro c
        by_cases h0 : c = c0
        · rw [h0, hb0, hC.u0 u ha]; simp
        · by_cases h1 : c = c1
          · rw [h1, hC.u1 u ha]; simp [hC.c01.symm]
          · rw [hbz c h0 h1]; simp [h0])
      (by rw [Finset.sum_eq_single c0 (fun c _ h => by simp [h]) (by simp)]; simp) (by simp)
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Int.cast_one, one_mul] at hu
    have hmx : |max (s - θ u) 0| ≤ 256 := by
      rw [abs_of_nonneg (le_max_right _ _)]; exact max_le ((le_abs_self _).trans hsθ) (by norm_num)
    have e1 : ((max (s - θ u) 0 : ℤ) : ℝ) * (2:ℝ) ^ eR * (2:ℝ) ^ eU = ((max (s - θ u) 0 : ℤ) : ℝ) * (2:ℝ) ^ (eR + eU) := by
      rw [zpow_add₀ two_ne]; ring
    have hm := hK.mul_ok (K.silu (fun i : Fin T × Fin F => K.lin A.g b i.1 i.2)) (fun i : Fin T × Fin F => K.lin A.u b i.1 i.2) (p, u)
      hsl.1 hu.1 (by
        simp only
        rw [hsl.2, hu.2, e1, abs_mul, abs_of_pos (show (0:ℝ) < (2:ℝ) ^ (eR + eU) by positivity)]
        have h1 : |((max (s - θ u) 0 : ℤ) : ℝ)| ≤ 256 := by exact_mod_cast hmx
        have h2 : (2:ℝ) ^ (eR + eU) ≤ (2:ℝ) ^ (80:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by have := hC.eR2; have := hC.eU2; omega)
        calc _ ≤ 256 * (2:ℝ) ^ (80:ℤ) := mul_le_mul h1 h2 (by positivity) (by norm_num)
          _ ≤ (2:ℝ) ^ (120:ℤ) := by norm_num)
    simp only at hm
    rw [hsl.2, hu.2, e1] at hm
    exact ⟨hm.fin, hm.of_int _ (eR + eU) hmx (by have := hC.eR1; have := hC.eU1; omega) (by have := hC.eR2; have := hC.eU2; omega) rfl⟩
  · rw [ite_eq_right ha]
    obtain ⟨h1, h2⟩ := lin_zero hK A.g b p u hcard (fun c => hQ.g u c) hbf (fun c => by rw [hC.gz u ha c, zero_mul])
    have hsl := hK.silu_zero (fun i : Fin T × Fin F => K.lin A.g b i.1 i.2) (p, u) h1 h2
    have hbb : ∀ c, |(b p c).val| ≤ 2 ^ 13 := by
      intro c
      have hd1 : (d:ℝ) ≤ 1024 := by exact_mod_cast hQ.dsz.1
      have hk1 : (1:ℝ) ≤ (2:ℝ) ^ k := one_le_zpow₀ (by norm_num) hC.k0
      have hk2 : (2:ℝ) ^ k ≤ 1024 := by have := hC.dk; nlinarith
      by_cases h0 : c = c0
      · rw [h0, hb0, abs_of_pos (by positivity)]; linarith
      · by_cases h1 : c = c1
        · rw [h1, hb1, abs_mul, abs_of_pos (show (0:ℝ) < (2:ℝ) ^ (eτ - 3) by positivity)]
          have a1 : |(s:ℝ)| ≤ 255 := by
            have := hC.lo0; have := hC.hi0
            exact_mod_cast (abs_le.mpr ⟨by omega, by omega⟩ : |s| ≤ 255)
          have a2 : (2:ℝ) ^ (eτ - 3) ≤ 1 / 2 := two_zpow_small (by have := hC.eτ2; omega)
          calc _ ≤ 255 * (1 / 2 : ℝ) := mul_le_mul a1 a2 (by positivity) (by norm_num)
            _ ≤ _ := by norm_num
        · rw [hbz c h0 h1]; norm_num
    have hUb : ∑ c, |(A.u u c).val * (b p c).val| ≤ 2 ^ 80 * 2 ^ 13 := by
      refine (sum_abs_mul_le (fun c => (A.u u c).val) (fun c => (b p c).val) hbb).trans ?_
      exact mul_le_mul_of_nonneg_right (hQ.ub u) (by positivity)
    have hu := lin_bd hK A.u b p u (fun c => hQ.u u c) hbf hUb (by norm_num) hcard (s := 100) (by norm_num) (by norm_num)
      (size_le (A.u u) (b p) hcard.1 (hQ.ub u) hbb (by norm_num) (by norm_num))
    have hm := hK.mul_ok (K.silu (fun i : Fin T × Fin F => K.lin A.g b i.1 i.2)) (fun i : Fin T × Fin F => K.lin A.u b i.1 i.2) (p, u)
      hsl.1 hu.1 (by rw [hsl.2, zero_mul, abs_zero]; positivity)
    rw [hsl.2, zero_mul] at hm
    exact ⟨hm.fin, hm.zero⟩

/-- **the written vector**: the MLP part at the marker is exactly `U s * 2^eZ` -/
theorem mlp_write (hK : K.Ok eps base m0 Pmax Ws Ns) {grp : Fin H → Fin G} {A : Layer d H G m F} {E : Fin V → Fin d → B16} {M : Fin V} {β : ℝ}
    (hQ : Quiet Ws Ns grp A E M eps β) {c0 c1 : Fin d} {k eτ eR eU eZ : ℤ} {rd : Fin N → Fin H} {sl : Fin N → HD m} {act : Fin F → Prop}
    [DecidablePred act] {θ : Fin F → ℤ} {dz : Fin d → Fin F → ℤ} {U : ℤ → Fin d → ℤ} {lo hi : ℤ}
    (hC : CalcSpec A c0 c1 k eτ eR eU eZ rd sl act θ dz U lo hi) (b : Fin T → Fin d → B16) (p : Fin T) (s : ℤ) (hs1 : lo ≤ s) (hs2 : s ≤ hi)
    (hbf : ∀ c, (b p c).fin) (hb0 : (b p c0).val = (2:ℝ) ^ k) (hb1 : (b p c1).val = (s:ℝ) * (2:ℝ) ^ (eτ - 3))
    (hbz : ∀ c, c ≠ c0 → c ≠ c1 → (b p c).val = 0) (c : Fin d) :
    (K.lin A.dn (K.hidden A b) p c).fin ∧ (K.lin A.dn (K.hidden A b) p c).val = (U s c : ℝ) * (2:ℝ) ^ eZ := by
  have hh := fun u => hidden_ramp hK hQ hC b p s hs1 hs2 hbf hb0 hb1 hbz u
  have := lin_int hK A.dn (K.hidden A b) p c hQ.sd (fun u => hQ.dn c u) (fun u => (hh u).1) eZ
    (by have := hC.eZ1; omega) (by have := hC.eZ2; omega) (fun u => if act u then dz c u * max (s - θ u) 0 else 0) (by
      intro u
      by_cases ha : act u
      · right
        refine ⟨nrm_int (dz c u) (eZ - eR - eU) (by have := hC.eZ1; have := hC.eR2; have := hC.eU2; omega) (hC.dn c u ha),
          nrm_int (max (s - θ u) 0) (eR + eU) (by have := hC.eR1; have := hC.eU1; omega) ?_⟩
        rw [(hh u).2, ite_eq_left ha]
      · left; rw [(hh u).2, ite_eq_right ha, mul_zero]) (by
      intro u
      rw [(hh u).2]
      by_cases ha : act u
      · rw [ite_eq_left ha, ite_eq_left ha, hC.dn c u ha]
        have e : (2:ℝ) ^ eZ = (2:ℝ) ^ (eZ - eR - eU) * (2:ℝ) ^ (eR + eU) := by rw [← zpow_add₀ two_ne]; congr 1; ring
        rw [e]; push_cast; ring
      · rw [ite_eq_right ha, ite_eq_right ha, mul_zero]; simp) (hC.U_abs s hs1 hs2 c) (by rw [hC.U_eq s hs1 hs2 c]; exact hC.U_bd s hs1 hs2 c)
  rw [hC.U_eq s hs1 hs2 c] at this
  exact this

end NetSem
