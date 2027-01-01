/-
M6att.Nums6: the profile numbers HeadNums6 of one head from whole-number data: the query bits qy (128) after the qn weights, the
profile pairs qP linked to them, the kernel run of the profile (no condition at n = 0), pair norms NXr / 2^20 with their check, the
sums AP (pairs), Psz (query pairs) and NXs (pair norms), and the numeric margins (`nums6_of`).
-/
import M6att.Head6

set_option maxRecDepth 100000

open scoped BigOperators
open B16 NetSem

namespace M6att

open NetSem NetSem2 NetSem2.M3 Cert

theorem sum_fin_eq_range {R : Type} [AddCommMonoid R] (F : ℕ → R) : ∀ N, ∑ i : Fin N, F i.val = ((List.range N).map F).sum
  | 0 => by simp
  | N + 1 => by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [sum_fin_eq_range F N, List.range_succ, List.map_append, List.sum_append]
    simp

theorem val_of_link {b : Nat} {z : ℤ} {kh : ℕ} (hz : iv b * 2 ^ kh = z * 2 ^ 133) : (bv b).val = (z : ℝ) / 2 ^ kh := by
  rw [val_iv]
  have hz' : (iv b : ℝ) * 2 ^ kh = (z : ℝ) * 2 ^ 133 := by exact_mod_cast hz
  have e : (2:ℝ) ^ (-133:ℤ) * 2 ^ 133 = 1 := by rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]; norm_num
  rw [eq_div_iff (by positivity)]
  calc (iv b : ℝ) * (2:ℝ) ^ (-133:ℤ) * 2 ^ kh = ((iv b : ℝ) * 2 ^ kh) * (2:ℝ) ^ (-133:ℤ) := by ring
    _ = (z : ℝ) * ((2:ℝ) ^ (-133:ℤ) * 2 ^ 133) := by rw [hz']; ring
    _ = z := by rw [e, mul_one]

theorem flatF0 (i : Fin 64) : flatF ((0 : Fin 2), i) = i.val := by simp [flatF]
theorem flatF1 (i : Fin 64) : flatF ((1 : Fin 2), i) = 64 + i.val := by simp [flatF]

set_option maxHeartbeats 2000000 in
/-- **HeadNums6 of one head from its whole-number data** -/
theorem nums6_of {qy : List ℕ} {qP : List (ℤ × ℤ)} {kh d : ℕ} {pLo pHi : ℤ} {NXr : List ℕ} {Psz AP NXs : ℤ}
    (hd1 : 1 ≤ d) (hd2 : d < 4096) (hq : qP.length = 64)
    (hlink : (List.range 64).all (fun f =>
      decide ((qP.getD f (0, 0)).1 * 2 ^ 133 = -(iv (qy.getD f 0) + iv (qy.getD (64 + f) 0)) * 2 ^ kh) &&
      decide ((qP.getD f (0, 0)).2 * 2 ^ 133 = (iv (qy.getD f 0) - iv (qy.getD (64 + f) 0)) * 2 ^ kh)) = true)
    (hrun : ∀ n < 4096, (if n = 0 then true else if n = d then decide (pLo ≤ dotL qP (RotQwen3.WL.map fun w => zpw w n))
      else decide (dotL qP (RotQwen3.WL.map fun w => zpw w n) ≤ pHi)) = true)
    (hnx : (List.range 64).all (fun i =>
      decide (iv (qy.getD i 0) ^ 2 + iv (qy.getD (64 + i) 0) ^ 2 ≤ (NXr.getD i 0 : ℤ) ^ 2 * 2 ^ 226)) = true)
    (hpsz : ((List.range 64).map (fun i => |iv (qy.getD i 0)| + |iv (qy.getD (64 + i) 0)|)).sum = Psz)
    (hAP : ((List.range 64).map (fun f => |(qP.getD f (0, 0)).1| + |(qP.getD f (0, 0)).2|)).sum = AP)
    (hNXs : ((List.range 64).map (fun i => (NXr.getD i 0 : ℤ))).sum = NXs)
    (hqb : (List.range 128).all (fun f => decide (|iv (qy.getD f 0)| ≤ 2 ^ 173)) = true)
    {Ptgt Poth SK : ℝ} (hPt : Ptgt = (pLo : ℝ) / 2 ^ (kh + 60) - (AP : ℝ) / 2 ^ kh * eN)
    (hPo : Poth = (pHi : ℝ) / 2 ^ (kh + 60) + (AP : ℝ) / 2 ^ kh * eN)
    (hSK : SK = sig * (2 * ((Psz : ℝ) * (2:ℝ) ^ (-133:ℤ))) + 64 * (2:ℝ) ^ (-80:ℤ))
    (hsz : (NXs : ℝ) / 2 ^ 20 * (99 / 70) + SK ≤ 46340)
    (hmg : Poth + SK + 2262.76 ≤ Ptgt - SK) (hm0 : 64 * (2:ℝ) ^ (-80:ℤ) + 2262.76 ≤ Ptgt - SK) :
    HeadNums6 (fun f => (bv (qy.getD (flatF f) 0)).val) (fun i => (NXr.getD i.val 0 : ℝ) / 2 ^ 20) d Ptgt Poth SK := by
  set Qv : HD 64 → ℝ := fun f => (bv (qy.getD (flatF f) 0)).val with hQv
  -- the pairs in terms of the query values
  have hpair : ∀ i : Fin 64, -(Qv (0, i) + Qv (1, i)) = ((qP.getD i.val (0, 0)).1 : ℝ) / 2 ^ kh ∧
      Qv (0, i) - Qv (1, i) = ((qP.getD i.val (0, 0)).2 : ℝ) / 2 ^ kh := by
    intro i
    have hi := all_range hlink i.val i.isLt
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
    have q0 : Qv (0, i) = (bv (qy.getD i.val 0)).val := by simp only [hQv, flatF0]
    have q1 : Qv (1, i) = (bv (qy.getD (64 + i.val) 0)).val := by simp only [hQv, flatF1]
    rw [q0, q1, val_iv, val_iv]
    have h2 : (2:ℝ) ^ (-133:ℤ) * 2 ^ 133 = 1 := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]; norm_num
    have hpk : (0:ℝ) < 2 ^ kh := by positivity
    constructor
    · rw [eq_div_iff hpk.ne']
      have hz : ((qP.getD i.val (0, 0)).1 : ℝ) * 2 ^ 133 = -((iv (qy.getD i.val 0) : ℝ) + iv (qy.getD (64 + i.val) 0)) * 2 ^ kh := by
        exact_mod_cast hi.1
      have : -((iv (qy.getD i.val 0) : ℝ) * (2:ℝ) ^ (-133:ℤ) + (iv (qy.getD (64 + i.val) 0) : ℝ) * (2:ℝ) ^ (-133:ℤ)) * 2 ^ kh =
          (-((iv (qy.getD i.val 0) : ℝ) + iv (qy.getD (64 + i.val) 0)) * 2 ^ kh) * (2:ℝ) ^ (-133:ℤ) := by ring
      rw [this, ← hz]
      calc ((qP.getD i.val (0, 0)).1 : ℝ) * 2 ^ 133 * (2:ℝ) ^ (-133:ℤ) = ((qP.getD i.val (0, 0)).1 : ℝ) * ((2:ℝ) ^ (-133:ℤ) * 2 ^ 133) := by ring
        _ = _ := by rw [h2, mul_one]
    · rw [eq_div_iff hpk.ne']
      have hz : ((qP.getD i.val (0, 0)).2 : ℝ) * 2 ^ 133 = ((iv (qy.getD i.val 0) : ℝ) - iv (qy.getD (64 + i.val) 0)) * 2 ^ kh := by
        exact_mod_cast hi.2
      have : ((iv (qy.getD i.val 0) : ℝ) * (2:ℝ) ^ (-133:ℤ) - (iv (qy.getD (64 + i.val) 0) : ℝ) * (2:ℝ) ^ (-133:ℤ)) * 2 ^ kh =
          (((iv (qy.getD i.val 0) : ℝ) - iv (qy.getD (64 + i.val) 0)) * 2 ^ kh) * (2:ℝ) ^ (-133:ℤ) := by ring
      rw [this, ← hz]
      calc ((qP.getD i.val (0, 0)).2 : ℝ) * 2 ^ 133 * (2:ℝ) ^ (-133:ℤ) = ((qP.getD i.val (0, 0)).2 : ℝ) * ((2:ℝ) ^ (-133:ℤ) * 2 ^ 133) := by ring
        _ = _ := by rw [h2, mul_one]
  -- the profile with the key -1 is prR of the pairs
  have hex : ∀ n : ℝ, exDot 1000000 Qv (fun _ => -1) n = prR (fun f => qP.getD f.val (0, 0)) kh n := by
    intro n
    rw [exDot_neg1]
    unfold prR
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(hpair i).1, (hpair i).2]
  -- the sum of the pair sizes
  have hAPr : ((∑ f : Fin 64, (|(qP.getD f.val (0, 0)).1| + |(qP.getD f.val (0, 0)).2|) : ℤ) : ℝ) = (AP : ℝ) := by
    rw [sum_fin_eq_range (fun f => |(qP.getD f (0, 0)).1| + |(qP.getD f (0, 0)).2|) 64, hAP]
  have hpb := prof_bounds (kh := kh) hq hrun
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hmg, hm0, ?_⟩
  · -- pk
    rw [hex, hPt]
    have := (hpb d hd2 (by omega)).1 rfl
    rw [hAPr] at this
    exact this
  · -- po
    intro n hn hn0 hnd
    rw [hex, hPo]
    have := (hpb n hn hn0).2 hnd
    rw [hAPr] at this
    exact this
  · intro i
    show 0 ≤ (NXr.getD i.val 0 : ℝ) / 2 ^ 20
    positivity
  · -- nx
    intro i
    have hi := all_range hnx i.val i.isLt
    simp only [decide_eq_true_eq] at hi
    have q0 : Qv (0, i) = (bv (qy.getD i.val 0)).val := by simp only [hQv, flatF0]
    have q1 : Qv (1, i) = (bv (qy.getD (64 + i.val) 0)).val := by simp only [hQv, flatF1]
    show Qv (0, i) ^ 2 + Qv (1, i) ^ 2 ≤ ((NXr.getD i.val 0 : ℝ) / 2 ^ 20) ^ 2
    rw [q0, q1, val_iv, val_iv]
    have hi' : ((iv (qy.getD i.val 0) : ℝ)) ^ 2 + ((iv (qy.getD (64 + i.val) 0) : ℝ)) ^ 2 ≤
        ((NXr.getD i.val 0 : ℕ) : ℝ) ^ 2 * 2 ^ 226 := by
      exact_mod_cast hi
    have e1 : ((iv (qy.getD i.val 0) : ℝ) * (2:ℝ) ^ (-133:ℤ)) ^ 2 + ((iv (qy.getD (64 + i.val) 0) : ℝ) * (2:ℝ) ^ (-133:ℤ)) ^ 2 =
        (((iv (qy.getD i.val 0) : ℝ)) ^ 2 + ((iv (qy.getD (64 + i.val) 0) : ℝ)) ^ 2) * ((2:ℝ) ^ (-133:ℤ)) ^ 2 := by ring
    have e3 : ((2:ℝ) ^ (-133:ℤ)) ^ 2 * 2 ^ 226 = 1 / (2 ^ 20) ^ 2 := by
      rw [← zpow_natCast (2:ℝ) 226, ← zpow_natCast ((2:ℝ) ^ (-133:ℤ)) 2, ← zpow_mul, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
      norm_num
    have e2 : ((NXr.getD i.val 0 : ℝ) / 2 ^ 20) ^ 2 = ((NXr.getD i.val 0 : ℕ) : ℝ) ^ 2 * 2 ^ 226 * ((2:ℝ) ^ (-133:ℤ)) ^ 2 := by
      rw [div_pow]
      calc ((NXr.getD i.val 0 : ℝ)) ^ 2 / (2 ^ 20) ^ 2 = ((NXr.getD i.val 0 : ℝ)) ^ 2 * (1 / (2 ^ 20) ^ 2) := by ring
        _ = _ := by rw [← e3]; ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_right hi' (by positivity)
  · -- sk
    rw [hSK]
    have hps : ∑ i : Fin 64, psz Qv i = (Psz : ℝ) * (2:ℝ) ^ (-133:ℤ) := by
      have e : ∀ i : Fin 64, psz Qv i =
          ((|iv (qy.getD i.val 0)| + |iv (qy.getD (64 + i.val) 0)| : ℤ) : ℝ) * (2:ℝ) ^ (-133:ℤ) := by
        intro i
        unfold psz
        have q0 : Qv (0, i) = (bv (qy.getD i.val 0)).val := by simp only [hQv, flatF0]
        have q1 : Qv (1, i) = (bv (qy.getD (64 + i.val) 0)).val := by simp only [hQv, flatF1]
        rw [q0, q1, val_iv, val_iv, abs_mul, abs_mul, abs_of_pos (by positivity : (0:ℝ) < (2:ℝ) ^ (-133:ℤ))]
        push_cast; ring
      rw [Finset.sum_congr rfl fun i _ => e i, ← Finset.sum_mul]
      congr 1
      rw [← hpsz]
      have := sum_fin_eq_range (fun i => |iv (qy.getD i 0)| + |iv (qy.getD (64 + i) 0)|) 64
      exact_mod_cast this
    rw [← Finset.sum_mul, hps]
    apply le_of_eq
    ring
  · -- sz
    have hnxs : ∑ i : Fin 64, (NXr.getD i.val 0 : ℝ) / 2 ^ 20 * (99 / 70) = (NXs : ℝ) / 2 ^ 20 * (99 / 70) := by
      rw [← Finset.sum_mul, ← Finset.sum_div]
      congr 2
      rw [← hNXs]
      have := sum_fin_eq_range (fun i => (NXr.getD i 0 : ℤ)) 64
      exact_mod_cast this
    show ∑ i : Fin 64, (NXr.getD i.val 0 : ℝ) / 2 ^ 20 * (99 / 70) + SK ≤ 46340
    rw [hnxs]; exact hsz
  · -- qb
    intro f
    have hf : flatF f < 128 := by unfold flatF; have := f.1.isLt; have := f.2.isLt; omega
    have h := all_range hqb (flatF f) hf
    simp only [decide_eq_true_eq] at h
    have := abs_val_of_iv h
    show |(bv (qy.getD (flatF f) 0)).val| ≤ 2 ^ 40
    calc |(bv (qy.getD (flatF f) 0)).val| ≤ (2:ℝ) ^ (((173:ℕ):ℤ) - 133) := this
      _ = 2 ^ 40 := by norm_num

end M6att
