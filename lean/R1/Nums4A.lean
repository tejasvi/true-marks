/-
R1.Nums4A: the profile numbers HeadNums4A of a design-(A) head from paper 1's kernel-checked data
(M6att.Nums6.nums6_of: the query pairs qP, the profile run over n = 1..4095, the pair norms, Ptgt, Poth, SK) and one more integer
check at distance 0, where the rotation is the identity: sum_i qP_i.1 * 2^60 <= pHi (the dot product with the key -1 at n = 0 is
sum_i qP_i.1 / 2^kh, R1.Prof4A).  `nums4A_of`.
-/
import R1.Prof4A
import M6att.Nums6

set_option maxRecDepth 100000

open scoped BigOperators
open B16 NetSem

namespace R1

open NetSem NetSem2 NetSem2.M3 Cert M6att

set_option maxHeartbeats 4000000 in
/-- **the profile numbers of a design-(A) head** from paper 1's data and the integer check at distance 0 -/
theorem nums4A_of {qy : List ℕ} {qP : List (ℤ × ℤ)} {kh d : ℕ} {pLo pHi : ℤ} {NXr : List ℕ} {Psz AP NXs : ℤ}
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
    (hmg : Poth + SK + 2262.76 ≤ Ptgt - SK) (hm0 : 64 * (2:ℝ) ^ (-80:ℤ) + 2262.76 ≤ Ptgt - SK)
    (hAP0 : 0 ≤ AP) (heN : 0 ≤ eN)
    (hz : ((List.range 64).map (fun f => (qP.getD f (0, 0)).1)).sum * 2 ^ 60 ≤ pHi) :
    HeadNums4A (fun f => (bv (qy.getD (flatF f) 0)).val) (fun i => (NXr.getD i.val 0 : ℝ) / 2 ^ 20) d Ptgt Poth SK := by
  have N6 := nums6_of hd1 hd2 hq hlink hrun hnx hpsz hAP hNXs hqb hPt hPo hSK hsz hmg hm0
  set Qv : HD 64 → ℝ := fun f => (bv (qy.getD (flatF f) 0)).val with hQv
  have hpair1 : ∀ i : Fin 64, -(Qv (0, i) + Qv (1, i)) = ((qP.getD i.val (0, 0)).1 : ℝ) / 2 ^ kh := by
    intro i
    have hi := all_range hlink i.val i.isLt
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
    have q0 : Qv (0, i) = (bv (qy.getD i.val 0)).val := by simp only [hQv, flatF0]
    have q1 : Qv (1, i) = (bv (qy.getD (64 + i.val) 0)).val := by simp only [hQv, flatF1]
    rw [q0, q1, val_iv, val_iv]
    have h2 : (2:ℝ) ^ (-133:ℤ) * 2 ^ 133 = 1 := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]; norm_num
    have hpk : (0:ℝ) < 2 ^ kh := by positivity
    rw [eq_div_iff hpk.ne']
    have hz' : ((qP.getD i.val (0, 0)).1 : ℝ) * 2 ^ 133 = -((iv (qy.getD i.val 0) : ℝ) + iv (qy.getD (64 + i.val) 0)) * 2 ^ kh := by
      exact_mod_cast hi.1
    have : -((iv (qy.getD i.val 0) : ℝ) * (2:ℝ) ^ (-133:ℤ) + (iv (qy.getD (64 + i.val) 0) : ℝ) * (2:ℝ) ^ (-133:ℤ)) * 2 ^ kh =
        (-((iv (qy.getD i.val 0) : ℝ) + iv (qy.getD (64 + i.val) 0)) * 2 ^ kh) * (2:ℝ) ^ (-133:ℤ) := by ring
    rw [this, ← hz']
    calc ((qP.getD i.val (0, 0)).1 : ℝ) * 2 ^ 133 * (2:ℝ) ^ (-133:ℤ) = ((qP.getD i.val (0, 0)).1 : ℝ) * ((2:ℝ) ^ (-133:ℤ) * 2 ^ 133) := by ring
      _ = _ := by rw [h2, mul_one]
  have hsum : ((∑ f : Fin 64, (qP.getD f.val (0, 0)).1 : ℤ) : ℝ) * 2 ^ 60 ≤ (pHi : ℝ) := by
    rw [sum_fin_eq_range (fun f => (qP.getD f (0, 0)).1) 64]
    exact_mod_cast hz
  have h0 : -∑ i : Fin 64, (Qv (0, i) + Qv (1, i)) ≤ Poth := by
    rw [← Finset.sum_neg_distrib, Finset.sum_congr rfl fun i _ => hpair1 i, ← Finset.sum_div]
    have hpk : (0:ℝ) < 2 ^ kh := by positivity
    have e : (∑ i : Fin 64, ((qP.getD i.val (0, 0)).1 : ℝ)) = ((∑ f : Fin 64, (qP.getD f.val (0, 0)).1 : ℤ) : ℝ) := by
      push_cast; rfl
    rw [e, hPo]
    have h1 : ((∑ f : Fin 64, (qP.getD f.val (0, 0)).1 : ℤ) : ℝ) / 2 ^ kh ≤ (pHi : ℝ) / 2 ^ (kh + 60) := by
      rw [pow_add, div_le_div_iff₀ hpk (by positivity)]
      nlinarith [hsum, hpk]
    have h2 : 0 ≤ (AP : ℝ) / 2 ^ kh * eN := by
      have : (0:ℝ) ≤ AP := by exact_mod_cast hAP0
      positivity
    linarith
  exact { pk := N6.pk, po := po_of_split N6.po h0, nx0 := N6.nx0, nx := N6.nx, sk := N6.sk, sz := N6.sz, mg := N6.mg,
          qb := N6.qb }

end R1
