/-
M3.HeadNumsGen: the real-number facts of one head (`HeadNums`) from whole-number data: the kernel-checked profile run of the head
(M3.Prof<h>), the link between the normed query bits and the integer query pairs (scale 2^-kh), the two designed keys, and per-pair
norm bounds nq_i / 2^20.  The constants are explicit; the margins and sizes remain as rational inequalities (norm_num per head).
-/
import M3.HeadAThm
import M3.ProfBound

open scoped BigOperators
open B16 NetSem

namespace NetSem2.M3

open Cert

/-- the query pairs of a head as one function: pairs 0..61 from qP, pair 62, pair 63 -/
def qAll (qP : List (ℤ × ℤ)) (q62 q63 : ℤ × ℤ) (i : ℕ) : ℤ × ℤ :=
  if i < 62 then qP.getD i (0, 0) else if i = 62 then q62 else q63

/-- the normed query bits are the integer pairs times 2^-kh -/
def linkQ (qb : List Nat) (qP : List (ℤ × ℤ)) (q62 q63 : ℤ × ℤ) (kh : ℕ) : Bool :=
  decide (qP.length = 64) && decide (qP.getD 62 (0, 0) = (0, 0)) && decide (qP.getD 63 (0, 0) = (0, 0)) &&
  (List.range 64).all fun i => decide (iv (qb.getD i 0) * 2 ^ kh = (qAll qP q62 q63 i).1 * 2 ^ 133) &&
    decide (iv (qb.getD (64 + i) 0) * 2 ^ kh = (qAll qP q62 q63 i).2 * 2 ^ 133)

/-- a designed key: c on the first-half entries lo..hi-1, 0 elsewhere -/
def keyChk (kb : List Nat) (lo hi : ℕ) (c : ℤ) : Bool :=
  (List.range 128).all fun fi => if lo ≤ fi ∧ fi < hi then iv (kb.getD fi 0) == c * 2 ^ 133 else iv (kb.getD fi 0) == 0

/-- per-pair norm bounds nq_i / 2^20 -/
def nqChk (nq : List Nat) (qP : List (ℤ × ℤ)) (q62 q63 : ℤ × ℤ) (kh : ℕ) : Bool :=
  (List.range 64).all fun i =>
    decide (((qAll qP q62 q63 i).1 ^ 2 + (qAll qP q62 q63 i).2 ^ 2) * 2 ^ 40 ≤ (nq.getD i 0 : ℤ) ^ 2 * 2 ^ (2 * kh))

theorem sum_getD' {α R : Type} [AddCommMonoid R] (d : α) (g : α → R) :
    ∀ (l : List α) (N : ℕ), l.length = N → ∑ i : Fin N, g (l.getD i.val d) = (l.map g).sum
  | [], N, h => by subst h; simp
  | a :: l, N, h => by
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by simp at h; omega⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ, List.map_cons, List.sum_cons]
    rw [sum_getD' d g l N' (by simpa using h)]

theorem qv_of_link {qb : List Nat} {qP : List (ℤ × ℤ)} {q62 q63 : ℤ × ℤ} {kh : ℕ} (h : linkQ qb qP q62 q63 kh = true) (i : Fin 64) :
    (bv (qb.getD (flatF ((0 : Fin 2), i)) 0)).val = ((qAll qP q62 q63 i.val).1 : ℝ) / 2 ^ kh ∧
    (bv (qb.getD (flatF ((1 : Fin 2), i)) 0)).val = ((qAll qP q62 q63 i.val).2 : ℝ) / 2 ^ kh := by
  simp only [linkQ, Bool.and_eq_true, decide_eq_true_eq] at h
  have hi := all_range h.2 i.val i.isLt
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
  have e0 : flatF ((0 : Fin 2), i) = i.val := by simp [flatF]
  have e1 : flatF ((1 : Fin 2), i) = 64 + i.val := by simp [flatF]
  have key : ∀ (b : Nat) (z : ℤ), iv b * 2 ^ kh = z * 2 ^ 133 → (bv b).val = (z : ℝ) / 2 ^ kh := by
    intro b z hz
    rw [val_iv]
    have hz' : (iv b : ℝ) * 2 ^ kh = (z : ℝ) * 2 ^ 133 := by exact_mod_cast hz
    have e : (2:ℝ) ^ (-133:ℤ) * 2 ^ 133 = 1 := by rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]; norm_num
    rw [eq_div_iff (by positivity)]
    calc (iv b : ℝ) * (2:ℝ) ^ (-133:ℤ) * 2 ^ kh = ((iv b : ℝ) * 2 ^ kh) * (2:ℝ) ^ (-133:ℤ) := by ring
      _ = (z : ℝ) * ((2:ℝ) ^ (-133:ℤ) * 2 ^ 133) := by rw [hz']; ring
      _ = z := by rw [e, mul_one]
  rw [e0, e1]
  exact ⟨key _ _ hi.1, key _ _ hi.2⟩

theorem key_of_chk {kb : List Nat} {lo hi : ℕ} {c : ℤ} (h : keyChk kb lo hi c = true) (f : HD 64) :
    (bv (kb.getD (flatF f) 0)).val = if lo ≤ flatF f ∧ flatF f < hi then (c : ℝ) else 0 := by
  have hf := all_range h (flatF f) (flatF_lt f)
  split_ifs at hf ⊢ with hc
  · simp only [beq_iff_eq] at hf
    rw [val_iv, hf]
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    have e : (2:ℝ) ^ (133:ℕ) * (2:ℝ) ^ (-133:ℤ) = 1 := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]; norm_num
    rw [mul_assoc, e, mul_one]
  · simp only [beq_iff_eq] at hf
    exact val_eq_zero_of_iv hf

/-! ### the constants of one head -/

noncomputable def cPt (pLo AP : ℤ) (kh : ℕ) : ℝ := 2256 * ((pLo : ℝ) / 2 ^ (kh + 60) - (AP : ℝ) / 2 ^ kh * eN)
noncomputable def cPo (pHi AP : ℤ) (kh : ℕ) : ℝ := 2256 * ((pHi : ℝ) / 2 ^ (kh + 60) + (AP : ℝ) / 2 ^ kh * eN)
noncomputable def cFl (fLo A62 : ℤ) (kh : ℕ) : ℝ := 14464 * ((fLo : ℝ) / 2 ^ (kh + 60) - (A62 : ℝ) / 2 ^ kh * eN)
noncomputable def cFh (fHi A62 : ℤ) (kh : ℕ) : ℝ := 14464 * ((fHi : ℝ) / 2 ^ (kh + 60) + (A62 : ℝ) / 2 ^ kh * eN)
noncomputable def cOL (oLo A63 : ℤ) (kh : ℕ) : ℝ := (oLo : ℝ) / 2 ^ (kh + 60) - (A63 : ℝ) / 2 ^ kh * eN
noncomputable def cOm (oLo AP A62 A63 : ℤ) (kh : ℕ) : ℝ := -17600 * cOL oLo A63 kh + 136 * ((AP + A62 + A63 : ℤ) : ℝ) / 2 ^ kh
noncomputable def cSP (AP : ℤ) (kh : ℕ) : ℝ := sig * (2256 * (AP : ℝ) / 2 ^ kh) + 64 * (2:ℝ) ^ (-80:ℤ)
noncomputable def cSF (A62 : ℤ) (kh : ℕ) : ℝ := sig * (14464 * (A62 : ℝ) / 2 ^ kh) + 64 * (2:ℝ) ^ (-80:ℤ)
noncomputable def cSO (AP A62 A63 : ℤ) (kh : ℕ) : ℝ :=
  sig * ((136 * ((AP + A62 + A63 : ℤ) : ℝ) + 18232 * (A63 : ℝ)) / 2 ^ kh) + 64 * (2:ℝ) ^ (-80:ℤ)

theorem sqrt128_lo : (46340:ℝ) ≤ 4096 * Real.sqrt 128 := by
  have : (11.3135:ℝ) ≤ Real.sqrt 128 := by
    calc (11.3135:ℝ) = Real.sqrt (11.3135 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt 128 := Real.sqrt_le_sqrt (by norm_num)
  linarith

theorem sqrt128_hi : 200 * Real.sqrt 128 ≤ 2262.76 := by
  have : Real.sqrt 128 ≤ 11.3138 := by
    calc Real.sqrt 128 ≤ Real.sqrt (11.3138 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
      _ = 11.3138 := Real.sqrt_sq (by norm_num)
  linarith

/-- **the real-number facts of one head** from its whole-number data -/
theorem headnums_of {qb kbP kbF : List Nat} {qP : List (ℤ × ℤ)} {q62 q63 : ℤ × ℤ} {kh d : ℕ} {pLo pHi fLo fHi oLo : ℤ}
    {nq : List Nat} {AP A62 A63 SNA : ℤ}
    (hrun : ∀ n < 4096, ((if n = d then decide (pLo ≤ dotL qP (RotQwen3.WL.map fun w => zpw w n))
        else decide (dotL qP (RotQwen3.WL.map fun w => zpw w n) ≤ pHi)) &&
      (decide (fLo ≤ dot1 q62 ((RotQwen3.WL.map fun w => zpw w n).getD 62 (0, 0))) &&
        decide (dot1 q62 ((RotQwen3.WL.map fun w => zpw w n).getD 62 (0, 0)) ≤ fHi)) &&
      decide (oLo ≤ dot1 q63 ((RotQwen3.WL.map fun w => zpw w n).getD 63 (0, 0)))) = true)
    (hlink : linkQ qb qP q62 q63 kh = true) (hkP : keyChk kbP 0 62 2256 = true) (hkF : keyChk kbF 62 63 14464 = true)
    (hnq : nqChk nq qP q62 q63 kh = true) (hnql : nq.length = 64) {N62 N63 : ℕ} (hn62 : nq.getD 62 0 = N62)
    (hn63 : nq.getD 63 0 = N63)
    (hAP : (qP.map fun a => |a.1| + |a.2|).sum = AP) (hA62 : |q62.1| + |q62.2| = A62) (hA63 : |q63.1| + |q63.2| = A63)
    {qAllL : List (ℤ × ℤ)} (hqAllL : (List.range 64).all (fun i => qAll qP q62 q63 i == qAllL.getD i (0, 0)) = true)
    (hqAllLen : qAllL.length = 64) (hAtot : (qAllL.map fun a => |a.1| + |a.2|).sum = AP + A62 + A63)
    (hSNA : (nq.map (fun n : ℕ => (n : ℤ))).sum = SNA)
    (hOL : 0 ≤ cOL oLo A63 kh)
    (zp : 2256 * (((SNA : ℝ) - N62 - N63) / 2 ^ 20) + cSP AP kh ≤ 46340)
    (zf : 14464 * ((N62 : ℝ) / 2 ^ 20) + cSF A62 kh ≤ 46340)
    (zo : 97 * ((SNA : ℝ) / 2 ^ 20) + 18206 * ((N63 : ℝ) / 2 ^ 20) + cSO AP A62 A63 kh ≤ 46340)
    (m1 : cPo pHi AP kh + cSP AP kh + 2262.76 ≤ cPt pLo AP kh - cSP AP kh)
    (m2 : cFh fHi A62 kh + cSF A62 kh + 2262.76 ≤ cPt pLo AP kh - cSP AP kh)
    (m3 : cOm oLo AP A62 A63 kh + cSO AP A62 A63 kh + 2262.76 ≤ cPt pLo AP kh - cSP AP kh)
    (m4 : cPo pHi AP kh + cSP AP kh + 2262.76 ≤ cFl fLo A62 kh - cSF A62 kh)
    (m5 : cOm oLo AP A62 A63 kh + cSO AP A62 A63 kh + 2262.76 ≤ cFl fLo A62 kh - cSF A62 kh) :
    HeadNums (fun f => (bv (qb.getD (flatF f) 0)).val) (fun f => (bv (kbP.getD (flatF f) 0)).val)
      (fun f => (bv (kbF.getD (flatF f) 0)).val) d (fun i => (nq.getD i.val 0 : ℝ) / 2 ^ 20)
      (cPt pLo AP kh) (cPo pHi AP kh) (cFl fLo A62 kh) (cFh fHi A62 kh) (cOm oLo AP A62 A63 kh)
      (cSP AP kh) (cSF A62 kh) (cSO AP A62 A63 kh) := by
  subst hn62
  subst hn63
  have hqP : qP.length = 64 := by
    simp only [linkQ, Bool.and_eq_true, decide_eq_true_eq] at hlink; exact hlink.1.1.1
  have hq62 : qP.getD 62 (0, 0) = (0, 0) := by
    simp only [linkQ, Bool.and_eq_true, decide_eq_true_eq] at hlink; exact hlink.1.1.2
  have hq63 : qP.getD 63 (0, 0) = (0, 0) := by
    simp only [linkQ, Bool.and_eq_true, decide_eq_true_eq] at hlink; exact hlink.1.2
  have hpr := prof_of_check (kh := kh) hqP hrun
  set Qv : HD 64 → ℝ := fun f => (bv (qb.getD (flatF f) 0)).val with hQv
  have hQ0 : ∀ i : Fin 64, Qv (0, i) = ((qAll qP q62 q63 i.val).1 : ℝ) / 2 ^ kh := fun i => (qv_of_link hlink i).1
  have hQ1 : ∀ i : Fin 64, Qv (1, i) = ((qAll qP q62 q63 i.val).2 : ℝ) / 2 ^ kh := fun i => (qv_of_link hlink i).2
  have hKP0 : ∀ i : Fin 64, (bv (kbP.getD (flatF ((0 : Fin 2), i)) 0)).val = if i.val < 62 then 2256 else 0 := by
    intro i; rw [key_of_chk hkP]; simp [flatF]
  have hKP1 : ∀ i : Fin 64, (bv (kbP.getD (flatF ((1 : Fin 2), i)) 0)).val = 0 := by
    intro i; rw [key_of_chk hkP]; simp [flatF]; omega
  have hKF0 : ∀ i : Fin 64, (bv (kbF.getD (flatF ((0 : Fin 2), i)) 0)).val = if i.val = 62 then 14464 else 0 := by
    intro i; rw [key_of_chk hkF]; simp only [flatF, Fin.val_zero, zero_mul, zero_add]
    by_cases h : i.val = 62
    · rw [if_pos ⟨by omega, by omega⟩, if_pos h]; norm_num
    · rw [if_neg (by omega), if_neg h]
  have hKF1 : ∀ i : Fin 64, (bv (kbF.getD (flatF ((1 : Fin 2), i)) 0)).val = 0 := by
    intro i; rw [key_of_chk hkF]; simp [flatF]; omega
  have h2k : (0:ℝ) < 2 ^ kh := by positivity
  -- the sums of the query pair sizes
  have hpszQ : ∀ i : Fin 64, psz Qv i = ((|(qAll qP q62 q63 i.val).1| + |(qAll qP q62 q63 i.val).2| : ℤ) : ℝ) / 2 ^ kh := by
    intro i; unfold psz; rw [hQ0, hQ1, abs_div, abs_div, abs_of_pos h2k]; push_cast; ring
  have hqAll_lt : ∀ i : Fin 64, i.val < 62 → qAll qP q62 q63 i.val = qP.getD i.val (0, 0) := by
    intro i hi; unfold qAll; rw [if_pos hi]
  have hsumP : ∑ i : Fin 64, (if i.val < 62 then psz Qv i else 0) = (AP : ℝ) / 2 ^ kh := by
    have : ∀ i : Fin 64, (if i.val < 62 then psz Qv i else 0) = ((|(qP.getD i.val (0, 0)).1| + |(qP.getD i.val (0, 0)).2| : ℤ) : ℝ) / 2 ^ kh := by
      intro i
      split_ifs with hi
      · rw [hpszQ, hqAll_lt i hi]
      · have : i.val = 62 ∨ i.val = 63 := by omega
        have h0 : qP.getD i.val (0, 0) = (0, 0) := by
          rcases this with h | h
          · rw [h]; exact hq62
          · rw [h]; exact hq63
        rw [h0]; simp
    rw [Finset.sum_congr rfl fun i _ => this i, ← Finset.sum_div]
    congr 1
    have hAPZ : ∑ i : Fin 64, (|(qP.getD i.val (0, 0)).1| + |(qP.getD i.val (0, 0)).2|) = AP := by
      rw [← hAP]; exact sum_getD' (0, 0) (fun a : ℤ × ℤ => |a.1| + |a.2|) qP 64 hqP
    rw [← Int.cast_sum, hAPZ]
  -- the sum of all pair sizes
  have hsumAll : ∑ i : Fin 64, psz Qv i = ((AP + A62 + A63 : ℤ) : ℝ) / 2 ^ kh := by
    have hq : ∀ i : Fin 64, qAll qP q62 q63 i.val = qAllL.getD i.val (0, 0) := by
      intro i; have := all_range hqAllL i.val i.isLt; simpa using this
    rw [Finset.sum_congr rfl fun i _ => hpszQ i, ← Finset.sum_div]
    congr 1
    have hZ : ∑ i : Fin 64, (|(qAll qP q62 q63 i.val).1| + |(qAll qP q62 q63 i.val).2|) = AP + A62 + A63 := by
      rw [← hAtot, ← sum_getD' (0, 0) (fun a : ℤ × ℤ => |a.1| + |a.2|) qAllL 64 hqAllLen]
      exact Finset.sum_congr rfl fun i _ => by rw [hq i]
    rw [← Int.cast_sum, hZ]
  have hq62e : qAll qP q62 q63 62 = q62 := by unfold qAll; simp
  have hq63e : qAll qP q62 q63 63 = q63 := by unfold qAll; simp
  have hpsz62 : psz Qv 62 = (A62 : ℝ) / 2 ^ kh := by
    rw [hpszQ]; congr 1; rw [← hA62]; push_cast; rw [show ((62 : Fin 64) : ℕ) = 62 from rfl, hq62e]
  have hpsz63 : psz Qv 63 = (A63 : ℝ) / 2 ^ kh := by
    rw [hpszQ]; congr 1; rw [← hA63]; push_cast; rw [show ((63 : Fin 64) : ℕ) = 63 from rfl, hq63e]
  -- the exact dot products with the designed keys
  have hexP : ∀ n : ℝ, exDot 1000000 Qv (fun f => (bv (kbP.getD (flatF f) 0)).val) n =
      2256 * prR (fun f => qP.getD f.val (0, 0)) kh n := by
    intro n
    unfold exDot prR thQ
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hKP0, hKP1, hQ0, hQ1]
    split_ifs with hi
    · rw [hqAll_lt i hi]; ring
    · have : i.val = 62 ∨ i.val = 63 := by omega
      have h0 : qP.getD i.val (0, 0) = (0, 0) := by
        rcases this with h | h
        · rw [h]; exact hq62
        · rw [h]; exact hq63
      rw [h0]; simp
  have hexF : ∀ n : ℝ, exDot 1000000 Qv (fun f => (bv (kbF.getD (flatF f) 0)).val) n = 14464 * pr1R q62 62 kh n := by
    intro n
    unfold exDot pr1R thQ
    rw [Finset.sum_eq_single (62 : Fin 64)]
    · simp only [hKF0, hKF1, hQ0, hQ1, show ((62 : Fin 64) : ℕ) = 62 from rfl, if_pos, hq62e]
      ring
    · intro i _ hi
      have hi' : i.val ≠ 62 := fun h => hi (Fin.ext h)
      simp only [hKF0, hKF1, if_neg hi']
      ring
    · simp
  have hAPZ : (∑ f : Fin 64, (|(qP.getD f.val (0, 0)).1| + |(qP.getD f.val (0, 0)).2|) : ℤ) = AP := by
    rw [← hAP]; exact sum_getD' (0, 0) (fun a : ℤ × ℤ => |a.1| + |a.2|) qP 64 hqP
  have hSNAr : ∑ i : Fin 64, ((nq.getD i.val 0 : ℝ) / 2 ^ 20) = (SNA : ℝ) / 2 ^ 20 := by
    rw [← Finset.sum_div]; congr 1
    have := sum_getD' 0 (fun n : ℕ => (n : ℤ)) nq 64 hnql
    rw [hSNA] at this
    rw [show (SNA : ℝ) = ((SNA : ℤ) : ℝ) from rfl, ← this]
    push_cast; rfl
  have hs128 := sqrt128_hi
  have hz128 := sqrt128_lo
  have hv62 : ∀ i : Fin 64, (i.val = 62) ↔ (i = 62) := fun i => ⟨fun h => Fin.ext h, fun h => by rw [h]; rfl⟩
  have hv63 : ∀ i : Fin 64, (i.val = 63) ↔ (i = 63) := fun i => ⟨fun h => Fin.ext h, fun h => by rw [h]; rfl⟩
  have hpszKP : ∀ i : Fin 64, psz (fun f => (bv (kbP.getD (flatF f) 0)).val) i = if i.val < 62 then 2256 else 0 := by
    intro i; unfold psz; simp only [hKP0, hKP1]; split_ifs <;> norm_num
  have hpszKF : ∀ i : Fin 64, psz (fun f => (bv (kbF.getD (flatF f) 0)).val) i = if i = 62 then 14464 else 0 := by
    intro i; unfold psz; simp only [hKF0, hKF1, hv62]; split_ifs <;> norm_num
  have hNQ0 : ∀ i : Fin 64, (0:ℝ) ≤ (nq.getD i.val 0 : ℝ) / 2 ^ 20 := fun i => by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hNQ0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- pk
    intro n hn hd
    obtain ⟨h1, -, -, -, -⟩ := hpr n hn
    have h1' := h1 hd
    rw [hAPZ] at h1'
    rw [hexP]; unfold cPt
    exact mul_le_mul_of_nonneg_left h1' (by norm_num)
  · -- po
    intro n hn hd
    obtain ⟨-, h2, -, -, -⟩ := hpr n hn
    have h2' := h2 hd
    rw [hAPZ] at h2'
    rw [hexP]; unfold cPo
    exact mul_le_mul_of_nonneg_left h2' (by norm_num)
  · -- fl
    intro n hn
    obtain ⟨-, -, h3, h4, -⟩ := hpr n hn
    rw [hA62] at h3 h4
    rw [hexF]; unfold cFl cFh
    exact ⟨mul_le_mul_of_nonneg_left h3 (by norm_num), mul_le_mul_of_nonneg_left h4 (by norm_num)⟩
  · -- od
    intro n hn y hy
    obtain ⟨-, -, -, -, h5⟩ := hpr n hn
    rw [hA63] at h5
    have hOLp : cOL oLo A63 kh ≤ pr1R q63 63 kh n := by unfold cOL; exact h5
    obtain ⟨hy0, hy0', hyo⟩ := hy
    have hterm : ∀ i : Fin 64, ((Qv (0, i) * y (0, i) + Qv (1, i) * y (1, i)) * Real.cos (n * theta 1000000 64 i) +
        (Qv (0, i) * y (1, i) - Qv (1, i) * y (0, i)) * Real.sin (n * theta 1000000 64 i)) ≤
        136 * psz Qv i + (if i = 63 then y (0, 63) * pr1R q63 63 kh n - 68 * psz Qv 63 else 0) := by
      intro i
      have hc := Real.abs_cos_le_one (n * theta 1000000 64 i)
      have hs := Real.abs_sin_le_one (n * theta 1000000 64 i)
      have hy1 : |y (1, i)| ≤ 68 := hyo (1, i) (by intro h; have := congrArg Prod.fst h; simp at this)
      have hq0 := abs_nonneg (Qv (0, i)); have hq1 := abs_nonneg (Qv (1, i))
      split_ifs with hi
      · subst hi
        have e : (Qv (0, 63) * y (0, 63) + Qv (1, 63) * y (1, 63)) * Real.cos (n * theta 1000000 64 63) +
            (Qv (0, 63) * y (1, 63) - Qv (1, 63) * y (0, 63)) * Real.sin (n * theta 1000000 64 63) =
            y (0, 63) * (Qv (0, 63) * Real.cos (n * theta 1000000 64 63) - Qv (1, 63) * Real.sin (n * theta 1000000 64 63)) +
            y (1, 63) * (Qv (1, 63) * Real.cos (n * theta 1000000 64 63) + Qv (0, 63) * Real.sin (n * theta 1000000 64 63)) := by ring
        have e2 : Qv (0, 63) * Real.cos (n * theta 1000000 64 63) - Qv (1, 63) * Real.sin (n * theta 1000000 64 63) =
            pr1R q63 63 kh n := by
          unfold pr1R thQ; rw [hQ0, hQ1, show ((63 : Fin 64) : ℕ) = 63 from rfl, hq63e]
        rw [e, e2]
        have b1 : y (1, 63) * (Qv (1, 63) * Real.cos (n * theta 1000000 64 63) + Qv (0, 63) * Real.sin (n * theta 1000000 64 63)) ≤
            68 * psz Qv 63 := by
          have : |y (1, 63) * (Qv (1, 63) * Real.cos (n * theta 1000000 64 63) + Qv (0, 63) * Real.sin (n * theta 1000000 64 63))| ≤
              68 * (|Qv (1, 63)| + |Qv (0, 63)|) := by
            rw [abs_mul]
            apply mul_le_mul hy1 _ (abs_nonneg _) (by norm_num)
            calc |Qv (1, 63) * Real.cos (n * theta 1000000 64 63) + Qv (0, 63) * Real.sin (n * theta 1000000 64 63)|
                ≤ |Qv (1, 63) * Real.cos (n * theta 1000000 64 63)| + |Qv (0, 63) * Real.sin (n * theta 1000000 64 63)| := abs_add_le _ _
              _ ≤ |Qv (1, 63)| * 1 + |Qv (0, 63)| * 1 := by
                  rw [abs_mul, abs_mul]
                  exact add_le_add (mul_le_mul_of_nonneg_left hc (abs_nonneg _)) (mul_le_mul_of_nonneg_left hs (abs_nonneg _))
              _ = _ := by ring
          unfold psz
          linarith [le_abs_self (y (1, 63) * (Qv (1, 63) * Real.cos (n * theta 1000000 64 63) + Qv (0, 63) * Real.sin (n * theta 1000000 64 63)))]
        linarith
      · have hy0i : |y (0, i)| ≤ 68 := hyo (0, i) (by
          intro h; apply hi; have := congrArg Prod.snd h; simp at this; exact this)
        have hA : |Qv (0, i) * y (0, i) + Qv (1, i) * y (1, i)| ≤ |Qv (0, i)| * 68 + |Qv (1, i)| * 68 := by
          calc _ ≤ |Qv (0, i) * y (0, i)| + |Qv (1, i) * y (1, i)| := abs_add_le _ _
            _ ≤ _ := by
                rw [abs_mul, abs_mul]
                exact add_le_add (mul_le_mul_of_nonneg_left hy0i hq0) (mul_le_mul_of_nonneg_left hy1 hq1)
        have hB : |Qv (0, i) * y (1, i) - Qv (1, i) * y (0, i)| ≤ |Qv (0, i)| * 68 + |Qv (1, i)| * 68 := by
          calc _ ≤ |Qv (0, i) * y (1, i)| + |Qv (1, i) * y (0, i)| := abs_sub _ _
            _ ≤ _ := by
                rw [abs_mul, abs_mul]
                exact add_le_add (mul_le_mul_of_nonneg_left hy1 hq0) (mul_le_mul_of_nonneg_left hy0i hq1)
        have hC : |(Qv (0, i) * y (0, i) + Qv (1, i) * y (1, i)) * Real.cos (n * theta 1000000 64 i)| ≤ |Qv (0, i)| * 68 + |Qv (1, i)| * 68 := by
          rw [abs_mul]; calc _ ≤ (|Qv (0, i)| * 68 + |Qv (1, i)| * 68) * 1 := mul_le_mul hA hc (abs_nonneg _) (by positivity)
            _ = _ := by ring
        have hD : |(Qv (0, i) * y (1, i) - Qv (1, i) * y (0, i)) * Real.sin (n * theta 1000000 64 i)| ≤ |Qv (0, i)| * 68 + |Qv (1, i)| * 68 := by
          rw [abs_mul]; calc _ ≤ (|Qv (0, i)| * 68 + |Qv (1, i)| * 68) * 1 := mul_le_mul hB hs (abs_nonneg _) (by positivity)
            _ = _ := by ring
        unfold psz
        have := abs_add_le ((Qv (0, i) * y (0, i) + Qv (1, i) * y (1, i)) * Real.cos (n * theta 1000000 64 i))
          ((Qv (0, i) * y (1, i) - Qv (1, i) * y (0, i)) * Real.sin (n * theta 1000000 64 i))
        linarith [le_abs_self ((Qv (0, i) * y (0, i) + Qv (1, i) * y (1, i)) * Real.cos (n * theta 1000000 64 i) +
          (Qv (0, i) * y (1, i) - Qv (1, i) * y (0, i)) * Real.sin (n * theta 1000000 64 i))]
    unfold exDot
    calc _ ≤ ∑ i : Fin 64, (136 * psz Qv i + (if i = 63 then y (0, 63) * pr1R q63 63 kh n - 68 * psz Qv 63 else 0)) :=
          Finset.sum_le_sum fun i _ => hterm i
      _ = 136 * ∑ i, psz Qv i + (y (0, 63) * pr1R q63 63 kh n - 68 * psz Qv 63) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq' Finset.univ (63 : Fin 64), if_pos (Finset.mem_univ _)]
      _ ≤ cOm oLo AP A62 A63 kh := by
          unfold cOm
          rw [hsumAll]
          have hpos : 0 ≤ pr1R q63 63 kh n := le_trans hOL hOLp
          have h1 : y (0, 63) * pr1R q63 63 kh n ≤ -17600 * pr1R q63 63 kh n := mul_le_mul_of_nonneg_right hy0 hpos
          have h2 : -17600 * pr1R q63 63 kh n ≤ -17600 * cOL oLo A63 kh := by linarith
          have h3 : 0 ≤ psz Qv 63 := by unfold psz; positivity
          have e : 136 * (((AP + A62 + A63 : ℤ) : ℝ) / 2 ^ kh) = 136 * ((AP + A62 + A63 : ℤ) : ℝ) / 2 ^ kh := by ring
          linarith
  · -- sp
    unfold cSP
    have : ∑ i : Fin 64, psz Qv i * psz (fun f => (bv (kbP.getD (flatF f) 0)).val) i = 2256 * ((AP : ℝ) / 2 ^ kh) := by
      rw [← hsumP, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hpszKP]; split_ifs <;> ring
    rw [this]; apply le_of_eq; ring
  · -- sf
    unfold cSF
    have : ∑ i : Fin 64, psz Qv i * psz (fun f => (bv (kbF.getD (flatF f) 0)).val) i = 14464 * ((A62 : ℝ) / 2 ^ kh) := by
      simp only [hpszKF, mul_ite, mul_zero]
      rw [Finset.sum_ite_eq' Finset.univ (62 : Fin 64), if_pos (Finset.mem_univ _), hpsz62]; ring
    rw [this]; apply le_of_eq; ring
  · -- so
    intro y hy
    obtain ⟨hy0, hy0', hyo⟩ := hy
    unfold cSO
    have hb : ∀ i : Fin 64, psz Qv i * psz y i ≤ 136 * psz Qv i + (if i = 63 then 18232 * psz Qv 63 else 0) := by
      intro i
      have hq := (show 0 ≤ psz Qv i by unfold psz; positivity)
      have hy1 : |y (1, i)| ≤ 68 := hyo (1, i) (by intro h; have := congrArg Prod.fst h; simp at this)
      split_ifs with hi
      · subst hi
        have : psz y 63 ≤ 18368 := by
          unfold psz; rw [abs_of_neg (by linarith)]; linarith
        nlinarith
      · have hy0i : |y (0, i)| ≤ 68 := hyo (0, i) (by
          intro h; apply hi; have := congrArg Prod.snd h; simp at this; exact this)
        have : psz y i ≤ 136 := by unfold psz; linarith
        have := mul_le_mul_of_nonneg_left this hq
        linarith
    have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hb i
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq' Finset.univ (63 : Fin 64), if_pos (Finset.mem_univ _),
      hsumAll, hpsz63] at hs
    have hsig : (0:ℝ) ≤ sig := by unfold sig; norm_num
    have : sig * ∑ i, psz Qv i * psz y i ≤ sig * ((136 * ((AP + A62 + A63 : ℤ) : ℝ) + 18232 * (A63 : ℝ)) / 2 ^ kh) := by
      apply mul_le_mul_of_nonneg_left _ hsig
      have e : 136 * (((AP + A62 + A63 : ℤ) : ℝ) / 2 ^ kh) + 18232 * ((A63 : ℝ) / 2 ^ kh) =
          (136 * ((AP + A62 + A63 : ℤ) : ℝ) + 18232 * (A63 : ℝ)) / 2 ^ kh := by ring
      linarith
    linarith
  · -- nq
    intro i
    have hn := all_range hnq i.val i.isLt
    simp only [decide_eq_true_eq] at hn
    rw [hQ0, hQ1, div_pow, div_pow, div_pow]
    have h2 : (0:ℝ) < (2 ^ kh) ^ 2 := by positivity
    have h3 : (0:ℝ) < (2 ^ 20) ^ 2 := by positivity
    have hn' : (((qAll qP q62 q63 i.val).1 : ℝ) ^ 2 + ((qAll qP q62 q63 i.val).2 : ℝ) ^ 2) * 2 ^ 40 ≤
        (nq.getD i.val 0 : ℝ) ^ 2 * 2 ^ (2 * kh) := by exact_mod_cast hn
    rw [← add_div, div_le_div_iff₀ h2 h3]
    have e1 : ((2:ℝ) ^ 20) ^ 2 = 2 ^ 40 := by norm_num
    have e2 : ((2:ℝ) ^ kh) ^ 2 = 2 ^ (2 * kh) := by rw [← pow_mul, mul_comm]
    rw [e1, e2]; exact hn'
  · -- zp
    have hc : ∀ i : Fin 64, (nq.getD i.val 0 : ℝ) / 2 ^ 20 * (if i.val < 62 then 2256 else 0) =
        2256 * ((nq.getD i.val 0 : ℝ) / 2 ^ 20) - (if i = 62 then 2256 * ((nq.getD 62 0 : ℝ) / 2 ^ 20) else 0) -
          (if i = 63 then 2256 * ((nq.getD 63 0 : ℝ) / 2 ^ 20) else 0) := by
      intro i
      by_cases h62 : i = 62
      · subst h62; simp
      · by_cases h63 : i = 63
        · subst h63; simp
        · have : i.val < 62 := by
            have := i.isLt
            have a : i.val ≠ 62 := fun h => h62 (Fin.ext h)
            have b : i.val ≠ 63 := fun h => h63 (Fin.ext h)
            omega
          rw [if_pos this, if_neg h62, if_neg h63]; ring
    rw [Finset.sum_congr rfl fun i _ => hc i, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_ite_eq' Finset.univ (62 : Fin 64), Finset.sum_ite_eq' Finset.univ (63 : Fin 64), if_pos (Finset.mem_univ _),
      if_pos (Finset.mem_univ _), hSNAr]
    have e : 2256 * ((SNA : ℝ) / 2 ^ 20) - 2256 * ((nq.getD 62 0 : ℝ) / 2 ^ 20) - 2256 * ((nq.getD 63 0 : ℝ) / 2 ^ 20) =
        2256 * (((SNA : ℝ) - nq.getD 62 0 - nq.getD 63 0) / 2 ^ 20) := by ring
    linarith
  · -- zf
    simp only [hv62, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq' Finset.univ (62 : Fin 64), if_pos (Finset.mem_univ _)]
    have : ((nq.getD ((62 : Fin 64) : ℕ) 0 : ℕ) : ℝ) = (nq.getD 62 0 : ℝ) := rfl
    rw [this]
    linarith
  · -- zo
    have hc : ∀ i : Fin 64, (nq.getD i.val 0 : ℝ) / 2 ^ 20 * (if i.val = 63 then 18303 else 97) =
        97 * ((nq.getD i.val 0 : ℝ) / 2 ^ 20) + (if i = 63 then 18206 * ((nq.getD 63 0 : ℝ) / 2 ^ 20) else 0) := by
      intro i
      by_cases h63 : i = 63
      · subst h63; simp; ring
      · have : i.val ≠ 63 := fun h => h63 (Fin.ext h)
        rw [if_neg this, if_neg h63]; ring
    rw [Finset.sum_congr rfl fun i _ => hc i, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_ite_eq' Finset.univ (63 : Fin 64), if_pos (Finset.mem_univ _), hSNAr]
    linarith
  · -- kp
    intro i; rw [hKP0, hKP1]; split_ifs <;> norm_num
  · -- kf
    intro i; rw [hKF0, hKF1]; split_ifs <;> norm_num
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith


end NetSem2.M3
