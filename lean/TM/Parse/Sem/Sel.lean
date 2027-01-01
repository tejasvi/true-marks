/-
TM.Parse.Sem.Sel: the selection codes of the fourteen slots after layer 7 are one-hot, for every window (lemma P, part P5):
slot 0's codes Bk[1..31], DIST0_default mark the line start (or its absence), slot s's codes DIST[s][1..32] the place of the
slot's operand (or its absence).  With the data match this gives `sel8` and `sel9` of TM.Parse.IntChain.ChainOK.
The flag and the selected place of TM.Parse.Sem.Model89 in the terms of the layer predicates.
-/
import TM.Parse.Sem.Model89
import TM.Parse.Sem.L67

namespace TM.Parse.Sem

open Finset

variable (w : ℕ → Sym)

theorem sumP_succ_top (f : ℕ → ℤ) (n : ℕ) : sumP f 1 (n + 1) = sumP f 1 n + f (n + 1) := by
  unfold sumP; rw [Finset.sum_Icc_succ_top (by omega)]

theorem listSum_shift (f : ℕ → ℤ) (n : ℕ) : ((List.range n).map fun i => f (i + 1)).sum = sumP f 1 n := by
  induction n with
  | zero => simp [sumP]
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sumP_succ_top]; simp

theorem bI01 (P : Prop) [Decidable P] : bI P = 0 ∨ bI P = 1 := by unfold bI; split_ifs <;> simp

theorem sumBk : sumP (bk w) 1 31 = bI (startEx w) :=
  (sumP_unique_of _ (isStart w) _ _ (fun k _ => bk_eq w k) (fun _ _ _ _ h h' => isStart_unique w h h')).trans
    (bI_congr Iff.rfl)

theorem selVal_01 (s i : ℕ) (hs : s < 14) (hi1 : 1 ≤ i) : selVal w s i = 0 ∨ selVal w s i = 1 := by
  unfold selVal
  by_cases h0 : s = 0
  · rw [if_pos h0]
    split_ifs
    · rw [bk_eq]; exact bI01 _
    · rw [d0def_eq]; exact bI01 _
  · rw [if_neg h0]
    split_ifs with hi
    · rw [dist6_eq w s i (by omega) (by omega) hi1 hi]; exact bI01 _
    · rw [dist7def_eq w s (by omega) (by omega)]; exact bI01 _

theorem selVals_split (s : ℕ) :
    selVals w s = (List.range 31).map (fun i => selVal w s (i + 1)) ++ [selVal w s 32] := by
  unfold selVals
  rw [show (32 : ℕ) = 31 + 1 from rfl, List.range_succ, List.map_append]
  rfl

theorem flagM_sum (s : ℕ) : flagM w s = sumP (selVal w s) 1 31 := by
  unfold flagM
  rw [selVals_split, List.take_left' (by simp)]
  exact listSum_shift (selVal w s) 31

theorem selVal_zero_sum : sumP (selVal w 0) 1 31 = bI (startEx w) := by
  rw [← sumBk]
  exact sumP_congr (fun k hk => by simp [selVal, (mem_Icc.1 hk).2])

theorem selVal_sum (s : ℕ) (hs1 : 1 ≤ s) (hs : s < 14) : sumP (selVal w s) 1 31 = bI (usedP w s) := by
  rw [← sumDist6 w s hs1 (by omega)]
  exact sumP_congr (fun k hk => by simp [selVal, show s ≠ 0 by omega, (mem_Icc.1 hk).2])

/-- slot 0's flag: the line has a start -/
theorem flagM_zero : flagM w 0 = bI (startEx w) := by rw [flagM_sum, selVal_zero_sum]

/-- slot s's flag (s = 1..13): the slot has a place -/
theorem flagM_pos (s : ℕ) (hs1 : 1 ≤ s) (hs : s < 14) : flagM w s = bI (usedP w s) := by
  rw [flagM_sum, selVal_sum w s hs1 hs]

theorem noPlace_iff (s : ℕ) : noPlace w s ↔ ¬ usedP w s := by
  unfold noPlace usedP; simp

/-- **the selection codes of every slot are one-hot** -/
theorem selVals_onehot (s : ℕ) (hs : s < 14) :
    (∀ v ∈ selVals w s, v = 0 ∨ v = 1) ∧ (selVals w s).sum = 1 := by
  refine ⟨?_, ?_⟩
  · intro v hv
    simp only [selVals, List.mem_map, List.mem_range] at hv
    obtain ⟨i, _, rfl⟩ := hv
    exact selVal_01 w s (i + 1) hs (by omega)
  · rw [selVals_split, List.sum_append, listSum_shift]
    simp only [List.sum_cons, List.sum_nil, add_zero]
    by_cases h0 : s = 0
    · subst h0
      rw [selVal_zero_sum, show selVal w 0 32 = d0def w by simp [selVal], d0def_eq, bI_not]; ring
    · rw [selVal_sum w s (by omega) hs, show selVal w s 32 = dist7def w s by simp [selVal, h0],
        dist7def_eq w s (by omega) (by omega), bI_congr (noPlace_iff w s), bI_not]; ring

end TM.Parse.Sem
