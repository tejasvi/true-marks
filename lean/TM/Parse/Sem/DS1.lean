/-
TM.Parse.Sem.DS1: the data match of layer 1 (lemma P, part P5 (b)): `dataStep0 : DataStep 0`, from the trees of the layer's
rows, of the roles after layers 0 and 1, of featL1 and of the head output columns (TM.Parse.Sem.T1), the model of layer 1 as
token forms (TM.Parse.Sem.MM.mtok1, values by mrole1_eval) and the kernel's check of the 2560 columns in 8 parts.
-/
import TM.Parse.Sem.DMC.C1_00
import TM.Parse.Sem.DMC.C1_01
import TM.Parse.Sem.DMC.C1_02
import TM.Parse.Sem.DMC.C1_03
import TM.Parse.Sem.DMC.C1_04
import TM.Parse.Sem.DMC.C1_05
import TM.Parse.Sem.DMC.C1_06
import TM.Parse.Sem.DMC.C1_07

namespace TM.Parse.Sem.C1

open TM.Parse TM.Parse.Sem TM.Parse.Sem.MM

theorem hcols_lt : (hcols (BsQ 0)).all (fun c => decide (c < 2 ^ 12)) = true := by decide +kernel

theorem find_isSome_contains (hc : List ℕ) (c : ℕ) : (hc.find? fun x => x == c).isSome = hc.contains c := by
  induction hc with
  | nil => rfl
  | cons a t ih =>
    by_cases h : a = c
    · subst h; simp
    · have h' : (a == c) = false := by simpa using h
      rw [List.find?_cons, h', ih]
      simp [List.contains_cons, Ne.symm h]

theorem hhm : ∀ c, hm c = (hcols (BsQ 0)).contains c := by
  intro c
  unfold hm
  split_ifs with h
  · rw [HT, get_mkT 12 _ c h, List.find?_map, Option.isSome_map, Option.isSome_map]
    exact find_isSome_contains _ c
  · symm
    rw [Bool.eq_false_iff]
    intro hc
    rw [List.contains_iff_mem] at hc
    have := List.all_eq_true.mp hcols_lt c hc
    simp at this
    omega

theorem hchk : ∀ c, c < 2560 → (fun c => colOKH (lookT R U G) hm FT (DN.get c) (mcolT R' mrole1 c) (mtokT R' mtok1 c) c) c = true := by
  intro c hc
  by_cases h00 : c < 320
  · exact all_range' _ 0 320 chk_00 c (by omega) (by omega)
  by_cases h01 : c < 640
  · exact all_range' _ 320 320 chk_01 c (by omega) (by omega)
  by_cases h02 : c < 960
  · exact all_range' _ 640 320 chk_02 c (by omega) (by omega)
  by_cases h03 : c < 1280
  · exact all_range' _ 960 320 chk_03 c (by omega) (by omega)
  by_cases h04 : c < 1600
  · exact all_range' _ 1280 320 chk_04 c (by omega) (by omega)
  by_cases h05 : c < 1920
  · exact all_range' _ 1600 320 chk_05 c (by omega) (by omega)
  by_cases h06 : c < 2240
  · exact all_range' _ 1920 320 chk_06 c (by omega) (by omega)
  exact all_range' _ 2240 320 chk_07 c (by omega) (by omega)

theorem hfired : ∀ win, firedAt win 0 (Mrow (symWin win) 0) = firedOf featL1 (fun p t => win p == t) := by
  intro win
  rfl

/-- **the data match of layer 1** -/
theorem dataStep0 : DataStep 0 :=
  dataStepH_of_tries 0 featL1 (fun win p t => win p == t) hfired hm rfl rfl rfl rfl rfl rfl hhm mrole1 mtok1
    (fun win _ r h => mrole1_eval win r (role_alive h)) hchk

end TM.Parse.Sem.C1
