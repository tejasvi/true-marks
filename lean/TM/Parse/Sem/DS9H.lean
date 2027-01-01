/-
TM.Parse.Sem.DS9H: the exact step of layer 9 from the check of its 161 feature columns, taken as a hypothesis
(lemma P, part P5 (b); TM.Parse.Sem.DS9 gives the check from TM.Parse.Sem.DMC.F9_all): `stepExact8_of`.
-/
import TM.Parse.Sem.DMC.C9_00
import TM.Parse.Sem.DMC.C9_01
import TM.Parse.Sem.DMC.C9_02
import TM.Parse.Sem.DMC.C9_03
import TM.Parse.Sem.DMC.C9_04
import TM.Parse.Sem.DMC.C9_05
import TM.Parse.Sem.DMC.C9_06
import TM.Parse.Sem.DMC.C9_07
import TM.Parse.Sem.StepH

namespace TM.Parse.Sem.C9

open TM.Parse TM.Parse.Sem TM.Parse.Sem.MM

theorem hcols_lt : (hcols (BsQ 8)).all (fun c => decide (c < 2 ^ 12)) = true := by decide +kernel

theorem find_isSome_contains (hc : List ℕ) (c : ℕ) : (hc.find? fun x => x == c).isSome = hc.contains c := by
  induction hc with
  | nil => rfl
  | cons a t ih =>
    by_cases h : a = c
    · subst h; simp
    · have h' : (a == c) = false := by simpa using h
      rw [List.find?_cons, h', ih]
      simp [List.contains_cons, Ne.symm h]

theorem hhm : ∀ c, hm c = (hcols (BsQ 8)).contains c := by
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

theorem hpart : ∀ c, c < 2560 → (fun c => featC.contains c || ok c) c = true := by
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

theorem hchkOf (hF : featC.all ok = true) : ∀ c, c < 2560 →
    colOKH (lookT R U G) hm FT (DN.get c) (mcolT R' mrole9 c) (mtokT R' mtok9 c) c = true := by
  intro c hc
  show ok c = true
  by_cases hf : featC.contains c = true
  · exact List.all_eq_true.1 hF c (List.contains_iff_mem.1 hf)
  · have hp := hpart c hc
    simp only [Bool.or_eq_true] at hp
    rcases hp with hp | hp
    · exact absurd hp hf
    · exact hp

theorem hfired : ∀ win, firedAt win 8 (Mrow (symWin win) 8) = firedOf featL9 (Fsl win 8) := by
  intro win
  rfl

/-- the exact step of layer 9, from the check of the feature columns -/
theorem stepExact8_of (hF : featC.all ok = true) : StepExact 8 :=
  stepExactH_of_tries 8 featL9 (fun win => Fsl win 8) hfired hm rfl rfl rfl rfl rfl rfl hhm mrole9 mtok9
    (fun win _ r h => mrole9_eval win r (role_alive h)) (hchkOf hF)

end TM.Parse.Sem.C9
