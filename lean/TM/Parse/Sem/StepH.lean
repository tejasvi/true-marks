/-
TM.Parse.Sem.StepH: the exact step of a layer with heads (layers 1, 8, 9; lemma P, part P5): `stepExactH_of_tries` takes the
hypotheses of TM.Parse.Sem.DM3's dataStepH_of_tries and gives StepExact (TM.Parse.Sem.StepExact), the same proof without the
last rounding step.
-/
import TM.Parse.Sem.DM3
import TM.Parse.Sem.StepExact

namespace TM.Parse.Sem

open TM.Parse Cert

/-- **the exact step of a layer with heads**: the units fire as `F win` says through the feature table `tbl` -/
theorem stepExactH_of_tries (l : ℕ) (tbl : List (ℕ × ℕ × ℕ)) (F : (ℕ → ℕ) → ℕ → ℕ → Bool)
    (hfired : ∀ win, firedAt win l (Mrow (symWin win) l) = firedOf tbl (F win))
    {R R' : BT Role} {U G DN : BT (List (ℕ × ℕ))} {FT : BT (ℕ × ℕ)} (hm : ℕ → Bool)
    (hR : mkT 12 (roleL l) = R) (hR' : mkT 12 (roleL (l + 1)) = R')
    (hU : mkT 14 (rowsKV (BsQ l).u) = U) (hG : mkT 14 (rowsKV (BsQ l).g) = G) (hDN : mkT 12 (rowsKV (BsQ l).dn) = DN)
    (hFT : mkT 14 (tbl.map fun e => (e.1, e.2)) = FT) (hhm : ∀ c, hm c = (hcols (BsQ l)).contains c)
    (mrole : Role → CE) (mtok : Role → TF)
    (hmod : ∀ win c r, role (l + 1) c = some r →
      (scaleZ r : ℚ) * CE.eval (roleU (symWin win) l) (mrole r) + TF.eval (F win) (mtok r) = roleVal (symWin win) (l + 1) r)
    (hchk : ∀ c, c < 2560 → colOKH (lookT R U G) hm FT (DN.get c) (mcolT R' mrole c) (mtokT R' mtok c) c = true) :
    StepExact l := by
  intro win hz c hc
  have hrow : zAt BsQ win l = Mrow (symWin win) l := by
    funext c'
    by_cases h : c' < 2560
    · exact hz c' h
    · rw [zAt_ge win l (by omega), mrow_ge _ _ (by omega)]
  have hL := lookT_ok hR hU hG (symWin win)
  have hc' := hchk c hc
  rw [← hDN, get_mkT 12 _ c (lt_of_lt_of_le hc (by norm_num)), ← restOf_kv] at hc'
  unfold colOKH at hc'
  cases hd : decodeColH (lookT R U G) hm (restOf (BsQ l).dn c) c with
  | none => rw [hd] at hc'; simp at hc'
  | some af =>
    obtain ⟨a, f⟩ := af
    cases hn : CE.norm (mcolT R' mrole c) with
    | none => rw [hd, hn] at hc'; simp at hc'
    | some b =>
      rw [hd, hn] at hc'
      simp only at hc'
      cases hmf : mapF FT f with
      | none => rw [hmf] at hc'; simp at hc'
      | some tf =>
        rw [hmf, Bool.and_eq_true] at hc'
        obtain ⟨hc1, hc2⟩ := hc'
        rw [hrow, hfired win]
        have h1 := stepH_eval hL hm hhm (firedOf tbl (F win)) c a f hd
        rw [h1, ← NF.canon_eval _ a, permB_eval _ hc1, NF.canon_eval, rsNF_eval, CE.norm_eval _ _ b hn,
          mapF_eval tbl (F win) hFT f tf hmf, tfOK_eval (F win) hc2]
        unfold mcolT mtokT
        rw [← hR', get_mkT 12 _ c (lt_of_lt_of_le hc (by norm_num)), ← role_kv, mrow_role]
        cases h : role (l + 1) c with
        | none => simp [CE.eval, TF.eval]
        | some r =>
          simp only [CE.eval]
          push_cast
          exact hmod win c r h

end TM.Parse.Sem
