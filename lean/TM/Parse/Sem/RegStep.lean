/-
TM.Parse.Sem.RegStep: the exact step of a layer without heads (lemma P, part P5: the input StepExact of RegimeAll).

`stepExact_of_check` and `stepExact_of_tries` take the hypotheses of TM.Parse.Sem.DM2's dataStep_of_check and
dataStep_of_tries and give StepExact (TM.Parse.Sem.StepExact): the same proof, without the last rounding step.
-/
import TM.Parse.Sem.DM2
import TM.Parse.Sem.StepExact

namespace TM.Parse.Sem

open TM.Parse Cert

/-- **the exact step of a layer without heads**, from the check of its columns and the model lemma of the layer -/
theorem stepExact_of_check (l : ℕ) (hB : (BsQ l).o = []) (L : Look) (hL : ∀ w, LookOK (BsQ l) w l L)
    (Dn : ℕ → Option (List (ℕ × ℕ))) (hDn : ∀ c, c < 2560 → Dn c = restOf (BsQ l).dn c)
    (m : ℕ → CE) (hchk : ∀ c, c < 2560 → colOK L (Dn c) (m c) c = true)
    (hmod : ∀ w c, c < 2560 → CE.eval (roleU w l) (m c) = Mrow w (l + 1) c) : StepExact l := by
  intro win hz c hc
  have hrow : zAt BsQ win l = Mrow (symWin win) l := by
    funext c'
    by_cases h : c' < 2560
    · exact hz c' h
    · rw [zAt_ge win l (by omega), mrow_ge _ _ (by omega)]
  have hc' := hchk c hc
  rw [hDn c hc] at hc'
  unfold colOK at hc'
  cases hd : decodeCol L (restOf (BsQ l).dn c) c with
  | none => rw [hd] at hc'; simp at hc'
  | some a =>
    cases hn : CE.norm (m c) with
    | none => rw [hd, hn] at hc'; simp at hc'
    | some b =>
      rw [hd, hn] at hc'
      rw [hrow]
      have h1 := step_eval (hL (symWin win)) hB (firedAt win l (Mrow (symWin win) l)) c a hd
      rw [h1, ← NF.canon_eval _ a, permB_eval _ hc', NF.canon_eval, rsNF_eval, CE.norm_eval _ (m c) b hn,
        hmod (symWin win) c hc]

/-- **the exact step of a layer without heads**, from trees of its rows and roles, the model's expressions of the roles after
the layer, and the check of the 2560 columns -/
theorem stepExact_of_tries (l : ℕ) (hB : (BsQ l).o = []) {R R' : BT Role} {U G DN : BT (List (ℕ × ℕ))}
    (hR : mkT 12 (roleL l) = R) (hR' : mkT 12 (roleL (l + 1)) = R')
    (hU : mkT 14 (rowsKV (BsQ l).u) = U) (hG : mkT 14 (rowsKV (BsQ l).g) = G) (hDN : mkT 12 (rowsKV (BsQ l).dn) = DN)
    (mrole : Role → CE) (hmod : ∀ w r, r.alive (l + 1) = true → CE.eval (roleU w l) (mrole r) = roleU w (l + 1) r)
    (hchk : ∀ c, c < 2560 → colOK (lookT R U G) (DN.get c) (mcolT R' mrole c) c = true) : StepExact l := by
  apply stepExact_of_check l hB (lookT R U G) (lookT_ok hR hU hG) (fun c => DN.get c)
  · intro c hc; rw [← hDN, get_mkT 12 _ c (lt_of_lt_of_le hc (by norm_num)), restOf_kv]
  · exact hchk
  · intro w c hc
    unfold mcolT
    rw [← hR', get_mkT 12 _ c (lt_of_lt_of_le hc (by norm_num)), ← role_kv, mrow_role]
    cases h : role (l + 1) c with
    | none => rfl
    | some r => simp only [CE.eval]; rw [hmod w r (role_alive h), roleVal_scale]

end TM.Parse.Sem
