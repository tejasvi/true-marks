/-
TM.Look.L11Heads: the statements HeadNamed and HeadEmpty of TM.Look.L11PickStmt (the look-up heads' outputs at a MARK after
layer 11), proved from TM.Look.L11Stream, under the facts OrdKeys and YesNorm (TM.Look.P11Facts) and the code facts CodeDist
and CodeWeight (TM.Look.P11Codes).
-/
import TM.Look.L11Stream
import TM.Look.L11PickStmt

set_option maxRecDepth 100000

open NetSem NetSem2 B16

namespace TM.Look.L11

open Cert TM.Parse

/-- **the head of a named slot** returns the value of the record of its name before the MARK, or 0 without one -/
theorem headNamed (hOK : OrdKeys) (hYN : YesNorm) (hCD : CodeDist) (hCW : CodeWeight) : HeadNamed := by
  intro host rowE K parse T ts x y p hA f n hcode huq lk hlk k
  obtain ⟨hK, -⟩ := hA.kr
  obtain ⟨hT, -⟩ := hA.shape
  rw [hA.hf.grp]
  have hQ := qry_named hK x y p (hA.px.marks p hA.mark) (hA.s10.mark p hA.mark) f n hcode
  cases lk with
  | some v =>
    obtain ⟨js, hjs, hv, hrec⟩ := (hlk v).mp rfl
    exact (head11_rec hOK hYN hCD hCW hK hA.hf hA.yes hA.px hA.s10 hT p hA.mark f n hQ js (le_of_lt hjs) hv v hrec
      (fun q hq v' hr => huq q js hq hv v' v hr hrec) k).2
  | none =>
    refine (head11_norec hOK hYN hCD hCW hK hA.hf hA.yes hA.px hA.s10 hT p hA.mark f n hQ ?_ k).2
    intro q hq hv v' hr
    rcases lt_or_eq_of_le hq with hlt | heq
    · have h := (hlk v').mpr ⟨q, hlt, hv, hr⟩
      cases h
    · subst heq
      rcases hv with h' | h'
      · rw [hA.mark] at h'; exact absurd h' (by decide)
      · rw [hA.mark] at h'; exact absurd h' (by decide)

/-- **the head of an empty slot** returns 0 -/
theorem headEmpty (hOK : OrdKeys) (hYN : YesNorm) : HeadEmpty := by
  intro host rowE K parse T ts x y p hA f hcode k
  obtain ⟨hK, -⟩ := hA.kr
  obtain ⟨hT, -⟩ := hA.shape
  rw [hA.hf.grp]
  have hQ := qry_empty hK x y p (hA.px.marks p hA.mark) (hA.s10.mark p hA.mark) f hcode
  exact (head11_empty hOK hYN hK hA.hf hA.yes hA.px hA.s10 hT p hA.mark f hQ k).2

end TM.Look.L11
