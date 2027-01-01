/-
TM.Parse.Sem.P5: **part P5 of lemma P**.  For the block data of the file's parse layers (BsQ) and every
parser that meets System 1's specification on the file's alphabet (qAlpha), the chain of TM.Parse.IntChain holds at every MARK
of a text of the shape: the regime in each layer, one-hot selection codes for the slot layers, and every real row in integer
form with the last integer row is the ParseRow of the line the interface holds.

It rests on the data match (`DataMatch`: the integer rows are the model's, TM.Parse.Sem.DataMatch) and on the regime
(`RegimeAll`; both proven in TM.Parse.Sem.P5All); the rest is proven here and in the Sem files it imports:
* sel8, sel9: `sel_of_match` (Sem/SelMatch.lean);
* row: the line in front of the MARK and the window (`shows_of_held`, `held_of_shows`, Sem/LineAt.lean); a held line's codes
  (`sem_of_shows`, `rowOK_of_sem`, Sem/EncS, EncO, Enc1); a line not held (`malOK_of`, `wfClause`, Sem/Mal, Sound); the
  bookkeeping to ParseRow (`parseRow_of`, Sem/Row.lean; `globOK`, Sem/Enc0.lean).
-/
import TM.Parse.Sem.Sound
import TM.Parse.Sem.LineAt
import TM.Parse.Sem.SelMatch

namespace TM.Parse.Sem

open TM TM.System1 TM.Parse

/-- **the row of ChainOK**: at a MARK of a text of the shape, with the data match, every real row in integer form with the
integer row after layer 9 is the ParseRow of the line -/
theorem chain_row (hm : DataMatch) (parse : List (Fin Vq) → Option (Line Nm)) (hps : qAlpha.ParseSpec parse)
    {T : ℕ} (ts : Fin T → Fin Vq) (hsh : Shape q4 ts) (j : Fin T) (hjm : ts j = q4.MARK) :
    ∀ x : Fin dq → B16, IntRow x (fun c => zAt BsQ (winAt ts j.val) 9 c.val) →
      ParseRow (okParse parse (lineAt q4 ts j.val)) x := by
  intro x hx
  set w := symWin (winAt ts j.val) with hw
  have hz : ∀ c : Fin 2560, (fun c : Fin 2560 => zAt BsQ (winAt ts j.val) 9 c.val) c = Mrow w 9 c.val :=
    fun c => hm (winAt ts j.val) 9 le_rfl c.val c.isLt
  apply parseRow_of _ hx hz (globOK w)
  cases hpl : okParse parse (lineAt q4 ts j.val) with
  | some L =>
    obtain ⟨hs, hok⟩ := shows_of_held parse hps hsh j hjm L hpl
    exact rowOK_of_sem (sem_of_shows hs hok)
  | none =>
    have hno : ∀ L, lineOk L = true → ¬ Shows w (symLine L) := by
      intro L hok hs
      have := held_of_shows parse hps hsh j hjm L hs hok
      rw [hpl] at this
      exact absurd this (by simp)
    exact malOK_of (wfClause hno)

/-- **part P5 of lemma P**: with the data match and the regime, the chain holds at every MARK, for every parser that meets the
specification -/
theorem lemmaP5 (hm : DataMatch) (hr : RegimeAll Models.Qwen3_4B.vq) :
    ∀ parse, qAlpha.ParseSpec parse → LemmaP5 BsQ Models.Qwen3_4B.vq parse := by
  intro parse hps T ts hsh j hjm
  obtain ⟨h8, h9⟩ := sel_of_match hm (winAt ts j.val)
  exact ⟨fun l hl => hr (winAt ts j.val) l hl, h8, h9, chain_row hm parse hps ts hsh j hjm⟩

/-- the same for the parser of TM.Parse.Sem.Alpha -/
theorem lemmaP5_parseQ (hm : DataMatch) (hr : RegimeAll Models.Qwen3_4B.vq) :
    LemmaP5 BsQ Models.Qwen3_4B.vq parseQ :=
  lemmaP5 hm hr parseQ parseQ_spec

end TM.Parse.Sem
