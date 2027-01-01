/-
Vacuity check of TM/Statement.lean (version 0.3), the text side: one concrete text in the tokens of Qwen3-4B (ids from
alphabet.json) with a given line, an approved product, a refused false sum, a MARK directly after a verdict, and the refused
name defined again by a right sum.  Its shape, the line of every mark (rule A: the break token in front), and its records
are computed by the kernel (`decide`).  What only the real file can show is that every new token in it is one the sampler
can take (`Domain.sampled`); everything else that `Domain` asks holds.  Independent reader's file, not part of the statement.

Text (positions):
  0-31   32 ordinary tokens (one <|im_start|>, spaces and one line feed): no new token among the first 32
  32-41  \n x = 2021 MARK GIVEN               given
  42-56  \n d = x * 2 = 4042 MARK YES         approved product
  57-71  \n e = d + 1 = 4040 MARK NO          refused (false sum)
  72-73  MARK NO                              a MARK directly after a verdict
  74-88  \n e = d + 1 = 4043 MARK YES         the refused name e defined again, approved
-/
import TM.Statement

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open NetSem NetSem2 TM

namespace VacText

abbrev V : ℕ := 151936

/-- a token id as a token of Qwen3-4B's vocabulary -/
def tok (n : ℕ) : Fin V := ⟨n % V, Nat.mod_lt _ (by decide)⟩

/-- the format: the four new tokens of FORMAT.md 1.0 and the nine break tokens of the alphabet file (no other token of this
text ends with a line feed, so for this text it is the same as "every token whose text ends with a line feed") -/
def fm : TM.Format V where
  MARK := tok 151669
  YES := tok 151670
  NO := tok 151671
  GIVEN := tok 151672
  brk t := t.val == 198 || t.val == 271 || t.val == 715 || t.val == 2303 || t.val == 18611 || t.val == 510 ||
    t.val == 1447 || t.val == 624 || t.val == 382
  distinct := by decide

/-- \n x = 2021 -/
def l1 : List ℕ := [198, 87, 284, 220, 17, 15, 17, 16]
/-- \n d = x * 2 = 4042 -/
def l2 : List ℕ := [198, 67, 284, 856, 353, 220, 17, 284, 220, 19, 15, 19, 17]
/-- \n e = d + 1 = 4040 -/
def l3 : List ℕ := [198, 68, 284, 294, 488, 220, 16, 284, 220, 19, 15, 19, 15]
/-- \n e = d + 1 = 4043 -/
def l4 : List ℕ := [198, 68, 284, 294, 488, 220, 16, 284, 220, 19, 15, 19, 18]

def mark : ℕ := 151669
def yes : ℕ := 151670
def no : ℕ := 151671
def given : ℕ := 151672

def ids : List ℕ :=
  [151644, 220, 220, 220, 220, 198] ++ List.replicate 26 220 ++
  l1 ++ [mark, given] ++ l2 ++ [mark, yes] ++ l3 ++ [mark, no] ++ [mark, no] ++ l4 ++ [mark, yes]

def txt : List (Fin V) := ids.map tok

theorem txt_length : txt.length = 89 := by decide

/-- the text as the statement takes it -/
def ts : Fin txt.length → Fin V := fun j => txt.get j

/-- the shape: at most 4,096 tokens, no new token among the first 32 positions -/
theorem shape : Shape fm ts := by
  unfold Shape
  decide

/-- the new tokens stand at 40, 41, 55, 56, 70, 71, 72, 73, 87, 88 -/
theorem new_positions : ((List.finRange txt.length).filter (fun j => decide (fm.isNew (ts j)))).map (fun j => j.val) =
    [40, 41, 55, 56, 70, 71, 72, 73, 87, 88] := by decide

/-- rule A: the line of each mark is everything after the last break before it, with that break in front -/
theorem line_40 : lineAt fm ts 40 = l1.map tok := by decide
theorem line_55 : lineAt fm ts 55 = l2.map tok := by decide
theorem line_70 : lineAt fm ts 70 = l3.map tok := by decide
/-- a MARK directly after a verdict: its line holds the earlier MARK and the NO, so a checker of FORMAT.md refuses it -/
theorem line_72 : lineAt fm ts 72 = (l3 ++ [mark, no]).map tok := by decide
theorem line_87 : lineAt fm ts 87 = l4.map tok := by decide

/-- the records: the given, the approved product and the second definition of e; the two NO make none -/
theorem records : (recordsBefore fm ts 89).map (fun r => (r.kind, r.line)) =
    [(.given, l1.map tok), (.yes, l2.map tok), (.yes, l4.map tok)] := by decide

/-- before the refused line, the records are the given and the product -/
theorem records_70 : (recordsBefore fm ts 70).map (fun r => (r.kind, r.line)) =
    [(.given, l1.map tok), (.yes, l2.map tok)] := by decide

/-- before the second definition of e, the refused first one has left no record -/
theorem records_87 : (recordsBefore fm ts 87).map (fun r => (r.kind, r.line)) =
    [(.given, l1.map tok), (.yes, l2.map tok)] := by decide

end VacText

#print axioms VacText.shape
#print axioms VacText.line_72
#print axioms VacText.records
