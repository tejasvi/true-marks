/-
TM.Parse.Sem.Target: the integer row at a MARK after each of the layers 0..9, as a function of the window's symbols: the target
of the data match (lemma P, part P5).

`Mrow l w c` is the whole number that column c holds after layer l (l = 0: the input row, 0 outside the anchors) for the
window w (place p = 1..32).  A column holds the value of its role (`Role`) while the role is alive: from the layer that writes
it to the layer before the one that erases it (`Role.life`, from a/lookup/build_layers.py); every other column holds 0.  The
columns of the roles are those of a/lookup/layout.json and layout_b.json (TM.Parse.Sem.Cols); some columns carry two roles at
different layers (PLACE_SP / PLACE_SG are the columns of DIST[1] / DIST[2]; the slot codes those of CLS).  The values are the
functions of TM.Parse.Sem.Model (layers 1-7) and TM.Parse.Sem.Model89 (layers 8, 9); codes in units of 2^-14, so the payload
columns DF, DB and DV hold 256 times their value in units of 2^-6.
-/
import TM.Parse.Sem.Model89
import TM.Parse.Sem.Cols

namespace TM.Parse.Sem

/-- what a column holds -/
inductive Role
  /-- CLS[p][i], i = 0..9: N D b3 nb3 b2 nb2 b1 nb1 b0 nb0 -/
  | cls (p i : ℕ)
  | br (p : ℕ)
  | op (p : ℕ)
  | sp (p : ℕ)
  | sg (p : ℕ)
  | bk (k : ℕ)
  | run (r : ℕ)
  | divr (c : ℕ)
  | opm (q : ℕ)
  | d0
  /-- the named scratch column k of TM.Parse.Sem.Cols.scr -/
  | scr (k : ℕ)
  | vend (e : ℕ)
  | t (p c : ℕ)
  | dist (f p : ℕ)
  /-- the form flag k, in the interface's order given product exact quot rem sum lt gt eq -/
  | form (k : ℕ)
  | wf
  | name (s : ℕ)
  | number (s : ℕ)
  | minus (s : ℕ)
  /-- the BCD bit i = 4 j + k of slot s -/
  | value (s i : ℕ)
  | v1 (i : ℕ)
  | v2 (i : ℕ)
  | sc (s b : ℕ)
  | df
  | db (b : ℕ)
  | dv (i : ℕ)
  | has (s : ℕ)
  deriving DecidableEq, Repr

namespace Role

/-- the layers (first, last) after which a column of the role holds its value -/
def life : Role → ℕ × ℕ
  | cls .. => (1, 6)
  | br _ => (1, 6)
  | op _ => (1, 6)
  | sp _ => (1, 2)
  | sg _ => (1, 2)
  | bk _ => (2, 7)
  | run _ => (2, 6)
  | divr _ => (2, 6)
  | opm _ => (3, 6)
  | d0 => (3, 7)
  | scr k => (if k < 18 then 3 else 4, 6)
  | vend _ => (3, 6)
  | t .. => (4, 6)
  | dist f p => (if p ≤ 31 then 5 else 7, if f ≤ 6 then 7 else 8)
  | form k => (if k = 0 ∨ 6 ≤ k then 3 else 5, 99)
  | wf => (6, 99)
  | name s => (if s ≤ 6 then 8 else 9, 99)
  | number _ => (7, 99)
  | minus _ => (7, 99)
  | value .. => (7, 99)
  | v1 _ => (3, 99)
  | v2 _ => (3, 99)
  | sc s _ => (if s ≤ 6 then 8 else 9, 99)
  | df => (3, 99)
  | db _ => (9, 99)
  | dv _ => (4, 99)
  | has _ => (7, 99)

/-- the role is alive after layer l -/
def alive (l : ℕ) (r : Role) : Bool := decide (r.life.1 ≤ l ∧ l ≤ r.life.2)

theorem not_alive_zero (r : Role) : r.alive 0 = false := by
  cases r <;> simp only [alive, life] <;> (try split_ifs) <;> simp

end Role

/-- the columns of a list tagged with roles by position (from i) -/
def tagL (r : ℕ → Role) : ℕ → List ℕ → List (ℕ × Role)
  | _, [] => []
  | i, c :: cs => (c, r i) :: tagL r (i + 1) cs

/-- the columns of a list of lists tagged with roles by position (outer from i, inner from b) -/
def tagLL (r : ℕ → ℕ → Role) (b : ℕ) : ℕ → List (List ℕ) → List (ℕ × Role)
  | _, [] => []
  | i, cs :: css => tagL (r i) b cs ++ tagLL r b (i + 1) css

/-- every column that layers 1-9 write, with its roles -/
def roleTable : List (ℕ × Role) :=
  tagLL Role.cls 0 1 Cols.cls ++ tagL Role.br 1 Cols.br ++ tagL Role.op 1 Cols.op ++ tagL Role.sp 1 Cols.sp ++
  tagL Role.sg 1 Cols.sg ++ tagL Role.bk 1 Cols.bk ++ tagL Role.run 1 Cols.run ++ tagL Role.divr 3 Cols.divr ++
  tagL Role.opm 1 Cols.opm ++ [(Cols.d0, Role.d0)] ++ tagL Role.scr 0 Cols.scr ++ tagL Role.vend 1 Cols.vend ++
  tagLL Role.t 1 1 Cols.t ++ tagLL Role.dist 1 1 Cols.dist ++ tagL Role.form 0 Cols.form ++ [(Cols.wf, Role.wf)] ++
  tagL Role.name 0 Cols.name ++ tagL Role.number 1 (Cols.number.drop 1) ++ tagL Role.minus 2 Cols.minus ++
  tagLL Role.value 0 1 (Cols.value.drop 1) ++ tagL Role.v1 0 Cols.v1 ++ tagL Role.v2 0 Cols.v2 ++
  tagLL Role.sc 0 0 Cols.slotcode ++ [(Cols.df, Role.df)] ++ tagL Role.db 0 Cols.db ++ tagL Role.dv 0 Cols.dv ++
  tagL Role.has 1 Cols.hasname

/-- the role of column c after layer l, if it has one -/
def role (l c : ℕ) : Option Role := (roleTable.find? fun e => e.1 == c && e.2.alive l).map (·.2)

variable (w : ℕ → Sym)

/-- the named scratch columns: S0EQ E1 E2 CNT_EQB CNT_LTGT CNT_CM CNT_TI CNT_DV CNT_FD CNT_MO CNT_BP1..8 T_EQB1 T_EQB2 T_LTGT1
T_CM1 T_CM2 T_TI1 T_DV1 T_FD1 T_MO1 T_OTH1 T_OP1 T_OP2 T_BP1..8 -/
def scrVal (k : ℕ) : ℤ :=
  match k with
  | 0 => s0eq w | 1 => e1 w | 2 => e2 w
  | 3 => cnt w 1 | 4 => cnt w 8 + cnt w 9 | 5 => cnt w 10 | 6 => cnt w 4 | 7 => cnt w 5 | 8 => cnt w 6 | 9 => cnt w 7
  | 10 => bp1 w | 11 => bp2 w | 12 => bp3 w | 13 => bp4 w | 14 => bp5 w | 15 => bp6 w | 16 => bp7 w | 17 => bp8 w
  | 18 => tEQB1 w | 19 => tEQB2 w | 20 => tLTGT1 w | 21 => tCM1 w | 22 => tCM2 w | 23 => tTI1 w | 24 => tDV1 w
  | 25 => tFD1 w | 26 => tMO1 w | 27 => tOTH1 w | 28 => tOP1 w | 29 => tOP2 w
  | k + 30 => tBP w (k + 1)

/-- the form flags, in the interface's order -/
def formVal (k : ℕ) : ℤ :=
  match k with
  | 0 => fGiven w | 1 => fProduct w | 2 => fExact w | 3 => fQuot w | 4 => fRem w | 5 => fSum w
  | 6 => fLt w | 7 => fGt w | _ => fEq w

/-- CLS[p][i] -/
def clsVal (p i : ℕ) : ℤ :=
  match i with
  | 0 => vN w p | 1 => vD w p | 2 => vB w p 3 | 3 => vNB w p 3 | 4 => vB w p 2 | 5 => vNB w p 2
  | 6 => vB w p 1 | 7 => vNB w p 1 | 8 => vB w p 0 | _ => vNB w p 0

/-- the value of a role after layer l -/
def roleVal (l : ℕ) : Role → ℤ
  | .cls p i => clsVal w p i
  | .br p => vBR w p
  | .op p => vOP w p
  | .sp p => vSP w p
  | .sg p => vSG w p
  | .bk k => bk w k
  | .run r => run w r
  | .divr c => divr w c
  | .opm q => opm w q
  | .d0 => d0def w
  | .scr k => scrVal w k
  | .vend e => vend w e
  | .t p c => tT w p c
  | .dist f p => if p ≤ 31 then (if l ≤ 5 then dist5 w f p else dist6 w f p) else dist7def w f
  | .form k => formVal w k
  | .wf => ws w
  | .name s => nameM w s
  | .number s => numberF w s
  | .minus s => minusS w s
  | .value s i => valF w s (i / 4) (i % 4)
  | .v1 i => if l ≤ 3 then v1L3 w (i / 4) (i % 4) else v1L4 w (i / 4) (i % 4)
  | .v2 i => if l ≤ 5 then v2a w (i / 4) (i % 4) else v2L6 w (i / 4) (i % 4)
  | .sc s b => scM w s b
  | .df => 256 * df w
  | .db b => 256 * dbM w b
  | .dv i => 256 * dvL4 w (i / 4) (i % 4)
  | .has s => hasF w s

/-- **the integer row after layer l** (l = 0..9) for the window w: column c holds the value of its role, or 0 -/
def Mrow (l : ℕ) (c : ℕ) : ℤ :=
  match role l c with
  | some r => roleVal w l r
  | none => 0

theorem role_zero (c : ℕ) : role 0 c = none := by
  unfold role
  rw [List.find?_eq_none.2 (fun e _ => by simp [Role.not_alive_zero])]
  rfl

/-- the input row: 0 at every column (outside the anchors) -/
theorem mrow_zero (c : ℕ) : Mrow w 0 c = 0 := by
  unfold Mrow; rw [role_zero]

end TM.Parse.Sem
