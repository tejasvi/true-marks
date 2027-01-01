/-
Chip.Heads: the attention heads of the processor, family by family.

A key head has a state of 128 rows and 128 columns for each of its two value heads.  A query row and a key row are chosen by literals: the
stored channel is `128 * (2 * e - 1)`, so it is 128 when the form `e` is 1 and at most -128 when it is 0 or less.  A written row holds 2^7
where a bit is set and the constant 2^24 in its first two columns.
-/
import Chip.Nodes

namespace Chip

/-- a channel: the row or column of the state, a form, and its weights at the last four positions (the latest first) -/
structure Ch where
  i : ℕ
  f : Form
  t : List ℤ := [1, 0, 0, 0]

/-- a value head: written columns, decay, write gate (in front of the sigmoid), output gates, and where each column goes (column, value,
weight) -/
structure VH where
  v : List Ch
  a : Form
  b : Form
  z : List (ℕ × Form)
  out : List (ℕ × ℕ × ℤ)

/-- a key head with its value heads -/
structure HD where
  q : List Ch
  k : List Ch
  vh : List VH

/-- the channel that chooses row `r` when `e` is 1 -/
def pick (r : ℕ) (e : Form) (t : List ℤ := [1, 0, 0, 0]) : Ch := ⟨r, smul 256 e ++ cst (-128), t⟩
/-- a written bit in column `c`, and the constant columns -/
def bitCh (c : ℕ) (f : Form) (t : List ℤ := [1, 0, 0, 0]) : Ch := ⟨c, smul 128 f, t⟩
def refCh (e : Form) : List Ch := [⟨0, smul 16777216 e, [1, 0, 0, 0]⟩, ⟨1, smul 16777216 e, [1, 0, 0, 0]⟩]
/-- the write gate: open when the form is 1 -/
def gateB (g : Form) : Form := smul 256 g ++ cst (-128)
def always : Form := cst 128
/-- the sum of the literals minus their number plus 1: it is 1 when all are 1 -/
def andPre (lits : List Form) : Form := sum lits ++ cst (1 - lits.length)

/-- a list of `n` items -/
def tab {α : Type} (n : ℕ) (f : ℕ → α) : List α := cat n fun i => [f i]

/-! ### one-row tables and halving counters (first and third part) -/

/-- a table with one row that keeps the bits `f 0 … f (n - 1)` of the last token at which `g` was 1 -/
def regHead (n : ℕ) (f : ℕ → Form) (g : Form) (dest : ℕ → ℕ) : HD :=
  ⟨[pick 0 (cst 1)], [pick 0 (cst 1)],
   [⟨refCh (cst 1) ++ tab n (fun i => bitCh (2 + i) (f i)), [], gateB g, tab n fun i => (2 + i, cst 128), tab n fun i => (2 + i, dest i, 128)⟩]⟩

/-- a counter: 1 at a reset token (read as 0 there), halved at each `step` token -/
def counterHead (reset step : Form) (dest : ℕ) : HD :=
  ⟨[pick 0 (neg reset), pick 1 (neg reset)], [pick 0 reset, pick 1 (neg reset)],
   [⟨refCh (neg reset) ++ [bitCh 2 reset], smul 110 step ++ smul 238 reset, always, [(2, cst 128)], [(2, dest, 128)]⟩]⟩

def commitStep : Form := isF0 ++ isF1 ++ isF2 ++ isBYTE ++ isNT ++ isST0 ++ isST1 ++ isSS0 ++ isSS1 ++ isHALT

def heads1 : List HD :=
  [regHead 16 (fun i => pJ i ++ pR i) isJR (fun i => 286 + i),
   counterHead isJR commitStep 302,
   counterHead recStart (neg recStart ++ smul (-1) isText) 303,
   counterHead vReset (neg vReset ++ smul (-1) isText) 304,
   regHead 1 (fun _ => isGO) (isGO ++ isHALT) (fun _ => 437),
   regHead 1 (fun _ => isTCO) (isTCO ++ isTCC) (fun _ => 438)]

def heads3 : List HD := [counterHead isTCO (dim capwId) 440]

/-! ### the code memory (fifth and seventh part) -/

def wF (i : ℕ) : Form := dim (wId i)

/-- a read-only table of words: 64 pairs of rows, two halves of eight words, four bytes a word.  `row`: literals for the pair of rows; `sel half
word x`: literals of the output gate; `dest b`: where byte `b` goes -/
def tableHead (rw : ℕ → List Form) (sel : ℕ → ℕ → ℕ → List Form) (dest : ℕ → ℕ) : HD :=
  ⟨tab 128 fun r => pick r (andPre (rw (r % 64))), [],
   tab 2 fun x => ⟨[], [], always, tab 64 fun c => (2 + c, smul 128 (andPre (sel (c / 32) (c % 32 / 4) x))), tab 64 fun c => (2 + c, dest (c % 4), 128)⟩⟩

def romHead (h : ℕ) (dest : ℕ → ℕ) : HD :=
  tableHead (fun p => litsOf (row wF 4 6) p ++ litsOf (row wF 11 5) h) (fun half k x => litsOf [wF 3] half ++ litsOf (row wF 0 3) k ++ litsOf [wF 10] x) dest

def heads5 : List HD := tab 16 fun h => romHead h fun b => 2918 + b
def heads7 : List HD := tab 16 fun h => romHead (16 + h) fun b => 562 + b

/-! ### registers and quotient digits (ninth part) -/

/-- the token is a value piece whose bit `i` is not set, or the last piece of the kind `last`: the difference over two positions is the bit -/
def pieceF (last : Form) (i : ℕ) : Form := smul (-1) (pV i) ++ last ++ isV

/-- the sources of bit `i` of a written register: the last token of the value, one and two tokens before it, and the link of a jump -/
def regSrc (i : ℕ) : List (Form × List ℤ) :=
  (bif Nat.blt i 15 then [(pF0 i, [1, 0, 0, 0]), (pieceF isF1 i, [1, -1, 0, 0]), (pieceF isF2 i, [1, 0, -1, 0])]
   else bif Nat.blt i 30 then [(pF1 (i - 15) ++ pF0 14, [1, 0, 0, 0]), (pieceF isF2 (i - 15), [1, -1, 0, 0])]
   else [(pF2 (i - 30) ++ pF1 14 ++ pF0 14, [1, 0, 0, 0])]) ++
  bif (Nat.ble 2 i && Nat.blt i 20) then [(dim (linkId i), [0, 1, 0, 0])] else []

/-- all sources with the bit they belong to, in the order of the columns -/
def regCols : List (ℕ × Form × List ℤ) := cat 32 fun i => (regSrc i).map fun s => (i, s)

/-- number a list from `n` on -/
def numbered {α β : Type} (f : ℕ → α → β) : ℕ → List α → List β
  | _, [] => []
  | n, a :: l => f n a :: numbered f (n + 1) l

def noWrite : Form := storesF ++ branches
def regGate : Form := isF0 ++ isF1 ++ isF2 ++ isJ

def fileHead (sel : ℕ → ℕ) (dest : ℕ → ℕ) : HD :=
  ⟨tab 31 fun r => pick (r + 1) (dim (sel (r + 1))), tab 31 fun r => pick (r + 1) (dim (rdId (r + 1)) ++ smul (-1) noWrite) [0, 1, 0, 0],
   [⟨refCh (cst 1) ++ numbered (fun c s => bitCh c s.2.1 s.2.2) 2 regCols, [], gateB regGate,
     numbered (fun c _ => (c, cst 128)) 2 regCols, numbered (fun c s => (c, dest s.1, 128)) 2 regCols⟩]⟩

/-- the place in the record is `v` -/
def jEq (v : ℕ) : Form :=
  (bif Nat.beq v 0 then cst 1 else dim (jtId (v - 1))) ++ bif Nat.blt v 66 then smul (-1) (dim (jtId v)) else []

/-- the head that keeps quotient digits `2 h` and `2 h + 1` -/
def quoHead (h : ℕ) : HD :=
  ⟨[pick 0 (cst 1)], [pick 0 isQD],
   tab 2 fun x =>
     let d := 2 * h + x
     let m := 4 * (8 - d)
     ⟨refCh (cst 1) ++ tab m (fun c => bitCh (2 + c) (pQD (c % 4))), [], gateB (isQD ++ jEq (d + 2) ++ cst (-1)),
      tab m fun c => (2 + c, smul 128 (dim (ndId (d + 1 + c / 4)))), tab m fun c => (2 + c, 857 + c, 128)⟩⟩

def heads9 : List HD :=
  [fileHead rs1Id (fun i => 761 + i), fileHead rs2Id (fun i => 793 + i), fileHead rdId (fun i => 825 + i)] ++ tab 4 quoHead

/-! ### the digit file (eleventh part) -/

def digHead (port h : ℕ) : HD :=
  ⟨bif Nat.beq port 1 then tab 64 (fun r => pick r (jEq r)) else tab 128 (fun r => pick r (dim (qrId r))),
   tab 128 fun r => pick r (dim (qrId r)) [0, 1, 0, 0],
   tab 2 fun x => ⟨refCh (cst 1) ++ tab 4 (fun b => bitCh (2 + b) (pBD b)), [], gateB (isBD ++ dim (seldId (2 * h + x)) ++ cst (-1)),
     tab 4 fun b => (2 + b, cst 128), tab 4 fun b => (2 + b, 1087 + 32 * (port - 1) + 4 * (2 * h + x) + b, 128)⟩⟩

def heads11 : List HD := tab 4 (digHead 1) ++ tab 4 (digHead 2)

/-! ### the data memory (thirteenth and fifteenth part), the read-only data (seventeenth), the text buffer (nineteenth) -/

def ramSel (h r : ℕ) : List Form := litsOf (row EA 7 7) r ++ litsOf (row EA 2 4) (h % 16) ++ litsOf (row EA 14 1) (h / 16)

/-- the three pieces of a merged word stand three, two and one tokens before the last one -/
def wordPiece (i : ℕ) : ℕ × List ℤ :=
  bif Nat.blt i 15 then (i, [1, 0, 0, -1]) else bif Nat.blt i 30 then (i - 15, [1, 0, -1, 0]) else (i - 30, [1, -1, 0, 0])

def ramHead (h : ℕ) (dest : ℕ → ℕ) : HD :=
  ⟨tab 128 fun r => pick r (andPre (ramSel h r)), tab 128 fun r => pick r (andPre (ramSel h r ++ [storesF])) [0, 1, 0, 0],
   tab 2 fun x =>
     ⟨refCh (cst 1) ++ tab 32 (fun i => bitCh (2 + i) (dim (sdId i)) [0, 1, 0, 0]) ++
        tab 32 (fun i => bitCh (34 + i) (pieceF (isSS0 ++ isSS1) (wordPiece i).1) (wordPiece i).2), [],
      gateB (bif Nat.beq x 0 then isST0 ++ isSS0 else isST1 ++ isSS1),
      tab 64 fun c => (2 + c, smul 128 (bif Nat.beq x 0 then neg (EA 6) else EA 6)), tab 64 fun c => (2 + c, dest (c % 32), 128)⟩⟩

def heads13 : List HD := tab 16 fun h => ramHead h fun i => 2922 + i
def heads15 : List HD := tab 16 fun h => ramHead (16 + h) fun i => 2689 + i

def dromHead (h : ℕ) : HD :=
  tableHead (fun p => litsOf (row EA 6 6) p ++ litsOf (row EA 13 4) h) (fun half k x => litsOf [EA 5] half ++ litsOf (row EA 2 3) k ++ litsOf [EA 12] x)
    fun b => 2721 + b
def heads17 : List HD := tab 16 dromHead

/-- the captured token is the one with number `i` -/
def capRow (i : ℕ) : Form := dim (captId (i - 1)) ++ bif Nat.blt i 80 then smul (-1) (dim (captId i)) else []

def textHead : HD :=
  ⟨tab 80 fun i => pick (i + 1) (andPre (litsOf (row EA 4 7) (i + 1) ++ tsel)), tab 80 fun i => pick (i + 1) (capRow (i + 1)),
   tab 2 fun x =>
     ⟨refCh (cst 1) ++ tab 64 (fun c => bitCh (2 + c) (dim (158 + 8 * (8 * x + c / 8) + c % 8))), smul 238 isTCO, gateB (dim capwId),
      tab 64 fun c => (2 + c, smul 128 (andPre (litsOf [EA 3] x ++ litsOf [EA 2] (c / 32)))), tab 64 fun c => (2 + c, 2757 + c % 32, 128)⟩⟩
def heads19 : List HD := [textHead]

/-! ### comparing with the stored rows -/

/-- one stored row of a head: which matrix it belongs to, its place, the four stored weights of the convolution, and its non-zero numbers -/
structure RRow where
  tag : ℕ
  i : ℕ
  taps : List ℕ
  es : List (ℕ × ℕ)

/-- one expected row -/
structure NRow where
  tag : ℕ
  i : ℕ
  taps : List ℤ
  f : Form

def chRow (tag : ℕ) (c : Ch) : NRow := ⟨tag, c.i, c.t, c.f⟩

def vhRows (x : ℕ) (h : VH) : List NRow :=
  h.v.map (chRow (2 + x)) ++ h.z.map (fun p => ⟨4 + x, p.1, [], p.2⟩) ++ [⟨6 + x, 0, [], h.a⟩, ⟨8 + x, 0, [], h.b⟩] ++
    h.out.map fun p => ⟨10 + x, p.1, [], [(p.2.1, p.2.2)]⟩

/-- all rows of a head: queries (0), keys (1), values (2, 3), output gates (4, 5), decay (6, 7), write gate (8, 9), output (10, 11) -/
def hdRows (h : HD) : List NRow := h.q.map (chRow 0) ++ h.k.map (chRow 1) ++ (numbered (fun x v => vhRows x v) 0 h.vh).flatten

end Chip
