/-
Chip.Nodes: the feed-forward units of the processor, family by family, in the order in which the model file stores them.

Every definition says which gates make up one value.  `Chip.Data` (checked by the kernel) says that the stored numbers are exactly these.
-/
import Chip.Ids
import Chip.Raw

namespace Chip

/-! ### shared parts -/

/-- thresholds of a halving counter `x = 2^-k` (0 at a reset): `[k > m]` -/
def thermo (x reset : Form) (m : ℕ) : List U :=
  [⟨2, neg reset, cst 7 ++ smul (-(8 * 2 ^ m)) x⟩, ⟨-2, neg reset, cst 6 ++ smul (-(8 * 2 ^ m)) x⟩]

/-- bit `j` of an integer in `[0, hi]` -/
def intBit (z : Form) (hi : ℕ) (j : ℕ) : List U := flips z 0 hi id hi j []

/-- `z / 16` of an integer in `[lo, hi]`, for `0 ≤ lo` -/
def split (z : Form) (lo hi : ℕ) : List U :=
  (bif Nat.beq (lo / 16) 0 then [] else tConst (lo / 16 : ℕ)) ++
    catFrom (fun t => tGe z (16 * t : ℕ) lo hi) (lo / 16 + 1) (hi / 16 - lo / 16)

/-- the generate, propagate and digit bits of a nibble sum: a list of (sum, literals), one for each mode -/
def genU (forms : List (Form × List Form)) (hi : ℤ) : List U :=
  match forms with
  | [] => []
  | (s, l) :: fs => tGe s 16 0 hi 1 l ++ genU fs hi
def propU (forms : List (Form × List Form)) (hi : ℤ) : List U :=
  match forms with
  | [] => []
  | (s, l) :: fs => tEq s 15 0 hi 1 l ++ propU fs hi
def digU (forms : List (Form × List Form)) (hi : ℕ) (b : ℕ) : List U :=
  match forms with
  | [] => []
  | (s, l) :: fs => flips s 0 hi (fun θ => θ % 16) hi b l ++ digU fs hi b

/-- the six nodes of nibble `k` of the first stage of an adder -/
def stage1 (base : ℕ) (forms : ℕ → List (Form × List Form)) (hi : ℕ) (k : ℕ) : List Node :=
  [⟨gId base k, genU (forms k) hi, 0⟩, ⟨pId base k, propU (forms k) hi, 0⟩, ⟨dId base k 0, digU (forms k) hi 0, 0⟩,
   ⟨dId base k 1, digU (forms k) hi 1, 0⟩, ⟨dId base k 2, digU (forms k) hi 2, 0⟩, ⟨dId base k 3, digU (forms k) hi 3, 0⟩]

/-- the literals of "a carry made in nibble `j` enters nibble `k`" -/
def carrySrc (g p : ℕ → Form) (k j : ℕ) : List Form := g j :: row p (j + 1) (k - (j + 1))

/-- result bit `b` of nibble `k`: the digit bit, flipped when a carry enters and all lower digit bits are 1 -/
def resBit (g p : ℕ → Form) (d : ℕ → ℕ → Form) (k b : ℕ) : List U :=
  tAnd [d k b] ++ cat k fun j =>
    tAnd (carrySrc g p k j ++ row (d k) 0 b ++ [neg (d k b)]) ++ tAnd (carrySrc g p k j ++ row (d k) 0 b ++ [d k b]) (-1)

/-- the carry out of the top nibble -/
def carryOut (g p : ℕ → Form) (n : ℕ) : List U := cat n fun j => tAnd (carrySrc g p n j)

/-- the second stage of an adder of `n` nibbles -/
def stage2 (base : ℕ) (res : ℕ → ℕ) (cout : ℕ) (n : ℕ) : List Node :=
  cat (4 * n) (fun i => [⟨res i, resBit (fun k => dim (gId base k)) (fun k => dim (pId base k)) (fun k b => dim (dId base k b)) (i / 4) (i % 4), 0⟩]) ++
    [⟨cout, carryOut (fun k => dim (gId base k)) (fun k => dim (pId base k)) n, 0⟩]

/-! ### linear parts of the instruction word -/

/-- the ten spare bits of an instruction word -/
def spare (i : ℕ) : Form :=
  bif Nat.beq i 0 then dim s0Id else bif Nat.ble i 3 then dim (rbId 1 (i - 1)) else bif Nat.ble i 6 then dim (rbId 2 (i - 4))
  else dim (rbId 3 (i - 7))
/-- the bits of the three register slots -/
def slotRd (i : ℕ) : Form := dim (rbId 1 (i + 3))
def slotRs1 (i : ℕ) : Form := dim (rbId 2 (i + 3))
def slotRs2 (i : ℕ) : Form := dim (rbId 3 (i + 3))
/-- the sign-extended 12-bit immediate -/
def imm (i : ℕ) : Form := bif Nat.blt i 5 then slotRs2 i else bif Nat.blt i 12 then spare (i - 5) else spare 6
/-- the sign-extended word offset of a branch -/
def boff (i : ℕ) : Form := bif Nat.blt i 5 then slotRd i else bif Nat.blt i 11 then spare (i - 5) else spare 5
/-- the target word of a jump, and the upper 20 bits of a constant -/
def jtgt (i : ℕ) : Form := bif Nat.blt i 5 then slotRs1 i else bif Nat.blt i 10 then slotRs2 (i - 5) else spare (i - 10)
def upper (i : ℕ) : Form := jtgt i
/-- the digit index of the digit-printing operation -/
def k7 (i : ℕ) : Form := bif Nat.blt i 5 then slotRs2 i else spare (i - 5)

def bnrow : Form := anyOf [uBMAC, uBMSB, uBLD]
def divc : Form := anyOf [uDIV, uDIVU, uREM, uREMU]
def signedF : Form := anyOf [uDIV, uREM]
def remc : Form := anyOf [uREM, uREMU]
def branches : Form := anyOf [uBEQ, uBNE, uBLT, uBGE, uBLTU, uBGEU]
def storesF : Form := anyOf [uSB, uSH, uSW]
def loadsF : Form := anyOf [uLB, uLH, uLW, uLBU, uLHU]
def zbaF : Form := anyOf [uSH1ADD, uSH2ADD, uSH3ADD]
def mulAny : Form := anyOf [uMUL, uMULH, uMULHSU, uMULHU]
def mulhs : Form := anyOf [uMULH, uMULHSU, uMULHU]
def mhA : Form := anyOf [uMULH, uMULHSU]
def isJR : Form := isJ ++ isR
def isQ : Form := isQS ++ isQD
def finalF : Form := isF0 ++ isF1 ++ isF2 ++ isJ ++ isR ++ isBYTE ++ isNT ++ isST0 ++ isST1 ++ isSS0 ++ isSS1 ++ isHALT
def recStart : Form := finalF ++ isGO
def vReset : Form := recStart ++ isQ

def d1 (f : ℕ → ℕ) : ℕ → Form := fun i => dim (f i)
/-- the counters as integers: commits since the last jump, and place in the record -/
def nInt : Form := sum (row (d1 cntId) 0 63)
def jInt : Form := sum (row (d1 jtId) 0 66)
def vInt : Form := sum (row (d1 vtId) 0 3)

/-! ### second sublayer: thermometers of the counters -/

def nodes2 : List Node :=
  cat 63 (fun m => [⟨cntId m, thermo xn isJR m, 0⟩]) ++
  cat 66 (fun m => [⟨jtId m, thermo xj recStart m, 0⟩]) ++
  cat 3 (fun m => [⟨vtId m, thermo xv vReset m, 0⟩]) ++
  [⟨capwId, tAnd [isText, armed, neg isTCO], 0⟩,
   ⟨ownerId, tAnd [running] ++ tAnd [isHALT] ++ tAnd [isTCC, neg running], 0⟩]

/-! ### fourth sublayer: the word index of the instruction, the link, digits so far -/

/-- bit `j` of `anchor + n + extra`, for `n ≤ 63` -/
def addSmall (extra : ℕ) (j : ℕ) : List U :=
  let L := fromBits (row anchorF 0 6) ++ nInt ++ cst extra
  let hi : ℕ := 126 + extra
  let below := row anchorF 6 (j - 6)
  bif Nat.blt j 6 then intBit L hi j
  else bif Nat.blt j 16 then
    tAnd [anchorF j] ++ tGe L 64 0 hi 1 (below ++ [neg (anchorF j)]) ++ tGe L 64 0 hi (-1) (below ++ [anchorF j])
  else tGe L 64 0 hi 1 below

def nodes4 : List Node :=
  cat 80 (fun m => [⟨captId m, thermo xcap isTCO m, 0⟩]) ++
  cat 16 (fun j => [⟨wId j, addSmall 0 j, 0⟩]) ++
  cat 17 (fun j => [⟨w1Id j, addSmall 1 j, 0⟩]) ++
  cat 8 (fun i => [⟨ndId (i + 1), tEq (jInt ++ cst (-1) ++ smul (-1) vInt) (i + 1 : ℕ) (-4) 66, 0⟩]) ++
  cat 7 (fun j => [⟨jbinId j, intBit jInt 66 j, 0⟩])

/-! ### eighth sublayer: decoding of the instruction word -/

def uopU (u : ℕ) (lits : List Form) : List U :=
  tEq (romB 0) (uCode u : ℕ) 0 255 1 lits ++ tEq (romB 0) (uCode u + 128 : ℕ) 0 255 1 lits

/-- bits 2 to 19 of the link value, from the word index plus one -/
def linkSrc (i : ℕ) : Form :=
  bif Nat.blt i 18 then dim (w1Id (i - 2)) else bif Nat.beq i 18 then neg (dim (w1Id 16)) else dim (w1Id 16)

def nodes8 : List Node :=
  cat 59 (fun u => [⟨uopId u, uopU u [], 0⟩]) ++
  [⟨s0Id, tGe (romB 0) 128 0 255, 0⟩] ++
  cat 24 (fun i => [⟨rbId (i / 8 + 1) (i % 8), intBit (romB (i / 8 + 1)) 255 (i % 8), 0⟩]) ++
  cat 31 (fun i => [⟨rdId (i + 1), tIn (romB 1) (8 * (i + 1) : ℕ) (8 * (i + 1) + 8 : ℕ) 0 255, 0⟩]) ++
  cat 31 (fun i => [⟨rs1Id (i + 1), tIn (romB 2) (8 * (i + 1) : ℕ) (8 * (i + 1) + 8 : ℕ) 0 255, 0⟩]) ++
  cat 31 (fun i => [⟨rs2Id (i + 1), tIn (romB 3) (8 * (i + 1) : ℕ) (8 * (i + 1) + 8 : ℕ) 0 255, 0⟩]) ++
  cat 18 (fun i => [⟨linkId (i + 2), uopU uJAL [linkSrc (i + 2)] ++ uopU uJALR [linkSrc (i + 2)], 0⟩])

/-! ### tenth sublayer: first stages -/

/-- the four operand modes of the main adder -/
def mdADD : Form := uf uADD
def mdADDI : Form := anyOf [uADDI, uLB, uLH, uLW, uLBU, uLHU, uSB, uSH, uSW, uJALR]
def mdSUB : Form := anyOf [uSUB, uSLT, uSLTU, uBEQ, uBNE, uBLT, uBGE, uBLTU, uBGEU]
def mdSUBI : Form := anyOf [uSLTI, uSLTIU]

def carryIn (k : ℕ) : Form := bif Nat.beq k 0 then cst 1 else []

def addForms (k : ℕ) : List (Form × List Form) :=
  [(nib A k ++ nib Bf k, [mdADD]), (nib A k ++ nib imm k, [mdADDI]), (nib A k ++ nibInv Bf k ++ carryIn k, [mdSUB]),
   (nib A k ++ nibInv imm k ++ carryIn k, [mdSUBI])]

/-- the complement of the record index, and the index itself, with 16 bits -/
def notj (i : ℕ) : Form := bif Nat.blt i 7 then neg (dim (jbinId i)) else cst 1
def jj (i : ℕ) : Form := bif Nat.blt i 7 then dim (jbinId i) else []

def eaForms (k : ℕ) : List (Form × List Form) :=
  [(nib A k ++ nib notj k, [uf uBLD]), (nib A k ++ nib jj k, [uf uBSCAN])]

/-- four bits of a vector, from bit `lo` -/
def four (f : ℕ → Form) (lo : ℕ) : List Form := row f lo 4

def mulP (i j : ℕ) : List U :=
  catFrom (fun v => tAnd (litsOf (four A (4 * i)) v ++ [neg divc]) v (nib Bf j) ++ tAnd (litsOf (four quo (4 * i)) v ++ [divc]) v (nib Bf j)) 1 15

/-- the complements of bits `lo … 31` -/
def nots (f : ℕ → Form) (lo n : ℕ) : List Form := row (fun i => neg (f i)) lo n

def nodes10 : List Node :=
  cat 128 (fun r => [⟨qrId r, tEq (jInt ++ fromBits (row Bf 13 7)) r 0 193 1 [bnrow ++ uf uBGET] ++
    tEq (fromBits (row k7 0 7)) r 0 127 1 [uf uBPRD], 0⟩]) ++
  [⟨ltnId, tLt (jInt ++ smul (-1) (fromBits (row Bf 7 6))) 0 (-63) 66, 0⟩,
   ⟨eqnId, tEq (jInt ++ smul (-1) (fromBits (row Bf 7 6))) 0 (-63) 66, 0⟩] ++
  cat 4 (fun b => [⟨mclId b, flips (fromBits (row Bf 20 4)) 0 15 (fun v => min v 9) 15 b [], 0⟩]) ++
  cat 8 (fun r => [⟨seldId r, tAnd (litsOf (row Bf 0 3) r ++ [neg (uf uBPRD)]) ++ tAnd (litsOf (row spare 7 3) r ++ [uf uBPRD]), 0⟩]) ++
  cat 8 (fun r => [⟨selsId r, tAnd (litsOf (row Bf 3 3) r), 0⟩]) ++
  cat 4 (stage1 eaBase eaForms 30) ++
  cat 8 (stage1 addBase addForms 31) ++
  cat 64 (fun m => [⟨mpId (m / 8) (m % 8), mulP (m / 8) (m % 8), 0⟩]) ++
  cat 8 (fun j => [⟨mcaId j, tAnd [A 31, mhA] 1 (nibInv Bf j), 0⟩]) ++
  cat 8 (fun j => [⟨mcbId j, tAnd [Bf 31, uf uMULH] 1 (nibInv A j), 0⟩]) ++
  [⟨plus1Id, tAnd [A 31, mhA] ++ tAnd [Bf 31, uf uMULH], 0⟩,
   ⟨saId, tAnd [signedF, A 31], 0⟩, ⟨sbId, tAnd [signedF, Bf 31], 0⟩, ⟨bzId, tAnd (nots Bf 0 32), 0⟩,
   ⟨sigmaId, tAnd [signedF, A 31, neg (Bf 31)] ++ tAnd ([signedF, A 31] ++ nots Bf 0 32) (-1) ++ tAnd [signedF, neg (A 31), Bf 31], 0⟩] ++
  cat 32 (fun i => [⟨sdId i, tAnd [C i, neg isV], 0⟩]) ++
  cat 32 (fun i => [⟨bpId i, tAnd [Bf i] ++ tAnd [Bf i, signedF, Bf 31] (-1) ++ tAnd [neg (Bf i), signedF, Bf 31], 0⟩]) ++
  cat 8 (fun i => [⟨nzaId i, tConst 1 ++ tAnd (nots A (4 * i) (32 - 4 * i)) (-1), 0⟩]) ++
  [⟨a7oneId, tAnd (litsOf (row A 0 32) 1), 0⟩, ⟨a7exitId, tAnd (litsOf (row A 0 32) 93), 0⟩,
   ⟨f0Id, tAnd [uf uILLEGAL], 0⟩, ⟨f1Id, tAnd [uf uEBREAK], 0⟩]

/-! ### twelfth sublayer: sums, logic, first stage of the shifter, division -/

def rf (i : ℕ) : Form := dim (rId i)

def logicU (i : ℕ) : List U :=
  tAnd [A i, Bf i, uf uAND] ++ tAnd [A i, imm i, uf uANDI] ++
  (tAnd [uf uOR] ++ tAnd [neg (A i), neg (Bf i), uf uOR] (-1)) ++ (tAnd [uf uORI] ++ tAnd [neg (A i), neg (imm i), uf uORI] (-1)) ++
  (tAnd [A i, neg (Bf i), uf uXOR] ++ tAnd [neg (A i), Bf i, uf uXOR]) ++
  (tAnd [A i, neg (imm i), uf uXORI] ++ tAnd [neg (A i), imm i, uf uXORI])

/-- shifts by multiples of four: left; right with zeros; right with the sign -/
def shL1U (i : ℕ) (op : ℕ) (sb : ℕ → Form) : List U :=
  cat 8 fun t => bif Nat.ble (4 * t) i then tAnd ([uf op, A (i - 4 * t)] ++ litsOf (row sb 2 3) t) else []
def shR1U (i : ℕ) (op : ℕ) (sb : ℕ → Form) : List U :=
  cat 8 fun t => bif Nat.blt (i + 4 * t) 32 then tAnd ([uf op, A (i + 4 * t)] ++ litsOf (row sb 2 3) t) else []
def shA1U (i : ℕ) (op : ℕ) (sb : ℕ → Form) : List U :=
  cat 8 fun t => tAnd ([uf op, bif Nat.blt (i + 4 * t) 32 then A (i + 4 * t) else A 31] ++ litsOf (row sb 2 3) t)

/-- the divisor's nibbles as numbers: nibble 0 carries the correction of a negative divisor -/
def bmF (j : ℕ) : Form := nib (d1 bpId) j ++ bif Nat.beq j 0 then dim sbId else []

def nodes12 : List Node :=
  stage2 eaBase eabId (eabId 16) 4 ++
  cat 4 (fun b => [⟨sdigId b, cat 8 fun r => tAnd [dim (selsId r), digF 1 r b], 0⟩]) ++
  cat 4 (fun b => [⟨ddigId b, cat 8 fun r => tAnd [dim (seldId r), digF 2 r b], 0⟩]) ++
  stage2 addBase rId coutId 8 ++
  cat 32 (fun i => [⟨logicId i, logicU i, 0⟩]) ++
  cat 32 (fun i => [⟨shLId i, shL1U i uSLL Bf ++ shL1U i uSLLI imm ++ tAnd [zbaF, A i], 0⟩]) ++
  cat 32 (fun i => [⟨shRId i, shR1U i uSRL Bf ++ shR1U i uSRLI imm, 0⟩]) ++
  cat 32 (fun i => [⟨shAId i, shA1U i uSRA Bf ++ shA1U i uSRAI imm, 0⟩]) ++
  cat 64 (fun m => [⟨mhiId (m / 8) (m % 8), catFrom (fun t => tGe (dim (mpId (m / 8) (m % 8))) (16 * t : ℕ) 0 225) 1 14, 0⟩]) ++
  cat 32 (fun i => [⟨ahiId i, cat 8 fun k => bif Nat.blt (i + 4 * (7 - k)) 32 then
    tAnd [kk k, A (i + 4 * (7 - k)), neg (dim saId)] ++ tAnd [kk k, neg (A (i + 4 * (7 - k))), dim saId] else [], 0⟩]) ++
  [⟨caId, cat 8 fun k => tAnd ([kk k, dim saId] ++ nots A 0 (4 * (7 - k))), 0⟩] ++
  cat 8 (fun i => [⟨nzbId i, tConst 1 ++ tAnd (nots (d1 bpId) (4 * i) (32 - 4 * i)) (-1), 0⟩]) ++
  cat 56 (fun m => [⟨dpId (m / 8) (m % 8), catFrom (fun v => tAnd (litsOf (four quo (4 * (m / 8))) v) v (bmF (m % 8))) 1 15, 0⟩]) ++
  catFrom (fun m => cat 8 fun b => bif (Nat.beq m 1 && Nat.blt 0 b) then [] else
    [⟨himId m b, catFrom (fun x =>
      let dd := m * x / 16 - m * (x - 1) / 16
      bif Nat.beq dd 0 then [] else tGe (bmF b) x 0 (bif Nat.beq b 0 then 16 else 15) dd) 1 (bif Nat.beq b 0 then 16 else 15), 0⟩]) 1 15 ++
  cat 32 (fun i => [⟨qsId i, tAnd [neg (dim sigmaId), quo i] ++ tAnd ([dim sigmaId, quo i] ++ nots quo 0 i) ++
    tAnd [dim sigmaId, neg (quo i)] ++ tAnd ([dim sigmaId, neg (quo i)] ++ nots quo 0 i) (-1), 0⟩]) ++
  [⟨f7Id, tAnd [uf uECALL] ++ tAnd [uf uECALL, dim a7oneId] (-1) ++ tAnd [uf uECALL, dim a7exitId] (-1), 0⟩]

/-! ### fourteenth sublayer: shifter, column sums, address tests, comparisons -/

/-- the effective address (the digit operations add theirs through a second adder) -/
def EA (i : ℕ) : Form := bif Nat.blt i 15 then rf i ++ dim (eabId i) else rf i

def shUpU (y : ℕ → ℕ) (i : ℕ) (op : ℕ) (sb : ℕ → Form) : List U :=
  cat 4 fun t => bif Nat.ble t i then tAnd ([uf op, dim (y (i - t))] ++ litsOf (row sb 0 2) t) else []
def shDownU (y : ℕ → ℕ) (fill : Bool) (i : ℕ) (op : ℕ) (sb : ℕ → Form) : List U :=
  cat 4 fun t => bif Nat.blt (i + t) 32 then tAnd ([uf op, dim (y (i + t))] ++ litsOf (row sb 0 2) t)
    else bif fill then tAnd ([uf op, dim (y 31)] ++ litsOf (row sb 0 2) t) else []

/-- the low nibble of a product -/
def loF (i j : ℕ) : Form := dim (mpId i j) ++ smul (-16) (dim (mhiId i j))
/-- the sum of the nibbles that belong to column `k` of the product -/
def colS (k : ℕ) : Form :=
  cat 8 (fun i => bif (Nat.ble i k && Nat.blt (k - i) 8) then loF i (k - i) else []) ++
  cat 8 (fun i => bif (Nat.ble (i + 1) k && Nat.blt (k - 1 - i) 8) then dim (mhiId i (k - 1 - i)) else [])
def colM (k : ℕ) : Form :=
  colS k ++ (bif Nat.ble 8 k then dim (mcaId (k - 8)) ++ dim (mcbId (k - 8)) else []) ++ (bif Nat.beq k 8 then dim plus1Id else [])
/-- the largest value of a column of the low half -/
def colMax (k : ℕ) : ℕ := 15 * (k + 1) + 14 * k
/-- the offsets that keep every column of a difference positive; together they are a multiple of 2^32 -/
def rmOff (k : ℕ) : ℕ := [16, 47, 77, 107, 137, 167, 197, 227].getD k 0
def remP (k : ℕ) : Form := nib A k ++ colS k
def remM (k : ℕ) : Form := nib A k ++ smul (-1) (colS k) ++ cst (rmOff k)

/-- the columns of the comparison `D - m * divisor`, with their offsets -/
def cOff (i : ℕ) : ℕ := [16, 47, 77, 107, 137, 167, 197, 227, 225, 193].getD i 0
def cLo (i : ℕ) : ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 7, 5].getD i 0
def cHi (i : ℕ) : ℕ := [32, 62, 92, 122, 152, 182, 212, 242, 225, 193].getD i 0
def dloF (a b : ℕ) : Form := dim (dpId a b) ++ smul (-16) (dim (dhiId a b))
def baseF (i : ℕ) : Form :=
  (bif Nat.blt i 8 then nib (d1 ahiId) i else []) ++ (bif Nat.beq i 0 then dim caId else []) ++
  cat 7 (fun a => (bif (Nat.ble (a + 1) i && Nat.blt (i - 1 - a) 8) then smul (-1) (dloF a (i - 1 - a)) else []) ++
    (bif (Nat.ble (a + 2) i && Nat.blt (i - 2 - a) 8) then smul (-1) (dim (dhiId a (i - 2 - a))) else []))
def himF (m b : ℕ) : Form := bif (Nat.beq m 1 && Nat.blt 0 b) then [] else dim (himId m b)
def lomF (m b : ℕ) : Form := smul m (bmF b) ++ smul (-16) (himF m b)
def cmpF (m i : ℕ) : Form :=
  baseF i ++ cst (cOff i) ++ (bif Nat.blt i 8 then smul (-1) (lomF m i) else []) ++
  (bif (Nat.ble 1 i && Nat.ble i 8) then smul (-1) (himF m (i - 1)) else [])

def btForms (k : ℕ) : List (Form × List Form) := [(nib (d1 wId) k ++ nib boff k, [branches])]

/-- the literals of "this address lies in the text buffer" -/
def tsel : List Form := EA 15 :: nots EA 11 4

def nodes14 : List Node :=
  [⟨bprodId, catFrom (fun v => tAnd (litsOf (row (d1 sdigId) 0 4) v) v (fromBits (row (d1 mclId) 0 4))) 1 15, 0⟩] ++
  cat 32 (fun i => [⟨shiftId i, shUpU shLId i uSLL Bf ++ shUpU shLId i uSLLI imm ++ shDownU shRId false i uSRL Bf ++
    shDownU shRId false i uSRLI imm ++ shDownU shAId true i uSRA Bf ++ shDownU shAId true i uSRAI imm ++
    catFrom (fun t => bif Nat.ble t i then tAnd [uf (uSH1ADD + t - 1), dim (shLId (i - t))] else []) 1 3, 0⟩]) ++
  cat 16 (fun k => [⟨mcId k, split (colM k) 0 255, 0⟩]) ++
  cat 8 (fun k => [⟨rpcId k, split (remP k) 0 (15 + colMax k), 0⟩]) ++
  cat 8 (fun k => [⟨rmcId k, split (remM k) (rmOff k - colMax k) (rmOff k + 15), 0⟩]) ++
  cat 4 (fun b => [⟨k0bId b, catFrom (fun v => bif Nat.beq (v / 2 ^ b % 2) 1 then
      tEq (cst 7 ++ smul (-1) (sum (row (d1 nzaId) 0 8)) ++ sum (row (d1 nzbId) 0 8)) v (-1) 15 1 [neg (dim bzId)] else []) 1 7 ++
    bif Nat.beq b 3 then tGe (cst 7 ++ smul (-1) (sum (row (d1 nzaId) 0 8)) ++ sum (row (d1 nzbId) 0 8)) 8 (-1) 15 1 [neg (dim bzId)] else [], 0⟩]) ++
  cat 56 (fun m => [⟨dhiId (m / 8) (m % 8), split (dim (dpId (m / 8) (m % 8))) 0 (bif Nat.beq (m % 8) 0 then 240 else 225), 0⟩]) ++
  catFrom (fun m => [⟨ccId m 0, split (cmpF m 0) (cLo 0) (cHi 0), 0⟩]) 1 15 ++
  cat 4 (stage1 btBase btForms 30) ++
  [⟨inRamId, tAnd (nots EA 15 17), 0⟩, ⟨inDromId, tAnd (nots EA 18 14 ++ [EA 17]), 0⟩, ⟨inTextId, tAnd (tsel ++ nots EA 16 16), 0⟩,
   ⟨sltId, tAnd [mdSUB, A 31, neg (Bf 31)] ++ tAnd [mdSUB, A 31, Bf 31, rf 31] ++ tAnd [mdSUB, neg (A 31), neg (Bf 31), rf 31] ++
     tAnd [mdSUBI, A 31, neg (imm 31)] ++ tAnd [mdSUBI, A 31, imm 31, rf 31] ++ tAnd [mdSUBI, neg (A 31), neg (imm 31), rf 31], 0⟩,
   ⟨sltuId, tAnd [mdSUB ++ mdSUBI, neg (dim coutId)], 0⟩, ⟨eqId, tAnd (nots rf 0 32), 0⟩,
   ⟨misldId, tAnd [anyOf [uLH, uLHU], EA 0] ++ tAnd [uf uLW, EA 0] ++ tAnd [uf uLW, neg (EA 0), EA 1], 0⟩,
   ⟨misstId, tAnd [uf uSH, EA 0] ++ tAnd [uf uSW, EA 0] ++ tAnd [uf uSW, neg (EA 0), EA 1], 0⟩]

/-! ### sixteenth sublayer: product digits, loads, merged stores, faults, branch decision -/

def mulForms (k : ℕ) : List (Form × List Form) :=
  let sub (e : Form) (c : ℕ → ℕ) : Form := e ++ smul (-16) (dim (c k)) ++ bif Nat.beq k 0 then [] else dim (c (k - 1))
  (sub (colM k) mcId, [mulAny]) ::
    bif Nat.blt k 8 then [(sub (remP k) rpcId, [remc, dim sigmaId]), (sub (remM k) rmcId, [remc, neg (dim sigmaId)])] else []

def zbaForms (k : ℕ) : List (Form × List Form) := [(nib (d1 shiftId) k ++ nib Bf k, [zbaF])]

/-- the digit of a comparison column after its carry is taken out -/
def cDig (m i : ℕ) : Form := cmpF m i ++ smul (-16) (dim (ccId m i))

/-- the two lane bits of an address -/
def lane (v : ℕ) : List Form := litsOf (row EA 0 2) v

def loadU (i : ℕ) : List U :=
  tAnd ([uf uLW, mem i, dim inRamId] ++ lane 0) ++
  cat 4 (fun k => bif Nat.blt i 8 then tAnd ([uf uLBU, mem (8 * k + i), dim inRamId] ++ lane k) ++ tAnd ([uf uLB, mem (8 * k + i), dim inRamId] ++ lane k)
    else tAnd ([uf uLB, mem (8 * k + 7), dim inRamId] ++ lane k)) ++
  cat 2 (fun h => bif Nat.blt i 16 then tAnd ([uf uLHU, mem (16 * h + i), dim inRamId] ++ lane (2 * h)) ++
      tAnd ([uf uLH, mem (16 * h + i), dim inRamId] ++ lane (2 * h))
    else tAnd ([uf uLH, mem (16 * h + 15), dim inRamId] ++ lane (2 * h)))

def mergeU (i : ℕ) : List U :=
  cat 4 (fun k => tAnd ([uf uSB, bif Nat.beq (i / 8) k then C (i - 8 * k) else mem i] ++ lane k)) ++
  cat 2 (fun h => tAnd ([uf uSH, bif Nat.beq (i / 16) h then C (i - 16 * h) else mem i] ++ lane (2 * h)))

def nodes16 : List Node :=
  cat 16 (stage1 mulBase mulForms 30) ++
  catFrom (fun m => catFrom (fun i => [⟨ccId m i, split (cmpF m i) (cLo i) (cHi i), 0⟩]) 1 9 ++ [⟨cpId m 0, tEq (cDig m 0) 15 0 15, 0⟩]) 1 15 ++
  cat 8 (stage1 zbaBase zbaForms 30) ++
  stage2 btBase btgtId btcoutId 4 ++
  cat 32 (fun i => [⟨ldId i, loadU i, 0⟩]) ++
  cat 4 (fun b => [⟨bnibId b, cat 4 fun k => tAnd ([uf uBLD, mem (8 * k + b), dim inRamId] ++ lane k), 0⟩]) ++
  [⟨isdigId, cat 4 fun k => tAnd ([uf uBSCAN] ++ lane k ++ litsOf (row mem (8 * k + 3) 5) 6) ++
    tAnd ([uf uBSCAN] ++ lane k ++ litsOf (row mem (8 * k + 1) 7) 28), 0⟩] ++
  cat 32 (fun i => [⟨mergeId i, mergeU i, 0⟩]) ++
  [⟨oorldId, tAnd [loadsF, neg (dim misldId)] ++ tAnd [loadsF, neg (dim misldId), dim inRamId] (-1) ++
     tAnd [loadsF, neg (dim misldId), dim inDromId] (-1) ++ tAnd [loadsF, neg (dim misldId), dim inTextId] (-1), 0⟩,
   ⟨oorstId, tAnd [storesF, neg (dim misstId)] ++ tAnd [storesF, neg (dim misstId), dim inRamId] (-1), 0⟩,
   ⟨takenId, tAnd [uf uBEQ, dim eqId] ++ tAnd [uf uBNE, neg (dim eqId)] ++ tAnd [uf uBLT, dim sltId] ++ tAnd [uf uBGE, neg (dim sltId)] ++
     tAnd [uf uBLTU, dim sltuId] ++ tAnd [uf uBGEU, neg (dim sltuId)], 0⟩]

/-! ### eighteenth sublayer: product, look-ahead of the comparisons, read-only data, digit results -/

/-- a comparison digit with the carry of the column below -/
def cSum (m i : ℕ) : Form := cDig m i ++ dim (ccId m (i - 1))
/-- its largest value -/
def cTop (i : ℕ) : ℕ := 15 + cHi (i - 1) / 16

def bnForms : List (Form × ℕ × List Form × (ℕ → ℕ) × (ℕ → ℕ)) :=
  let dv := fromBits (row (d1 ddigId) 0 4)
  let pv := dim bprodId
  let cin := fromBits (row pBD 4 4)
  [(dv ++ pv ++ cin, 165, [uf uBMAC, neg (Bf 6)], fun v => v % 10, fun v => v / 10),
   (pv ++ cin, 150, [uf uBMAC, Bf 6], fun v => v % 10, fun v => v / 10),
   (cst 150 ++ dv ++ smul (-1) pv ++ smul (-1) cin, 165, [uf uBMSB], fun v => v % 10, fun v => 15 - v / 10),
   (fromBits (row (d1 bnibId) 0 4), 15, [uf uBLD], fun v => min v 9, fun _ => 0)]

/-- bit `b` of `g z`, for an integer in `[0, hi]`, with literals -/
def fnBit (z : Form) (hi : ℕ) (g : ℕ → ℕ) (b : ℕ) (lits : List Form) : List U :=
  (bif Nat.beq (g 0 / 2 ^ b % 2) 1 then tAnd lits else []) ++ flips z 0 hi g hi b lits

def bnDig (b : ℕ) : List U := bnForms.foldr (fun x acc => fnBit x.1 x.2.1 x.2.2.2.1 b x.2.2.1 ++ acc) []
def bnCar (b : ℕ) : List U := bnForms.foldr (fun x acc => fnBit x.1 x.2.1 x.2.2.2.2 b x.2.2.1 ++ acc) []

def nodes18 : List Node :=
  stage2 mulBase mresId mcoutId 16 ++
  catFrom (fun m => catFrom (fun i => [⟨cgId m i, tGe (cSum m i) 16 0 (cTop i : ℕ), 0⟩, ⟨cpId m i, tEq (cSum m i) 15 0 (cTop i : ℕ), 0⟩]) 1 8 ++
    cat 2 (fun inc => [⟨cuId m inc, catFrom (fun θ =>
      let new := (θ + inc) % 16 / 8
      let old := (θ - 1 + inc) % 16 / 8
      bif Nat.beq new old then [] else tGe (cSum m 9) θ 0 (cTop 9 : ℕ) (bif Nat.beq new 1 then 1 else -1)) 1 (cTop 9), 0⟩])) 1 15 ++
  stage2 zbaBase zresId zcoutId 8 ++
  cat 32 (fun i => [⟨dbitId i, intBit (dromB (i / 8)) 255 (i % 8), 0⟩]) ++
  cat 4 (fun b => [⟨bdDigId b, bnDig b, 0⟩]) ++ cat 4 (fun b => [⟨bdCarId b, bnCar b, 0⟩]) ++
  [⟨f6Id, tAnd [uf uJALR, EA 1] ++ tAnd [uf uJALR, neg (EA 1)] ++ tAnd ([uf uJALR, neg (EA 1)] ++ nots EA 19 13 ++ [EA 18]) (-1) ++
    tAnd [uf uJAL, spare 6] ++ tAnd [dim takenId, spare 6], 0⟩]

/-! ### twentieth sublayer: signs of the comparisons, choice of the result, its size -/

/-- the generate bit of comparison nibble `j`; nibble 0 can never generate a carry -/
def cgF (m j : ℕ) : Form := bif Nat.beq j 0 then [] else dim (cgId m j)
def negU (m : ℕ) : List U :=
  tAnd [dim (cuId m 0)] ++ cat 9 fun j =>
    let src := cgF m j :: row (d1 (cpId m)) (j + 1) (8 - j)
    tAnd (src ++ [dim (cuId m 1)]) ++ tAnd (src ++ [dim (cuId m 0)]) (-1)

def addish : Form := anyOf [uADD, uADDI, uSUB]
def logicops : Form := anyOf [uAND, uANDI, uOR, uORI, uXOR, uXORI]
def shiftops : Form := anyOf [uSLL, uSLLI, uSRL, uSRLI, uSRA, uSRAI]
def sltish : Form := anyOf [uSLT, uSLTI]
def sltuish : Form := anyOf [uSLTU, uSLTIU]

/-- a byte or a halfword from bit `lo`, extended to 32 bits: with zeros (`none`) or with bit `s` -/
def ext (f : ℕ → Form) (lo n : ℕ) (s : Option ℕ) (i : ℕ) : Form :=
  bif Nat.blt i n then f (lo + i) else match s with
    | none => []
    | some s => f s

/-- the byte, halfword and word loads from one of the two read-only memories -/
def roLoads (f : ℕ → Form) (inside : ℕ) : List (List Form × (ℕ → Form)) :=
  cat 4 fun k =>
    [([uf uLBU, dim inside] ++ lane k, ext f (8 * k) 8 none), ([uf uLB, dim inside] ++ lane k, ext f (8 * k) 8 (some (8 * k + 7)))] ++
    bif Nat.beq (k % 2) 0 then
      [([uf uLHU, dim inside] ++ lane k, ext f (8 * k) 16 none), ([uf uLH, dim inside] ++ lane k, ext f (8 * k) 16 (some (8 * k + 15)))]
    else []

/-- the sources of the result: (literals that select it, its bits); an empty form is a bit that is always 0 -/
def srcs : List (List Form × (ℕ → Form)) :=
  [([addish], rf), ([uf uLUI], fun i => bif Nat.blt i 12 then [] else upper (i - 12)),
   ([uf uAUIPC], fun i => bif Nat.blt i 2 then [] else bif Nat.blt i 12 then dim (wId (i - 2)) else upper (i - 12)),
   ([uf uMISA], fun i => bif Nat.beq (0x40001100 / 2 ^ i % 2) 1 then cst 1 else []),
   ([logicops], d1 logicId), ([shiftops], d1 shiftId), ([loadsF, dim inRamId], d1 ldId), ([uf uMUL], d1 mresId),
   ([mulhs], fun i => dim (mresId (i + 32))), ([zbaF], d1 zresId), ([uf uLW, dim inDromId], d1 dbitId)] ++
  roLoads (d1 dbitId) inDromId ++ [([uf uLW, dim inTextId], tmem)] ++ roLoads tmem inTextId ++
  [([anyOf [uDIV, uDIVU]], d1 qsId), ([remc], d1 mresId)]

def valU (i : ℕ) : List U :=
  srcs.foldr (fun x acc => (match x.2 i with | [] => [] | b => tAnd (b :: x.1)) ++ acc) [] ++
  bif Nat.beq i 0 then tAnd [dim sltId, sltish] ++ tAnd [dim sltuId, sltuish] else []

/-- all bits from `lo` on are equal: the value fits into `lo + 1` bits -/
def fitsU (lo : ℕ) : List U :=
  srcs.foldr (fun x acc => tAnd (x.1 ++ row x.2 lo (32 - lo)) ++ tAnd (x.1 ++ nots x.2 lo (32 - lo)) ++ acc) [] ++ tAnd [sltish ++ sltuish]

def nodes20 : List Node :=
  catFrom (fun m => [⟨negId m, negU m, 0⟩]) 1 15 ++
  cat 32 (fun i => [⟨valId i, valU i, 0⟩]) ++ [⟨fits15Id, fitsU 14, 0⟩, ⟨fits30Id, fitsU 29, 0⟩]

end Chip
