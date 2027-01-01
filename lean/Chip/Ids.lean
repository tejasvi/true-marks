/-
Chip.Ids: the numbers of the circuit's values, in groups.
-/
import Chip.Gates

namespace Chip

/-! ### small helpers on forms -/

/-- the literals that are all 1 exactly when the bits spell `v` -/
def litsOf (bits : List Form) (v : ℕ) : List Form :=
  match bits with
  | [] => []
  | b :: bs => (bif Nat.beq (v % 2) 1 then b else neg b) :: litsOf bs (v / 2)

/-- the integer spelled by a list of bits, lowest first -/
def fromBits (bits : List Form) : Form :=
  match bits with
  | [] => []
  | b :: bs => b ++ smul 2 (fromBits bs)

/-- `n` forms `f lo, f (lo + 1), …` -/
def row (f : ℕ → Form) (lo n : ℕ) : List Form :=
  match n with
  | 0 => []
  | n + 1 => f lo :: row f (lo + 1) n

/-- nibble `k` of a bit vector -/
def nib (f : ℕ → Form) (k : ℕ) : Form := fromBits (row f (4 * k) 4)
/-- nibble `k` of the complement of a bit vector -/
def nibInv (f : ℕ → Form) (k : ℕ) : Form := cst 15 ++ smul (-1) (nib f k)

/-- concatenate `f lo, …, f (lo + n - 1)` -/
def catFrom {α : Type} (f : ℕ → List α) (lo : ℕ) (n : ℕ) : List α :=
  match n with
  | 0 => []
  | n + 1 => f lo ++ catFrom f (lo + 1) n

/-- concatenate `f 0, …, f (n - 1)` -/
def cat {α : Type} (n : ℕ) (f : ℕ → List α) : List α := catFrom f 0 n

/-- bit `j` of `g z` for an integer `z` in `[lo, hi]`, without its value at 0: one threshold gate at each of the points `1 … n` at which
the bit changes -/
def flips (z : Form) (lo hi : ℤ) (g : ℕ → ℕ) (n : ℕ) (j : ℕ) (lits : List Form) : List U :=
  cat n fun i =>
    let θ := i + 1
    let new := g θ / 2 ^ j % 2
    let old := g (θ - 1) / 2 ^ j % 2
    bif Nat.beq new old then [] else tGe z θ lo hi (bif Nat.beq new 1 then 1 else -1) lits

/-! ### values -/

def isV : Form := dim 1
def isF0 : Form := dim 2
def isF1 : Form := dim 3
def isF2 : Form := dim 4
def isJ : Form := dim 5
def isR : Form := dim 6
def isBYTE : Form := dim 7
def isFLT : Form := dim 8
def isHEX : Form := dim 9
def isQS : Form := dim 10
def isQD : Form := dim 11
def isBD : Form := dim 12
def isNT : Form := dim 13
def isST0 : Form := dim 14
def isST1 : Form := dim 15
def isSS0 : Form := dim 16
def isSS1 : Form := dim 17
def isHALT : Form := dim 18
def isGO : Form := dim 19
def isSC : Form := dim 20
/-- payload bits of a token, by family -/
def pV (i : ℕ) : Form := dim (21 + i)
def pF0 (i : ℕ) : Form := dim (36 + i)
def pF1 (i : ℕ) : Form := dim (51 + i)
def pF2 (i : ℕ) : Form := dim (66 + i)
def pJ (i : ℕ) : Form := dim (68 + i)
def pR (i : ℕ) : Form := dim (84 + i)
def pBYTE (i : ℕ) : Form := dim (100 + i)
def pQD (i : ℕ) : Form := dim (109 + i)
def pBD (i : ℕ) : Form := dim (116 + i)
/-- the token says that the next one is quotient digit `k` -/
def kk (k : ℕ) : Form := dim (124 + k)
/-- the token's own code, later the predicted code -/
def codeId (i : ℕ) : ℕ := 132 + i
def isText : Form := dim 153
def muF : Form := dim 154
def tauId : ℕ := 155
def isTCO : Form := dim 156
def isTCC : Form := dim 157
def anchorF (i : ℕ) : Form := dim (286 + i)
def xn : Form := dim 302
def xj : Form := dim 303
def xv : Form := dim 304
def cntId (m : ℕ) : ℕ := 305 + m
def jtId (m : ℕ) : ℕ := 368 + m
def vtId (m : ℕ) : ℕ := 434 + m
def running : Form := dim 437
def armed : Form := dim 438
def capwId : ℕ := 439
def xcap : Form := dim 440
def captId (m : ℕ) : ℕ := 441 + m
def wId (i : ℕ) : ℕ := 521 + i
def w1Id (i : ℕ) : ℕ := 537 + i
def ndId (v : ℕ) : ℕ := 554 + (v - 1)
def romB (k : ℕ) : Form := smul 256 (dim (562 + k))
/-- the operation marks, numbered as the operations are -/
def uopId (u : ℕ) : ℕ := 566 + u
def s0Id : ℕ := 625
def rbId (k j : ℕ) : ℕ := 626 + 8 * (k - 1) + j
def rdId (r : ℕ) : ℕ := 650 + (r - 1)
def rs1Id (r : ℕ) : ℕ := 681 + (r - 1)
def rs2Id (r : ℕ) : ℕ := 712 + (r - 1)
def linkId (i : ℕ) : ℕ := 743 + (i - 2)
/-- register read ports -/
def A (i : ℕ) : Form := dim (761 + i)
def Bf (i : ℕ) : Form := dim (793 + i)
def C (i : ℕ) : Form := dim (825 + i)
def quo (i : ℕ) : Form := dim (857 + i)
def jbinId (j : ℕ) : ℕ := 889 + j
def qrId (r : ℕ) : ℕ := 896 + r
def ltnId : ℕ := 1024
def eqnId : ℕ := 1025
def mclId (b : ℕ) : ℕ := 1026 + b
def seldId (r : ℕ) : ℕ := 1030 + r
def selsId (r : ℕ) : ℕ := 1038 + r
/-- blocks of six per nibble: generate, propagate, four digit bits -/
def gId (base k : ℕ) : ℕ := base + 6 * k
def pId (base k : ℕ) : ℕ := base + 6 * k + 1
def dId (base k b : ℕ) : ℕ := base + 6 * k + 2 + b
def eaBase : ℕ := 1046
def eabId (i : ℕ) : ℕ := 1070 + i
def digF (port r b : ℕ) : Form := dim (1087 + 32 * (port - 1) + 4 * r + b)
def sdigId (b : ℕ) : ℕ := 1151 + b
def ddigId (b : ℕ) : ℕ := 1155 + b
def bprodId : ℕ := 1159
def addBase : ℕ := 1160
def rId (i : ℕ) : ℕ := 1208 + i
def coutId : ℕ := 1240
def logicId (i : ℕ) : ℕ := 1241 + i
def shLId (i : ℕ) : ℕ := 1273 + i
def shRId (i : ℕ) : ℕ := 1305 + i
def shAId (i : ℕ) : ℕ := 1337 + i
def shiftId (i : ℕ) : ℕ := 1369 + i
def mpId (i j : ℕ) : ℕ := 1401 + 8 * i + j
def mcaId (j : ℕ) : ℕ := 1465 + j
def mcbId (j : ℕ) : ℕ := 1473 + j
def plus1Id : ℕ := 1481
def mhiId (i j : ℕ) : ℕ := 1482 + 8 * i + j
def saId : ℕ := 1546
def sbId : ℕ := 1547
def bzId : ℕ := 1548
def sigmaId : ℕ := 1549
def mcId (k : ℕ) : ℕ := 1550 + k
def rpcId (k : ℕ) : ℕ := 1566 + k
def rmcId (k : ℕ) : ℕ := 1574 + k
def mulBase : ℕ := 1582
def mresId (i : ℕ) : ℕ := 1678 + i
def mcoutId : ℕ := 1742
def sdId (i : ℕ) : ℕ := 1743 + i
def bpId (i : ℕ) : ℕ := 1775 + i
def nzaId (i : ℕ) : ℕ := 1807 + i
def ahiId (i : ℕ) : ℕ := 1815 + i
def caId : ℕ := 1847
def nzbId (i : ℕ) : ℕ := 1848 + i
def k0bId (b : ℕ) : ℕ := 1856 + b
def dpId (a b : ℕ) : ℕ := 1860 + 16 * a + 2 * b
def dhiId (a b : ℕ) : ℕ := 1861 + 16 * a + 2 * b
/-- the carry of nibble `b` of `m` times the divisor; for `m = 1` only nibble 0 has one -/
def himId (m b : ℕ) : ℕ := bif Nat.beq m 1 then 1972 else 1973 + 8 * (m - 2) + b
/-- the values of the comparison for the multiple `m`: ten carries, then the generate and propagate bits (nibble 0 has only a propagate
bit), two sign candidates and the sign, 30 in all -/
def cBase (m : ℕ) : ℕ := 2085 + 30 * (m - 1)
def ccId (m i : ℕ) : ℕ := cBase m + i
def cpId (m i : ℕ) : ℕ := bif Nat.beq i 0 then cBase m + 10 else cBase m + 12 + 2 * (i - 1)
def cgId (m i : ℕ) : ℕ := cBase m + 11 + 2 * (i - 1)
def cuId (m inc : ℕ) : ℕ := cBase m + 27 + inc
def negId (m : ℕ) : ℕ := cBase m + 29
def qsId (i : ℕ) : ℕ := 2535 + i
def zbaBase : ℕ := 2567
def zresId (i : ℕ) : ℕ := 2615 + i
def zcoutId : ℕ := 2647
def btBase : ℕ := 2648
def btgtId (i : ℕ) : ℕ := 2672 + i
def btcoutId : ℕ := 2688
def mem (i : ℕ) : Form := dim (2689 + i)
def dromB (k : ℕ) : Form := smul 256 (dim (2721 + k))
def dbitId (i : ℕ) : ℕ := 2725 + i
def tmem (i : ℕ) : Form := dim (2757 + i)
def inRamId : ℕ := 2789
def inDromId : ℕ := 2790
def inTextId : ℕ := 2791
def ldId (i : ℕ) : ℕ := 2792 + i
def bnibId (b : ℕ) : ℕ := 2824 + b
def isdigId : ℕ := 2828
def bdDigId (b : ℕ) : ℕ := 2829 + b
def bdCarId (b : ℕ) : ℕ := 2833 + b
def mergeId (i : ℕ) : ℕ := 2837 + i
def sltId : ℕ := 2869
def sltuId : ℕ := 2870
def eqId : ℕ := 2871
def a7oneId : ℕ := 2872
def a7exitId : ℕ := 2873
def misldId : ℕ := 2874
def misstId : ℕ := 2875
def oorldId : ℕ := 2876
def oorstId : ℕ := 2877
def f0Id : ℕ := 2878
def f1Id : ℕ := 2879
def f7Id : ℕ := 2880
def valId (i : ℕ) : ℕ := 2881 + i
def fits15Id : ℕ := 2913
def fits30Id : ℕ := 2914
def takenId : ℕ := 2915
def f6Id : ℕ := 2916
def ownerId : ℕ := 2917

/-! ### operations, numbered as in the machine's code memory -/

def uILLEGAL := 0
def uLUI := 1
def uAUIPC := 2
def uMISA := 3
def uADDI := 4
def uSLTI := 5
def uSLTIU := 6
def uXORI := 7
def uORI := 8
def uANDI := 9
def uSLLI := 10
def uSRLI := 11
def uSRAI := 12
def uADD := 13
def uSUB := 14
def uSLL := 15
def uSLT := 16
def uSLTU := 17
def uXOR := 18
def uSRL := 19
def uSRA := 20
def uOR := 21
def uAND := 22
def uLB := 23
def uLH := 24
def uLW := 25
def uLBU := 26
def uLHU := 27
def uSB := 28
def uSH := 29
def uSW := 30
def uBEQ := 31
def uBNE := 32
def uBLT := 33
def uBGE := 34
def uBLTU := 35
def uBGEU := 36
def uJAL := 37
def uJALR := 38
def uECALL := 39
def uEBREAK := 40
def uFENCE := 41
def uMUL := 42
def uMULH := 43
def uMULHSU := 44
def uMULHU := 45
def uDIV := 46
def uDIVU := 47
def uREM := 48
def uREMU := 49
def uSH1ADD := 50
def uSH2ADD := 51
def uSH3ADD := 52
def uBMAC := 53
def uBMSB := 54
def uBLD := 55
def uBGET := 56
def uBPRD := 57
def uBSCAN := 58

/-- the code of an operation in the machine's code memory: the own operations start at 64 -/
def uCode (u : ℕ) : ℕ :=
  bif Nat.blt u 53 then u else bif Nat.beq u 53 then 64 else bif Nat.beq u 54 then 65 else bif Nat.beq u 55 then 66
  else bif Nat.beq u 56 then 67 else bif Nat.beq u 57 then 68 else 69

/-- the mark of one operation -/
def uf (u : ℕ) : Form := dim (uopId u)
/-- the sum of the marks of several operations -/
def anyOf (us : List ℕ) : Form := us.map fun u => (uopId u, 1)

end Chip
