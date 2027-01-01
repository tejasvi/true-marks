/-
TM.Parse.Sem.Chain: the block data of the parse layers 1-9 of the true-marks file, in the indexing of TM.Parse.IntChain
(`Bs l` is layer l + 1): BsQ 0 .. BsQ 8 are TM.Parse.Data.L01.B .. L09.B (lemma P; the assembly of P2/P3 with P5 uses it).
-/
import TM.Parse.Data.L01
import TM.Parse.Data.L02
import TM.Parse.Data.L03
import TM.Parse.Data.L04
import TM.Parse.Data.L05
import TM.Parse.Data.L06
import TM.Parse.Data.L07
import TM.Parse.Data.L08
import TM.Parse.Data.L09

namespace TM.Parse.Sem

/-- the block data of layer l + 1, l = 0..8 (layer 9 again beyond) -/
def BsQ : ℕ → Cert.BlockData
  | 0 => Data.L01.B
  | 1 => Data.L02.B
  | 2 => Data.L03.B
  | 3 => Data.L04.B
  | 4 => Data.L05.B
  | 5 => Data.L06.B
  | 6 => Data.L07.B
  | 7 => Data.L08.B
  | _ => Data.L09.B

end TM.Parse.Sem
