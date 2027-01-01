/-
TM.Parse.Pack: the packed rows of the generated data modules of the added layers.

A layer is the joint paper's block data (`Cert.BlockData`, Cert.BlockChk): matrices as lists of rows (`Cert.RowSpec`: index,
optional veto exponent, sparse entries (index, bf16 bits)).  To keep the generated modules small, the sparse entries of a row are
stored in one natural number, 32 bits per entry (index * 65536 + bits, the first entry in the lowest bits), and unpacked by
`unpack`.  `row i e n P` is the row with index i, veto exponent e and the n entries packed in P.
-/
import Cert.BlockChk

namespace TM.Parse

/-- the n entries (index, bits) packed in P, 32 bits each, the first entry lowest -/
def unpack : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n + 1, P => (P % 4294967296 / 65536, P % 65536) :: unpack n (P / 4294967296)

/-- a packed row: index i, veto exponent e, the n entries packed in P -/
def row (i : Nat) (e : Option Int) (n P : Nat) : Cert.RowSpec := ⟨i, e, unpack n P⟩

theorem row_i (i : Nat) (e : Option Int) (n P : Nat) : (row i e n P).i = i := rfl

theorem row_vexp (i : Nat) (e : Option Int) (n P : Nat) : (row i e n P).vexp = e := rfl

theorem row_rest (i : Nat) (e : Option Int) (n P : Nat) : (row i e n P).rest = unpack n P := rfl

end TM.Parse
