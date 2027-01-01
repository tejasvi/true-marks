/-
TM.System1.Line: the parsed line of System 1 (FORMAT.md version 1.0, section 4), shared by the checker of System 1 (TM.System1)
and the interface between the layer groups (TM.Interface).  The types are those of the System 1 checker, word for word.  Frozen
together with TM.Interface: a change is a new version of both.
-/
import Mathlib

namespace TM.System1

/-- an operand: a name or a number as written -/
inductive Operand (Name : Type)
  | name (n : Name)
  | num (k : ℕ)
  deriving DecidableEq

/-- the sign in front of a later part of a sum -/
inductive Sign
  | plus
  | minus
  deriving DecidableEq

/-- **a parsed line**, one constructor per form of FORMAT.md section 4; x is the first NAME (the defined name, or the first name
of a relation):
* `given x v`: x = v;
* `product x a b v`: x = a * b = v;  `exactDiv x a b v`: x = a / b = v;
* `divRem x a b q r`: x = a // b = q, r (quotient, then remainder);  `remDiv x a b r q`: x = a % b = r, q (remainder, then
  quotient);
* `sum x p more v`: x = p S2 P2 S3 P3 ... = v, with the later parts and their signs in `more`;
* `less x a`: x < a;  `greater x a`: x > a;  `equal x y`: x = y (two names). -/
inductive Line (Name : Type)
  | given (x : Name) (v : ℕ)
  | product (x : Name) (a b : Operand Name) (v : ℕ)
  | exactDiv (x : Name) (a b : Operand Name) (v : ℕ)
  | divRem (x : Name) (a b : Operand Name) (q r : ℕ)
  | remDiv (x : Name) (a b : Operand Name) (r q : ℕ)
  | sum (x : Name) (p : Operand Name) (more : List (Sign × Operand Name)) (v : ℕ)
  | less (x : Name) (a : Operand Name)
  | greater (x : Name) (a : Operand Name)
  | equal (x y : Name)

end TM.System1
