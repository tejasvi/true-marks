/-
VC.TemplateBGateChk: the kernel check of the read layer's class gates over the rows of an embedding table, written for Lean's
kernel (core Lean only, no Mathlib, no native code), in the style of Cert.Check, with the kernel's own arithmetic functions
(Nat.add, Nat.mul, Nat.div, Nat.mod, Nat.pow, Nat.beq, Nat.ble; about twice as fast as the notation, which the kernel unfolds
through its instances every time).  A row is one natural number, entry c the 16-bit field c (the bfloat16 bits).  Per row the check
forms once the sum of the squares of the row's entries (`sqRow`, binary splitting as Cert.Check.go, units of 2^-266) and, per column
set, the set's fields packed into a small number (`packCols`).  A class gate of a set lists 16 terms: the index of its column in the
set, |j|, the sign of j, and the shift u - ue >= 0, so that its effective weight on the normalised entry is the whole number
Lam = j 2^(u - ue).  With N = Σ Lam E[c] and P = Σ |Lam E[c]| (units of 2^-133), the gate passes the row if X = 2^15 N + 385 P is
at most 0, or X^2 2^50 n 10^6 <= Bs^2 (Q 10^6 + n 2^266), which says (VC.TemplateBGate) that (N + κ P) / ρ <= Bs / 2^40 with
κ = 385 / 2^15 and ρ the root mean square of the row with eps >= 10^-6.  The row of the class's own token is not tested here.
-/
import Cert.Check

namespace VC.TB

/-- the size of a bfloat16 bit pattern in units of 2^-133 (Cert.magOf) -/
def magR (b : Nat) : Nat :=
  cond (Nat.beq (Nat.mod (Nat.div b 128) 256) 0) (Nat.mod b 128)
    (Nat.mul (Nat.add 128 (Nat.mod b 128)) (Nat.pow 2 (Nat.sub (Nat.mod (Nat.div b 128) 256) 1)))

/-- the squares of the magnitudes of the 2^k fields of P (units of 2^-266) -/
def sqGo : Nat → Nat → Nat
  | 0, P => Nat.mul (magR (Nat.mod P 65536)) (magR (Nat.mod P 65536))
  | k+1, P => Nat.add (sqGo k (Nat.mod P (Nat.pow 2 (Nat.mul 16 (Nat.pow 2 k)))))
      (sqGo k (Nat.div P (Nat.pow 2 (Nat.mul 16 (Nat.pow 2 k)))))

/-- n chunks of 256 fields -/
def sqRow : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, P => Nat.add (sqGo 8 (Nat.mod P (Nat.pow 2 4096))) (sqRow n (Nat.div P (Nat.pow 2 4096)))

/-- the fields `cols` of P, packed: field i of the result is field `cols[i]` of P -/
def packCols (P : Nat) : List Nat → Nat
  | [] => 0
  | c :: cs => Nat.add (Nat.mod (Nat.div P (Nat.pow 2 (Nat.mul 16 c))) 65536) (Nat.mul (Nat.pow 2 16) (packCols P cs))

/-- one term of a class gate: the index of its column in the column set, |j|, the sign of j, and the shift u - ue >= 0 -/
structure GTerm where
  idx : Nat
  jabs : Nat
  jneg : Bool
  sh : Nat

/-- one class gate of a column set: its token, its terms, its bound constant Bs (the bound Bs / 2^40) -/
structure GSpec where
  tok : Nat
  terms : List GTerm
  bs : Nat

/-- the positive and the negative part of N = Σ |j| mag 2^sh (units of 2^-133), from the packed fields Pc of the column set:
a product is negative when the sign bit of the entry differs from the sign of j -/
def accTerms (Pc : Nat) : List GTerm → Nat × Nat
  | [] => (0, 0)
  | t :: ts =>
    let r := accTerms Pc ts
    let b := Nat.mod (Nat.div Pc (Nat.pow 2 (Nat.mul 16 t.idx))) 65536
    let x := Nat.mul (Nat.mul t.jabs (magR b)) (Nat.pow 2 t.sh)
    cond (Nat.beq (Nat.div b 32768) (cond t.jneg 0 1)) (r.1, Nat.add r.2 x) (Nat.add r.1 x, r.2)

/-- **the check of one class gate on a row** with the sum of squares Q (row length n, eps = 1 / 10^6):
X = 2^15 N + 385 P = (2^15 + 385) Npos - (2^15 - 385) Nneg is at most 0, or X^2 2^50 n 10^6 <= Bs^2 (Q 10^6 + n 2^266) -/
def gateChk (n Q Pc : Nat) (g : GSpec) : Bool :=
  let a := accTerms Pc g.terms
  let xp := Nat.mul 33153 a.1
  let xn := Nat.mul 32383 a.2
  Nat.ble xp xn || Nat.ble (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.sub xp xn) (Nat.sub xp xn)) (Nat.pow 2 50)) n) 1000000)
    (Nat.mul (Nat.mul g.bs g.bs) (Nat.add (Nat.mul Q 1000000) (Nat.mul n (Nat.pow 2 266))))

/-- the check of the row number t (packed P): for every column set (columns, gates), every gate whose token is not t -/
def gateRowChk (n : Nat) (sets : List (List Nat × List GSpec)) (t P : Nat) : Bool :=
  let Q := sqRow (Nat.div n 256) P
  sets.all fun s => s.2.all fun g => Nat.beq g.tok t || gateChk n Q (packCols P s.1) g

/-- the rows of a list, the first one with number b; rows whose number is in `skip` are not checked -/
def gateAllFrom (n : Nat) (sets : List (List Nat × List GSpec)) (skip : List Nat) : Nat → List Nat → Bool
  | _, [] => true
  | b, P :: Ps => (skip.contains b || gateRowChk n sets b P) && gateAllFrom n sets skip (b + 1) Ps

/-- the term indices of every gate lie in its column set -/
theorem idx_of_chk {sets : List (List Nat × List GSpec)}
    (h : sets.all (fun s => s.2.all fun g => g.terms.all fun x => decide (x.idx < s.1.length)) = true) :
    ∀ s ∈ sets, ∀ g ∈ s.2, ∀ x ∈ g.terms, x.idx < s.1.length := by
  intro s hs g hg x hx
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  exact h s hs g hg x hx

theorem gateAllFrom_append (n : Nat) (sets : List (List Nat × List GSpec)) (skip : List Nat) :
    ∀ (L1 L2 : List Nat) (b : Nat), gateAllFrom n sets skip b (L1 ++ L2) =
      (gateAllFrom n sets skip b L1 && gateAllFrom n sets skip (b + L1.length) L2)
  | [], L2, b => by simp [gateAllFrom]
  | P :: Ps, L2, b => by
    simp only [List.cons_append, gateAllFrom, List.length_cons]
    rw [gateAllFrom_append n sets skip Ps L2 (b + 1), Bool.and_assoc,
      show b + 1 + Ps.length = b + (Ps.length + 1) by omega]

end VC.TB
