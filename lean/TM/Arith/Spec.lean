/-
TM.Arith.Spec: what layers 13, 14 and 15 compute at a MARK, as whole-number functions of the interface codes
(a/arith/DESIGN_ARITH.md sections 4-6 and cert_arith.py).  Codes: column c of the MARK row holds z c 2^-14.
* the fields (slots 0..13, V1, V2), their digits, values, digit groups and lengths (`digZ`, `valZ`, `grpZ`, `tZ`);
* A1 (layer 13): its outputs at their columns (`a1list`), every one 0 when wf = 0 (the wf guard);
* A2 (layer 14): its outputs from the codes after A1 (`a2list`);
* A3 (layer 15): the gate of each AND unit (`a3gate`), and the vector the layer writes, in units of 2^49 (`a3vec`);
* the codes of a line the interface holds (`IfaceZ`) and of one it does not hold (`MalZ`).
The machine side (TM.Arith.Layer13 .. Layer15) proves that the layers compute exactly these functions; the semantic chain
(the codes of a parsed line give max(a3gate, 0) = 1 exactly for the unit of verdict1) is proven on these definitions.
-/
import TM.Arith.Ramp
import TM.Arith.Numbers
import TM.Arith.Data.Cols

open scoped BigOperators

namespace TM.Arith

open TM TM.System1 TM.Arith.Data

/-! ## Fields, digits, values -/

/-- a field of the interface: a slot, V1 or V2 -/
inductive Fld
  | slot (s : Fin 14)
  | v1
  | v2

/-- the column of bit k of digit j of a field -/
def Fld.bitCol : Fld → Fin 9 → Fin 4 → ℕ
  | .slot s => cBit s
  | .v1 => cV1
  | .v2 => cV2

/-- digit j of field F at the codes z: 1, 2, 4, 8 times its four bits (0 for j >= 9) -/
def digZ (z : ℕ → ℤ) (F : Fld) (j : ℕ) : ℤ :=
  if h : j < 9 then
    z (F.bitCol ⟨j, h⟩ 0) + 2 * z (F.bitCol ⟨j, h⟩ 1) + 4 * z (F.bitCol ⟨j, h⟩ 2) + 8 * z (F.bitCol ⟨j, h⟩ 3)
  else 0

/-- the number field F holds at the codes z -/
def valZ (z : ℕ → ℤ) (F : Fld) : ℤ := ∑ j ∈ Finset.range 9, 10 ^ j * digZ z F j

/-- digit group g of F: digits 2g and 2g + 1 (group 4: digit 8) -/
def grpZ (z : ℕ → ℤ) (F : Fld) (g : ℕ) : ℤ := digZ z F (2 * g) + 10 * digZ z F (2 * g + 1)

/-- the length t of F: the number of j = 1..8 such that a digit at j or above is not 0 -/
def tZ (z : ℕ → ℤ) (F : Fld) : ℤ := ∑ j ∈ Finset.range 8, min (∑ i ∈ Finset.Ico (j + 1) 9, digZ z F i) 1

/-- half the modulus: (m - 1) / 2 -/
def hM (m : ℕ) : ℤ := ((m : ℤ) - 1) / 2

/-! ## Layer 13 (A1) -/

/-- wf and the form flags at the codes -/
def wfZ (z : ℕ → ℤ) : ℤ := z cWF
def formZ (z : ℕ → ℤ) (f : Form) : ℤ := z (cForm f)

/-- slot s is used: its name flag plus its number flag -/
def usedZ (z : ℕ → ℤ) (s : Fin 14) : ℤ := z (cName s) + z (cNumber s)

/-- x_B: bit b of bal_m(B) + h, B the number of slot 2 -/
def a1xB (z : ℕ → ℤ) (m b : ℕ) : ℤ := wfZ z * (if (balZ m (valZ z (.slot 2)) + hM m).toNat.testBit b then 1 else 0)

/-- x_X: bal(A) for a product, bal(V1) for an exact division or //, bal(V2) for % -/
def a1xX (z : ℕ → ℤ) (m : ℕ) : ℤ :=
  wfZ z * (formZ z .product * balZ m (valZ z (.slot 1)) + (formZ z .exact + formZ z .quot) * balZ m (valZ z .v1) +
    formZ z .rem * balZ m (valZ z .v2))

/-- x_L: -bal(V1) for a product, -bal(A) for an exact division, bal(V2) - bal(A) for //, bal(V1) - bal(A) for % -/
def a1xL (z : ℕ → ℤ) (m : ℕ) : ℤ :=
  wfZ z * ((-formZ z .exact - formZ z .quot - formZ z .rem) * balZ m (valZ z (.slot 1)) +
    (formZ z .rem - formZ z .product) * balZ m (valZ z .v1) + formZ z .quot * balZ m (valZ z .v2))

/-- zs: the signed sum of the balanced residues of the parts minus that of V1 -/
def a1zs (z : ℕ → ℤ) (m : ℕ) : ℤ :=
  wfZ z * (usedZ z 1 * balZ m (valZ z (.slot 1)) +
    ∑ s ∈ Finset.univ.filter (fun s : Fin 14 => 2 ≤ s.val), (usedZ z s - 2 * z (cMinus s)) * balZ m (valZ z (.slot s)) -
    balZ m (valZ z .v1))

/-- the length of a field -/
def a1t (z : ℕ → ℤ) (F : Fld) : ℤ := wfZ z * tZ z F

/-- B = 0: the digits of slot 2 add up to 0 -/
def a1zB (z : ℕ → ℤ) : ℤ := wfZ z * (if ∑ i ∈ Finset.range 9, digZ z (.slot 2) i = 0 then 1 else 0)

/-- the comparison flags of group g: G_g(U) < G_g(W), G_g(U) = G_g(W) -/
def a1lt (z : ℕ → ℤ) (U W : Fld) (g : ℕ) : ℤ := wfZ z * (if grpZ z U g - grpZ z W g < 0 then 1 else 0)
def a1eq (z : ℕ → ℤ) (U W : Fld) (g : ℕ) : ℤ := wfZ z * (if grpZ z U g - grpZ z W g = 0 then 1 else 0)

/-- the comparison pairs: (V2, s2), (V1, s2), (s0, s1), with their columns -/
def cmpPairs : List (Fld × Fld × List (ℕ × ℕ)) :=
  [(.v2, .slot 2, colCmpV2s2), (.v1, .slot 2, colCmpV1s2), (.slot 0, .slot 1, colCmps0s1)]

/-- **what layer 13 writes**: (column, code) for every output of A1 -/
def a1list (z : ℕ → ℤ) : LinZ :=
  ((List.range 8).flatMap fun i =>
      (List.range (colXB.getD i []).length).map fun b => ((colXB.getD i []).getD b 0, a1xB z (mods.getD i 0) b)) ++
    ((List.range 8).map fun i => (colXX.getD i 0, a1xX z (mods.getD i 0))) ++
    ((List.range 8).map fun i => (colXL.getD i 0, a1xL z (mods.getD i 0))) ++
    ((List.range 8).map fun i => (colZS.getD i 0, a1zs z (mods.getD i 0))) ++
    [(colTs1, a1t z (.slot 1)), (colTs2, a1t z (.slot 2)), (colTV1, a1t z .v1), (colTV2, a1t z .v2), (colZB, a1zB z)] ++
    (cmpPairs.flatMap fun P => (List.range 5).flatMap fun g =>
      [((P.2.2.getD g (0, 0)).1, a1lt z P.1 P.2.1 g), ((P.2.2.getD g (0, 0)).2, a1eq z P.1 P.2.1 g)])

/-- the codes after layer 13: the interface codes and A1's outputs (A1 writes into columns that hold 0) -/
def z1 (z : ℕ → ℤ) : ℕ → ℤ := fun c => z c + LinZ.coef (a1list z) c

/-! ## Layer 14 (A2) -/

/-- the x_B code of modulus number i: its bits with weights 2^b -/
def xBcode (y : ℕ → ℤ) (i : ℕ) : ℤ :=
  ((List.range (colXB.getD i []).length).map fun b => 2 ^ b * y ((colXB.getD i []).getD b 0)).sum

/-- the product test of modulus number i (m = mods i, h = hM m): the group r with x_B code r + h writes
[m | r x_X + x_L] -/
def a2tp (y : ℕ → ℤ) (i : ℕ) : ℤ :=
  ((List.range (2 * (hM (mods.getD i 0)).toNat + 1)).map fun k =>
    let r : ℤ := (k : ℤ) - hM (mods.getD i 0)
    if xBcode y i = r + hM (mods.getD i 0) then
      (if (r * y (colXX.getD i 0) + y (colXL.getD i 0)) % (mods.getD i 0 : ℤ) = 0 then 1 else 0)
    else 0).sum

/-- the sum test of modulus number i: [m | zs] -/
def a2ts (y : ℕ → ℤ) (i : ℕ) : ℤ := if y (colZS.getD i 0) % (mods.getD i 0 : ℤ) = 0 then 1 else 0

/-- LT of a comparison pair: the sum over the groups g of the AND of lt_g and eq_g' for g' > g -/
def a2LT (y : ℕ → ℤ) (cols : List (ℕ × ℕ)) : ℤ :=
  ((List.range 5).map fun g =>
    if y (cols.getD g (0, 0)).1 + ((List.range 5).filter (g < ·)).foldl (fun a g' => a + y (cols.getD g' (0, 0)).2) 0
        ≥ 1 + (4 - g : ℕ) then 1 else 0).sum

/-- GT of (s0, s1): the sum over the groups g of the AND of gt_g = 1 - lt_g - eq_g and eq_g' for g' > g -/
def a2GT (y : ℕ → ℤ) (cols : List (ℕ × ℕ)) : ℤ :=
  ((List.range 5).map fun g =>
    if -y (cols.getD g (0, 0)).1 - y (cols.getD g (0, 0)).2 +
        ((List.range 5).filter (g < ·)).foldl (fun a g' => a + y (cols.getD g' (0, 0)).2) 0 ≥ ((4 - g : ℕ) : ℤ)
      then 1 else 0).sum

/-- EQ of (s0, s1): the AND of eq_0 .. eq_4 -/
def a2EQ (y : ℕ → ℤ) (cols : List (ℕ × ℕ)) : ℤ :=
  if ((List.range 5).foldl (fun a g => a + y (cols.getD g (0, 0)).2) 0) ≥ 5 then 1 else 0

/-- a cut: [t_X + t_B >= 9] -/
def a2cut (y : ℕ → ℤ) (cX : ℕ) : ℤ := if y cX + y colTs2 ≥ 9 then 1 else 0

/-- **what layer 14 writes**: (column, code) for every output of A2 -/
def a2list (y : ℕ → ℤ) : LinZ :=
  ((List.range 8).map fun i => (colTP.getD i 0, a2tp y i)) ++
    ((List.range 8).map fun i => (colTS.getD i 0, a2ts y i)) ++
    [(colLTV2s2, a2LT y colCmpV2s2), (colLTV1s2, a2LT y colCmpV1s2), (colLTs0s1, a2LT y colCmps0s1),
     (colGTs0s1, a2GT y colCmps0s1), (colEQs0s1, a2EQ y colCmps0s1),
     (colCutP, a2cut y colTs1), (colCutE, a2cut y colTV1), (colCutR, a2cut y colTV2)]

/-- the codes after layer 14 -/
def z2 (z : ℕ → ℤ) : ℕ → ℤ := fun c => z1 z c + LinZ.coef (a2list (z1 z)) c

/-! ## Layer 15 (A3) -/

/-- the AND units of layer 15 (besides the constant NO unit) -/
inductive A3U
  | given
  | yes (f : Form)

/-- the forms of the YES units, in the order of the layer -/
def yesForms : List Form := [.product, .exact, .quot, .rem, .sum, .lt, .gt, .eq]

/-- the sum of the form flags other than f -/
def otherForms (y : ℕ → ℤ) (f : Form) : ℤ :=
  ([Form.given, .product, .exact, .quot, .rem, .sum, .lt, .gt, .eq].filter (· ≠ f)).foldl (fun a f' => a + y (cForm f')) 0

/-- every later name slot has its record: the sum over s = 1..13 of found_s - name_s -/
def namesZ (y : ℕ → ℤ) : ℤ := ((List.finRange 14).filter (1 ≤ ·.val)).foldl (fun a s => a + y (cFound s) - y (cName s)) 0

/-- the sum of a code over the eight moduli -/
def sum8 (y : ℕ → ℤ) (cs : List ℕ) : ℤ := cs.foldl (fun a c => a + y c) 0

/-- **the gate of an AND unit of layer 15**, divided by 128 (a/arith/cert_tables.json, layer A3) -/
def a3gate (y : ℕ → ℤ) : A3U → ℤ
  | .given => y (cForm .given) - otherForms y .given - y (cFound 0) + 17 * y cWF - 17
  | .yes .product => y (cForm .product) - otherForms y .product - y (cFound 0) + namesZ y - y colCutP + sum8 y colTP +
      17 * y cWF - 25
  | .yes .exact => y (cForm .exact) - otherForms y .exact - y (cFound 0) + namesZ y - y colCutE - y colZB +
      sum8 y colTP + 17 * y cWF - 25
  | .yes .quot => y (cForm .quot) - otherForms y .quot - y (cFound 0) + namesZ y - y colCutE + y colLTV2s2 +
      sum8 y colTP + 17 * y cWF - 26
  | .yes .rem => y (cForm .rem) - otherForms y .rem - y (cFound 0) + namesZ y - y colCutR + y colLTV1s2 +
      sum8 y colTP + 17 * y cWF - 26
  | .yes .sum => y (cForm .sum) - otherForms y .sum - y (cFound 0) + namesZ y + sum8 y colTS + 17 * y cWF - 25
  | .yes .lt => y (cForm .lt) - otherForms y .lt + y (cFound 0) + namesZ y + y colLTs0s1 + 17 * y cWF - 19
  | .yes .gt => y (cForm .gt) - otherForms y .gt + y (cFound 0) + namesZ y + y colGTs0s1 + 17 * y cWF - 19
  | .yes .eq => y (cForm .eq) - otherForms y .eq + y (cFound 0) + namesZ y + y colEQs0s1 + 17 * y cWF - 19
  | .yes .given => 0

/-- the units of layer 15 in the order of the layer: NO (constant), GIVEN, the YES units -/
def a3units : List A3U := .given :: yesForms.map A3U.yes

/-- the verdict of an AND unit -/
def A3U.verdict : A3U → Verdict
  | .given => .given
  | .yes _ => .yes

/-- **what layer 15 writes**, in units of 2^49: u_NO plus (u_v - u_NO) max(gate, 0) for each AND unit -/
def a3vec (y : ℕ → ℤ) (c : Fin dq) : ℤ :=
  uVec .no c + (a3units.map fun u => (uVec u.verdict c - uVec .no c) * max (a3gate y u) 0).sum

/-! ## The codes at a MARK -/

/-- the codes of the line L with the look-ups lk (the integer form of `IfaceCodes`) -/
structure IfaceZ (L : Line Nm) (lk : Fin 14 → Option ℕ) (z : ℕ → ℤ) : Prop where
  wf : z cWF = 1
  form : ∀ f, z (cForm f) = if lineForm L = f then 1 else 0
  name : ∀ s, z (cName s) = if (match lineSlot L s with | some (.name _) => true | _ => false) then 1 else 0
  number : ∀ s, z (cNumber s) = if (match lineSlot L s with | some (.num _) => true | _ => false) then 1 else 0
  found : ∀ s, z (cFound s) = if (match lineSlot L s with | some (.name _) => (lk s).isSome | _ => false) then 1 else 0
  minus : ∀ s, 2 ≤ s.val → z (cMinus s) = if lineMinus L s then 1 else 0
  bit : ∀ s j k, z (cBit s j k) = if (match lineSlot L s with
    | some (.num n) => bcd n j k
    | some (.name _) => bcd ((lk s).getD 0) j k
    | none => false) then 1 else 0
  v1 : ∀ j k, z (cV1 j k) = if bcd (lineV1 L) j k then 1 else 0
  v2 : ∀ j k, z (cV2 j k) = if bcd (lineV2 L) j k then 1 else 0

/-- the codes of a line the interface does not hold: wf 0, every interface code 0 or 1 -/
structure MalZ (z : ℕ → ℤ) : Prop where
  wf : z cWF = 0
  bits : ∀ c ∈ ifaceCols, z c = 0 ∨ z c = 1

end TM.Arith
