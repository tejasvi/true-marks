/-
TM.Parse.Sem.DM: the machine of the data match (lemma P, part P5 (b)).
* `PE`: a linear expression over the values of the roles at the layer before (leaves), constants, sums over index ranges (as
  `sumP`) and index conditions; `CE`: what a column holds after a layer, as the model writes it: a leaf, andOut, thr or
  keepOut of a linear expression, the conditional erasure andOut(S, N) * leaf, and sums, differences and multiples of these.
* `NF`: a normal form, a list of (coefficient, atom) with the atoms `leaf r`, `andA S N` (andQ of a linear form) and
  `cerA S N r`; `CE.norm` and its soundness `CE.norm_eval` (thr and keepOut become pairs of andQ, as the layers build them).
-/
import TM.Parse.Sem.DataMatch

open scoped BigOperators

namespace TM.Parse.Sem

open TM.Parse Cert

/-! ### andQ -/

/-- andOut on rational numbers -/
def andQ (x N : ℚ) : ℚ := if N ≤ x then 2 * (x - N) + 1 else 0

theorem andOut_q (S N : ℤ) : ((andOut S N : ℤ) : ℚ) = andQ S N := by
  unfold andOut andQ
  by_cases h : N ≤ S
  · rw [if_pos h, if_pos (by exact_mod_cast h)]; push_cast; ring
  · rw [if_neg h, if_neg (by exact_mod_cast h)]; simp

theorem andQ_shift (x k N : ℚ) : andQ (x + k) N = andQ x (N - k) := by
  unfold andQ
  by_cases h : N ≤ x + k
  · rw [if_pos h, if_pos (by linarith)]; ring
  · rw [if_neg h, if_neg (by linarith)]

theorem thr_q (x c : ℤ) :
    ((thr x c : ℤ) : ℚ) = (1 / 2) * andQ (2 * x) (2 * c - 1) - (1 / 2) * andQ (2 * x) (2 * c) := by
  unfold thr andQ
  by_cases h : c ≤ x
  · have h' : (c : ℚ) ≤ x := by exact_mod_cast h
    rw [if_pos h, if_pos (by linarith), if_pos (by linarith)]; push_cast; ring
  · have hx : x ≤ c - 1 := by omega
    have h' : (x : ℚ) ≤ c - 1 := by exact_mod_cast hx
    rw [if_neg h, if_neg (by linarith), if_neg (by linarith)]; simp

theorem keep_q (x N : ℤ) (hp : (x - N) % 2 = 1) :
    ((keepOut (256 * (x - N) + 128) : ℤ) : ℚ) = (1 / 2) * andQ x N - (1 / 2) * andQ x (N + 1) := by
  unfold keepOut andQ
  by_cases h : 1 ≤ x - N
  · have h1 : (N : ℚ) ≤ x := by exact_mod_cast (by omega : N ≤ x)
    have h2 : (N : ℚ) + 1 ≤ x := by exact_mod_cast (by omega : N + 1 ≤ x)
    rw [if_pos (by omega), if_pos h1, if_pos h2]
    push_cast; ring
  · have h' : (x : ℚ) < N := by exact_mod_cast (by omega : x < N)
    rw [if_neg (by omega), if_neg (by linarith), if_neg (by linarith)]; simp

/-! ### Linear forms -/

/-- a linear form over the roles: (role, coefficient) -/
abbrev LF := List (Role × ℚ)

def LF.eval (v : Role → ℚ) (s : LF) : ℚ := (s.map fun e => e.2 * v e.1).sum

theorem LF.eval_cons (v : Role → ℚ) (e : Role × ℚ) (s : LF) : LF.eval v (e :: s) = e.2 * v e.1 + LF.eval v s := by
  simp [LF.eval]

theorem LF.eval_append (v : Role → ℚ) (s t : LF) : LF.eval v (s ++ t) = LF.eval v s + LF.eval v t := by
  simp [LF.eval]

theorem LF.eval_scale (v : Role → ℚ) (k : ℚ) (s : LF) :
    LF.eval v (s.map fun e => (e.1, k * e.2)) = k * LF.eval v s := by
  induction s with
  | nil => simp [LF.eval]
  | cons e s ih => rw [List.map_cons, LF.eval_cons, LF.eval_cons, ih]; ring

/-- the value of the leaves, as rational numbers -/
def vQ (v : Role → ℤ) : Role → ℚ := fun r => (v r : ℚ)

/-! ### Linear expressions -/

/-- a linear expression over the roles' values at the layer before -/
inductive PE
  | lf (r : Role)
  | cst (z : ℤ)
  | add (a b : PE)
  | sub (a b : PE)
  | mulc (k : ℤ) (a : PE)
  | sumR (a b : ℕ) (f : ℕ → PE)
  | ite (c : Bool) (a b : PE)

def PE.eval (v : Role → ℤ) : PE → ℤ
  | .lf r => v r
  | .cst z => z
  | .add a b => PE.eval v a + PE.eval v b
  | .sub a b => PE.eval v a - PE.eval v b
  | .mulc k a => k * PE.eval v a
  | .sumR a b f => ∑ q ∈ Finset.Icc a b, PE.eval v (f q)
  | .ite c a b => if c then PE.eval v a else PE.eval v b

/-- the pairs of a list of (form, constant), concatenated and added -/
def catLF : List (LF × ℚ) → LF × ℚ
  | [] => ([], 0)
  | x :: xs => (x.1 ++ (catLF xs).1, x.2 + (catLF xs).2)

def PE.norm : PE → LF × ℚ
  | .lf r => ([(r, 1)], 0)
  | .cst z => ([], z)
  | .add a b => ((PE.norm a).1 ++ (PE.norm b).1, (PE.norm a).2 + (PE.norm b).2)
  | .sub a b => ((PE.norm a).1 ++ (PE.norm b).1.map (fun e => (e.1, -1 * e.2)), (PE.norm a).2 - (PE.norm b).2)
  | .mulc k a => ((PE.norm a).1.map (fun e => (e.1, (k : ℚ) * e.2)), k * (PE.norm a).2)
  | .sumR a b f => catLF ((List.range (b + 1 - a)).map fun i => PE.norm (f (a + i)))
  | .ite c a b => if c then PE.norm a else PE.norm b

theorem sum_range_list (g : ℕ → ℚ) : ∀ n, ∑ i ∈ Finset.range n, g i = ((List.range n).map g).sum
  | 0 => by simp
  | n + 1 => by rw [Finset.sum_range_succ, sum_range_list g n, List.range_succ, List.map_append, List.sum_append]; simp

theorem sum_Icc_list (g : ℕ → ℚ) (a b : ℕ) :
    ∑ q ∈ Finset.Icc a b, g q = ((List.range (b + 1 - a)).map fun i => g (a + i)).sum := by
  have h1 : Finset.Icc a b = Finset.Ico a (b + 1) := by
    ext q; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [h1, Finset.sum_Ico_eq_sum_range, sum_range_list]

theorem catLF_eval (v : Role → ℚ) : ∀ xs : List (LF × ℚ),
    LF.eval v (catLF xs).1 + (catLF xs).2 = (xs.map fun x => LF.eval v x.1 + x.2).sum
  | [] => by simp [catLF, LF.eval]
  | x :: xs => by
    simp only [catLF, List.map_cons, List.sum_cons, LF.eval_append]
    rw [← catLF_eval v xs]; ring

theorem PE.norm_eval (v : Role → ℤ) : ∀ e : PE,
    LF.eval (vQ v) (PE.norm e).1 + (PE.norm e).2 = ((PE.eval v e : ℤ) : ℚ)
  | .lf r => by simp [PE.norm, PE.eval, LF.eval, vQ]
  | .cst z => by simp [PE.norm, PE.eval, LF.eval]
  | .add a b => by
    simp only [PE.norm, PE.eval, LF.eval_append]; push_cast
    rw [← PE.norm_eval v a, ← PE.norm_eval v b]; ring
  | .sub a b => by
    simp only [PE.norm, PE.eval, LF.eval_append, LF.eval_scale]; push_cast
    rw [← PE.norm_eval v a, ← PE.norm_eval v b]; ring
  | .mulc k a => by
    simp only [PE.norm, PE.eval, LF.eval_scale]; push_cast
    rw [← PE.norm_eval v a]; ring
  | .sumR a b f => by
    simp only [PE.norm, PE.eval]
    rw [catLF_eval, List.map_map]; push_cast
    rw [sum_Icc_list]
    congr 1
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply]
    exact PE.norm_eval v (f (a + i))
  | .ite c a b => by
    cases c
    · simp only [PE.norm, PE.eval, Bool.false_eq_true, if_false]; exact PE.norm_eval v b
    · simp only [PE.norm, PE.eval, if_true]; exact PE.norm_eval v a

/-! ### Column expressions and their normal form -/

/-- what a column holds after a layer, as the model writes it -/
inductive CE
  | zero
  | leaf (r : Role)
  | andC (S : PE) (N : ℤ)
  | thrC (S : PE) (c : ℤ)
  | keepC (g : PE)
  | cerC (S : PE) (N : ℤ) (r : Role)
  | add (a b : CE)
  | sub (a b : CE)
  | mulc (k : ℤ) (a : CE)
  | sumR (a b : ℕ) (f : ℕ → CE)
  | ite (c : Bool) (a b : CE)

def CE.eval (v : Role → ℤ) : CE → ℤ
  | .zero => 0
  | .leaf r => v r
  | .andC S N => andOut (PE.eval v S) N
  | .thrC S c => thr (PE.eval v S) c
  | .keepC g => keepOut (PE.eval v g)
  | .cerC S N r => andOut (PE.eval v S) N * v r
  | .add a b => CE.eval v a + CE.eval v b
  | .sub a b => CE.eval v a - CE.eval v b
  | .mulc k a => k * CE.eval v a
  | .sumR a b f => ∑ q ∈ Finset.Icc a b, CE.eval v (f q)
  | .ite c a b => if c then CE.eval v a else CE.eval v b

/-- an atom of a normal form -/
inductive At
  | leaf (r : Role)
  | andA (S : LF) (N : ℚ)
  | cerA (S : LF) (N : ℚ) (r : Role)
  deriving DecidableEq

def At.eval (v : Role → ℚ) : At → ℚ
  | .leaf r => v r
  | .andA S N => andQ (LF.eval v S) N
  | .cerA S N r => andQ (LF.eval v S) N * v r

/-- a normal form: (coefficient, atom) -/
abbrev NF := List (ℚ × At)

def NF.eval (v : Role → ℚ) (n : NF) : ℚ := (n.map fun e => e.1 * At.eval v e.2).sum

theorem NF.eval_nil (v : Role → ℚ) : NF.eval v [] = 0 := rfl

theorem NF.eval_cons (v : Role → ℚ) (e : ℚ × At) (n : NF) : NF.eval v (e :: n) = e.1 * At.eval v e.2 + NF.eval v n := by
  simp [NF.eval]

theorem NF.eval_append (v : Role → ℚ) (a b : NF) : NF.eval v (a ++ b) = NF.eval v a + NF.eval v b := by
  simp [NF.eval]

theorem NF.eval_scale (v : Role → ℚ) (k : ℚ) (a : NF) :
    NF.eval v (a.map fun e => (k * e.1, e.2)) = k * NF.eval v a := by
  induction a with
  | nil => simp [NF.eval]
  | cons e a ih => rw [List.map_cons, NF.eval_cons, NF.eval_cons, ih]; ring

/-- the normal forms of a list, concatenated (none if one fails) -/
def catNF : List (Option NF) → Option NF
  | [] => some []
  | x :: xs => match x, catNF xs with
    | some a, some b => some (a ++ b)
    | _, _ => none

/-- every coefficient divided by 256 is an even whole number -/
def LF.evenB (s : LF) : Bool := s.all fun e => (e.2 / 256).den == 1 && (e.2 / 256).num % 2 == 0

def CE.norm : CE → Option NF
  | .zero => some []
  | .leaf r => some [(1, .leaf r)]
  | .andC S N => some [(1, .andA (PE.norm S).1 (N - (PE.norm S).2))]
  | .thrC S c =>
    some [(1 / 2, .andA ((PE.norm S).1.map fun e => (e.1, 2 * e.2)) (2 * c - 1 - 2 * (PE.norm S).2)),
          (-1 / 2, .andA ((PE.norm S).1.map fun e => (e.1, 2 * e.2)) (2 * c - 2 * (PE.norm S).2))]
  | .keepC g =>
    if LF.evenB (PE.norm g).1 && ((128 - (PE.norm g).2) / 256).den == 1 &&
        ((128 - (PE.norm g).2) / 256).num % 2 == 1 then
      some [(1 / 2, .andA ((PE.norm g).1.map fun e => (e.1, (1 / 256) * e.2)) ((128 - (PE.norm g).2) / 256)),
            (-1 / 2, .andA ((PE.norm g).1.map fun e => (e.1, (1 / 256) * e.2)) ((128 - (PE.norm g).2) / 256 + 1))]
    else none
  | .cerC S N r => some [(1, .cerA (PE.norm S).1 (N - (PE.norm S).2) r)]
  | .add a b => match CE.norm a, CE.norm b with
    | some x, some y => some (x ++ y)
    | _, _ => none
  | .sub a b => match CE.norm a, CE.norm b with
    | some x, some y => some (x ++ y.map fun e => (-1 * e.1, e.2))
    | _, _ => none
  | .mulc k a => (CE.norm a).map fun x => x.map fun e => ((k : ℚ) * e.1, e.2)
  | .sumR a b f => catNF ((List.range (b + 1 - a)).map fun i => CE.norm (f (a + i)))
  | .ite c a b => if c then CE.norm a else CE.norm b

theorem catNF_map_eval (v : Role → ℤ) (g : ℕ → CE)
    (hg : ∀ i m, CE.norm (g i) = some m → NF.eval (vQ v) m = ((CE.eval v (g i) : ℤ) : ℚ)) :
    ∀ (L : List ℕ) (n : NF), catNF (L.map fun i => CE.norm (g i)) = some n →
      NF.eval (vQ v) n = (L.map fun i => ((CE.eval v (g i) : ℤ) : ℚ)).sum
  | [], n, h => by simp [catNF] at h; subst h; simp [NF.eval]
  | i :: L, n, h => by
    simp only [List.map_cons, catNF] at h
    cases hx : CE.norm (g i) with
    | none => rw [hx] at h; simp at h
    | some a =>
      cases hc : catNF (L.map fun i => CE.norm (g i)) with
      | none => rw [hx, hc] at h; simp at h
      | some b =>
        rw [hx, hc] at h
        simp only [Option.some.injEq] at h
        subst h
        rw [NF.eval_append, hg i a hx, catNF_map_eval v g hg L b hc, List.map_cons, List.sum_cons]

theorem LF.evenB_int (v : Role → ℤ) {s : LF} (h : LF.evenB s = true) :
    ∃ z : ℤ, LF.eval (vQ v) (s.map fun e => (e.1, (1 / 256) * e.2)) = 2 * z := by
  induction s with
  | nil => exact ⟨0, by simp [LF.eval]⟩
  | cons e s ih =>
    simp only [LF.evenB, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hd, hm⟩, hs⟩ := h
    obtain ⟨z, hz⟩ := ih hs
    have he : (e.2 / 256 : ℚ) = ((e.2 / 256).num : ℚ) := by
      have := Rat.num_div_den (e.2 / 256)
      rw [hd] at this; simpa using this.symm
    obtain ⟨k, hk⟩ : ∃ k, (e.2 / 256).num = 2 * k := ⟨(e.2 / 256).num / 2, by omega⟩
    refine ⟨k * v e.1 + z, ?_⟩
    rw [List.map_cons, LF.eval_cons, hz]
    simp only [vQ]
    rw [show (1 / 256 : ℚ) * e.2 = e.2 / 256 by ring, he, hk]; push_cast; ring

theorem CE.norm_eval (v : Role → ℤ) : ∀ (e : CE) (n : NF), CE.norm e = some n →
    NF.eval (vQ v) n = ((CE.eval v e : ℤ) : ℚ)
  | .zero, n, h => by simp [CE.norm] at h; subst h; simp [NF.eval, CE.eval]
  | .leaf r, n, h => by simp [CE.norm] at h; subst h; simp [NF.eval, CE.eval, At.eval, vQ]
  | .andC S N, n, h => by
    simp only [CE.norm, Option.some.injEq] at h; subst h
    rw [NF.eval_cons, NF.eval_nil, add_zero, one_mul]
    simp only [At.eval, CE.eval]
    rw [andOut_q, ← PE.norm_eval v S, andQ_shift]
  | .thrC S c, n, h => by
    simp only [CE.norm, Option.some.injEq] at h; subst h
    rw [NF.eval_cons, NF.eval_cons, NF.eval_nil, add_zero]
    simp only [At.eval, CE.eval, LF.eval_scale]
    rw [thr_q, ← PE.norm_eval v S]
    rw [show (2 : ℚ) * (LF.eval (vQ v) (PE.norm S).1 + (PE.norm S).2) =
      2 * LF.eval (vQ v) (PE.norm S).1 + 2 * (PE.norm S).2 by ring, andQ_shift, andQ_shift]
    ring
  | .keepC g, n, h => by
    simp only [CE.norm] at h
    split_ifs at h with hc
    simp only [Option.some.injEq] at h; subst h
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨he, hd⟩, hodd⟩ := hc
    obtain ⟨z, hz⟩ := LF.evenB_int v he
    have hNi : (128 - (PE.norm g).2) / 256 = (((128 - (PE.norm g).2) / 256).num : ℚ) := by
      have := Rat.num_div_den ((128 - (PE.norm g).2) / 256)
      rw [hd] at this; simpa using this.symm
    have hg := PE.norm_eval v g
    have hs256 : LF.eval (vQ v) (PE.norm g).1 =
        256 * LF.eval (vQ v) ((PE.norm g).1.map fun e => (e.1, (1 / 256) * e.2)) := by
      rw [LF.eval_scale]; ring
    have hgz : PE.eval v g = 256 * (2 * z - ((128 - (PE.norm g).2) / 256).num) + 128 := by
      have h1 : ((PE.eval v g : ℤ) : ℚ) = 256 * (2 * (z : ℚ) - (((128 - (PE.norm g).2) / 256).num : ℚ)) + 128 := by
        rw [← hg, hs256, hz, ← hNi]; ring
      exact_mod_cast h1
    rw [NF.eval_cons, NF.eval_cons, NF.eval_nil, add_zero]
    simp only [At.eval, CE.eval]
    rw [hgz, keep_q (2 * z) _ (by omega), hz, ← hNi]
    push_cast; ring
  | .cerC S N r, n, h => by
    simp only [CE.norm, Option.some.injEq] at h; subst h
    rw [NF.eval_cons, NF.eval_nil, add_zero, one_mul]
    simp only [At.eval, CE.eval]
    push_cast
    rw [andOut_q, ← PE.norm_eval v S, andQ_shift]
    simp [vQ]
  | .add a b, n, h => by
    simp only [CE.norm] at h
    cases ha : CE.norm a with
    | none => rw [ha] at h; simp at h
    | some x =>
      cases hb : CE.norm b with
      | none => rw [ha, hb] at h; simp at h
      | some y =>
        rw [ha, hb] at h; simp only [Option.some.injEq] at h; subst h
        rw [NF.eval_append, CE.norm_eval v a x ha, CE.norm_eval v b y hb]; simp [CE.eval]
  | .sub a b, n, h => by
    simp only [CE.norm] at h
    cases ha : CE.norm a with
    | none => rw [ha] at h; simp at h
    | some x =>
      cases hb : CE.norm b with
      | none => rw [ha, hb] at h; simp at h
      | some y =>
        rw [ha, hb] at h; simp only [Option.some.injEq] at h; subst h
        rw [NF.eval_append, NF.eval_scale, CE.norm_eval v a x ha, CE.norm_eval v b y hb]; simp [CE.eval]; ring
  | .mulc k a, n, h => by
    simp only [CE.norm] at h
    cases ha : CE.norm a with
    | none => rw [ha] at h; simp at h
    | some x =>
      rw [ha] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
      rw [NF.eval_scale, CE.norm_eval v a x ha]; simp [CE.eval]
  | .sumR a b f, n, h => by
    simp only [CE.norm] at h
    rw [catNF_map_eval v (fun i => f (a + i)) (fun i m hm => CE.norm_eval v (f (a + i)) m hm) _ n h]
    simp only [CE.eval]; push_cast
    rw [sum_Icc_list]
  | .ite c a b, n, h => by
    cases c
    · simp only [CE.norm, Bool.false_eq_true, if_false] at h; simp only [CE.eval, Bool.false_eq_true, if_false]
      exact CE.norm_eval v b n h
    · simp only [CE.norm, if_true] at h; simp only [CE.eval, if_true]
      exact CE.norm_eval v a n h

end TM.Parse.Sem
