/-
NetSem2.M3Spec: what M2 and M3 claim, as Lean propositions (no proofs here).

The patched network: two added layers `A`, `B` in front of all original layers, and new input rows for the designed tokens
(digits, "+", "="); everything else is the original network.
* M3 ("the patch is right"): after the written pattern  a + b =  (a, b < 10^n, canonical decimal digits, the token before the
  first digit of a allowed by `bnd`), followed by the first i digits of a + b, the patched network gives the next digit of a + b
  (or the stop token after the last digit) the strictly largest logit, for every text of at most L tokens.
* M2 ("nothing else changes, no special token"): on every text of at most L tokens without the pattern, every logit of the patched
  network has exactly the bits of the original network.
-/
import NetSem.Kernel

namespace NetSem2.M3

open NetSem

/-- digits with fuel (structural recursion, so that the kernel evaluates it) -/
def digsF : ℕ → ℕ → List ℕ
  | 0, a => [a % 10]
  | f + 1, a => if a < 10 then [a] else digsF f (a / 10) ++ [a % 10]

/-- the decimal digits of a natural number, most significant first; 0 has the single digit 0 -/
def digs (a : ℕ) : List ℕ := digsF a a

example : digs 0 = [0] := by decide
example : digs 7 = [7] := by decide
example : digs 10 = [1, 0] := by decide
example : digs 1234 = [1, 2, 3, 4] := by decide
example : digs 9999 = [9, 9, 9, 9] := by decide

theorem digsF_lt : ∀ f a, ∀ x ∈ digsF f a, x < 10
  | 0, a => by intro x hx; simp [digsF] at hx; omega
  | f + 1, a => by
    intro x hx
    unfold digsF at hx
    split_ifs at hx with h
    · simp at hx; omega
    · rcases List.mem_append.mp hx with h1 | h1
      · exact digsF_lt f (a / 10) x h1
      · simp at h1; omega

theorem digs_lt (a : ℕ) : ∀ x ∈ digs a, x < 10 := digsF_lt a a

/-- one written form of the pattern: predicates for the tokens between a and b and for the tokens between b and the answer (for
the spaced form "a + b = ": [" +", any space or non-designed token] and [" =", " "]), and the token written after the last digit -/
structure Form (V : ℕ) where
  opA : List (Fin V → Bool)
  opB : List (Fin V → Bool)
  stop : Fin V

/-- the tokens the pattern speaks about -/
structure Toks (V : ℕ) where
  dig : Fin 10 → Fin V
  forms : List (Form V)
  /-- condition on the two tokens before the first digit of a (b1, then b0; `none` where the text has not started yet) -/
  bnd : Option (Fin V) → Option (Fin V) → Bool

/-- token of a digit (digits above 9 never occur: `digs_lt`) -/
def Toks.d {V : ℕ} (tk : Toks V) (x : ℕ) : Fin V := tk.dig ⟨x % 10, Nat.mod_lt _ (by norm_num)⟩

/-- the predicates of  a (opA) b (opB)  followed by the first i digits of a + b -/
def patPreds {V : ℕ} (tk : Toks V) (fm : Form V) (a b i : ℕ) : List (Fin V → Bool) :=
  (digs a).map (fun x t => t == tk.d x) ++ fm.opA ++ (digs b).map (fun x t => t == tk.d x) ++ fm.opB ++
    ((digs (a + b)).take i).map (fun x t => t == tk.d x)

/-- the token k places before position s, if the text has one there -/
def before {V T : ℕ} (ts : Fin T → Fin V) (s k : ℕ) : Option (Fin V) :=
  if h : k ≤ s ∧ s - k < T then some (ts ⟨s - k, h.2⟩) else none

/-- the text ends at position p with the pattern in form fm and i digits of the answer, and the two tokens before it pass `bnd` -/
def PatAt {V T : ℕ} (tk : Toks V) (ts : Fin T → Fin V) (p : Fin T) (fm : Form V) (a b i : ℕ) : Prop :=
  fm ∈ tk.forms ∧
  ∃ hl : (patPreds tk fm a b i).length ≤ p.val + 1,
  (∀ j (hj : j < (patPreds tk fm a b i).length),
    (patPreds tk fm a b i).get ⟨j, hj⟩ (ts ⟨p.val + 1 - (patPreds tk fm a b i).length + j, by have := p.isLt; omega⟩) = true) ∧
  tk.bnd (before ts (p.val + 1 - (patPreds tk fm a b i).length) 2) (before ts (p.val + 1 - (patPreds tk fm a b i).length) 1) = true

/-- the right next token at answer index i: the next digit of a + b, or the form's stop token after the last one -/
def target {V : ℕ} (tk : Toks V) (fm : Form V) (a b i : ℕ) : Fin V :=
  if h : i < (digs (a + b)).length then tk.d ((digs (a + b)).get ⟨i, h⟩) else fm.stop

/-- the patched network: layers `A` and `B` in front, rows `rows` for the designed tokens -/
def patch2 {V d H G m F : ℕ} (N : Net V d H G m F) (A B : Layer d H G m F) (des : Fin V → Bool) (rows : Fin V → Fin d → B16) :
    Net V d H G m F :=
  { N with layers := A :: B :: N.layers, emb := fun t => if des t then rows t else N.emb t }

/-- M3: the right token has the strictly largest logit at every answer position, for numbers below 10^n and texts of at most L tokens -/
def M3Claim {V d H G m F : ℕ} (K : Kernel) (N' : Net V d H G m F) (tk : Toks V) (n L : ℕ) : Prop :=
  ∀ (T : ℕ) (ts : Fin T → Fin V) (p : Fin T) (fm : Form V) (a b i : ℕ), T ≤ L → a < 10 ^ n → b < 10 ^ n →
    i ≤ (digs (a + b)).length → PatAt tk ts p fm a b i → ∀ t, t ≠ target tk fm a b i →
      (K.logits N' ts p t).fin ∧ (K.logits N' ts p (target tk fm a b i)).fin ∧
      (K.logits N' ts p t).val < (K.logits N' ts p (target tk fm a b i)).val

/-- no pattern anywhere in the text -/
def NoPat {V T : ℕ} (tk : Toks V) (n : ℕ) (ts : Fin T → Fin V) : Prop :=
  ∀ (p : Fin T) (fm : Form V) (a b : ℕ), a < 10 ^ n → b < 10 ^ n → ¬ PatAt tk ts p fm a b 0

/-- M2: on every text of at most L tokens without the pattern, all logits of the patched network are those of the original, bit for bit -/
def M2Claim {V d H G m F : ℕ} (K : Kernel) (N N' : Net V d H G m F) (tk : Toks V) (n L : ℕ) : Prop :=
  ∀ (T : ℕ) (ts : Fin T → Fin V), T ≤ L → NoPat tk n ts → K.logits N' ts = K.logits N ts

/-! ### the M2/M3 block v2 on Qwen3's tokens: digits 15..24; designed 10 "+", 28 "=", 220 " ", 284 " =", 488 " +" -/

/-- the designed tokens of block v2 -/
def qdes (t : Fin 151936) : Bool :=
  decide (15 ≤ t.val ∧ t.val ≤ 24) || t.val == 10 || t.val == 28 || t.val == 220 || t.val == 284 || t.val == 488

/-- the spaced form "a + b = ": a, " +", (" " or any non-designed token), b, " =", " "; then the digits; then " " -/
def qwenToks2 : Toks 151936 where
  dig := fun k => ⟨15 + k.val, by omega⟩
  forms := [⟨[fun t => t.val == 488, fun t => t.val == 220 || !qdes t], [fun t => t.val == 284, fun t => t.val == 220], ⟨220, by omega⟩⟩]
  bnd := fun b1 b0 =>
    (match b0 with | none => true | some t => t.val == 220 || !qdes t) &&
    (match b1 with | none => true | some t => !(t.val == 10 || t.val == 28 || t.val == 488 || t.val == 284))

/-- "12 + 34 = " followed by "4" is the pattern at answer index 1, with target "6" -/
example : target qwenToks2 (qwenToks2.forms.head (by simp [qwenToks2])) 12 34 1 = ⟨21, by omega⟩ := by decide
example : target qwenToks2 (qwenToks2.forms.head (by simp [qwenToks2])) 12 34 2 = ⟨220, by omega⟩ := by decide
example : (patPreds qwenToks2 (qwenToks2.forms.head (by simp [qwenToks2])) 12 34 0).length = 8 := by decide

end NetSem2.M3
