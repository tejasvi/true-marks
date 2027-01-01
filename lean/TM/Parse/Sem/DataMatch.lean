/-
TM.Parse.Sem.DataMatch: the data match of lemma P, part P5 (b): the integer rows of TM.Parse.IntChain on the true-marks file's
layers 1-9 (`zAt BsQ win l`) are the rows of the model (`Mrow l (symWin win)`, TM.Parse.Sem.Target), for every window of
tokens, layer by layer; and the regime of the integer model holds in each layer.

`DataStep l` is the statement for layer l + 1 (l = 0..8): if the row after layer l is the model's at every column below 2560,
so is the row after layer l + 1.  `dataMatch_of_steps` composes the nine steps.
-/
import TM.Parse.Sem.Target
import TM.Parse.Sem.Tok
import TM.Parse.Sem.Chain
import TM.Parse.IntChain

namespace TM.Parse.Sem

open TM.Parse

/-- **the data match of layer l + 1** -/
def DataStep (l : ℕ) : Prop :=
  ∀ win : ℕ → ℕ, (∀ c, c < 2560 → zAt BsQ win l c = Mrow (symWin win) l c) →
    ∀ c, c < 2560 → zAt BsQ win (l + 1) c = Mrow (symWin win) (l + 1) c

/-- **the data match**: after every layer 0..9 the integer row is the model's -/
def DataMatch : Prop :=
  ∀ win : ℕ → ℕ, ∀ l, l ≤ 9 → ∀ c, c < 2560 → zAt BsQ win l c = Mrow (symWin win) l c

/-- **the regime** of the integer model in each of the layers 1-9, for every window -/
def RegimeAll (vq : ℕ) : Prop :=
  ∀ win : ℕ → ℕ, ∀ l, l < 9 → Regime (BsQ l) vq (zAt BsQ win l) (firedAt win l (zAt BsQ win l)) (zAt BsQ win (l + 1))

theorem dataMatch_of_steps (h : ∀ l, l < 9 → DataStep l) : DataMatch := by
  intro win l hl
  induction l with
  | zero => intro c _; simp only [zAt]; rw [mrow_zero]
  | succ n ih => exact h n (by omega) win (ih (by omega))

end TM.Parse.Sem
