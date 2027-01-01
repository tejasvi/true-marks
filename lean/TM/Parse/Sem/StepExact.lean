/-
TM.Parse.Sem.StepExact: the exact step of a parse layer (lemma P, part P5): at the model's row after layer l, the integer
model's step of layer l + 1 (TM.Parse.IntModel.stepI, a rational number) is the model's row after layer l + 1.  It gives the
data step of the layer (`dataStep_of_exact`, by rounding), the data match from the nine steps (`dataMatch_of_exact`), and with
the regime checks the regime of the layers (TM.Parse.Sem.Regime.regimeAll).
-/
import TM.Parse.Sem.DataMatch

namespace TM.Parse.Sem

open TM.Parse Cert

/-- **the exact step of layer l + 1**: from the model's row after layer l, the integer model's new row is the model's row after
layer l + 1, as a rational number -/
def StepExact (l : ℕ) : Prop :=
  ∀ win : ℕ → ℕ, (∀ c, c < 2560 → zAt BsQ win l c = Mrow (symWin win) l c) →
    ∀ c, c < 2560 → stepI (BsQ l) (zAt BsQ win l) (firedAt win l (zAt BsQ win l)) c = (Mrow (symWin win) (l + 1) c : ℚ)

theorem dataStep_of_exact {l : ℕ} (h : StepExact l) : DataStep l := by
  intro win hz c hc
  simp only [zAt]
  rw [if_pos hc, h win hz c hc, Int.floor_intCast]

/-- the data match from the nine exact steps -/
theorem dataMatch_of_exact (h : ∀ l, l < 9 → StepExact l) : DataMatch :=
  dataMatch_of_steps fun l hl => dataStep_of_exact (h l hl)

end TM.Parse.Sem
