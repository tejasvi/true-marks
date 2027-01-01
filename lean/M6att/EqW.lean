/-
M6att.EqW: the clause "identical weight rows give identical outputs in one call" (NetSem2.M6Sum's `Kernel.EqRows`) restricted to
what was tested: the matrix shapes Ws of the network and texts of at most Tmax tokens (`Kernel.EqRowsW`).  The old form
gives the new one (`Kernel.EqRows.toW`), and the ideal machine of NetSem2.Sat2 meets even the old form: each output is the exact
sum of its own row's products, rounded once (`ideal2_eqRows`).
-/
import NetSem2.M6Sum
import NetSem2.Sat2

open scoped BigOperators
open B16 NetSem

namespace NetSem

/-- **identical weight rows give identical outputs**, for the matrix shapes `Ws` of the network and texts of at most `Tmax` tokens -/
def Kernel.EqRowsW (K : Kernel) (Ws : Finset (ℕ × ℕ)) (Tmax : ℕ) : Prop :=
  ∀ {T : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] (w : ι → κ → B16) (x : Fin T → κ → B16) (p : Fin T) (i i' : ι),
    NetSem2.Sh2 Ws ι κ → T ≤ Tmax → w i = w i' → K.lin w x p i = K.lin w x p i'

/-- the unrestricted clause gives the restricted one -/
theorem Kernel.EqRows.toW {K : Kernel} (h : K.EqRows) (Ws : Finset (ℕ × ℕ)) (Tmax : ℕ) : K.EqRowsW Ws Tmax :=
  fun w x p i i' _ _ hw => h w x p i i' hw

end NetSem

namespace NetSem2

/-- **the ideal machine meets EqRows** (each output is its own row's exact sum, rounded once) -/
theorem ideal2_eqRows (eps base : ℝ) : (ideal2 eps base).EqRows := by
  intro T ι κ _ _ w x p i i' hw
  show rnd (∑ j, (w i j).val * (x p j).val) = rnd (∑ j, (w i' j).val * (x p j).val)
  rw [hw]

/-- the ideal machine meets the restricted clause, for every shape set and length -/
theorem ideal2_eqRowsW (eps base : ℝ) (Ws : Finset (ℕ × ℕ)) (Tmax : ℕ) : (ideal2 eps base).EqRowsW Ws Tmax :=
  Kernel.EqRows.toW (ideal2_eqRows eps base) Ws Tmax

end NetSem2
