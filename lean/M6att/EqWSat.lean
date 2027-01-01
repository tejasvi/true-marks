/-
M6att.EqWSat: **contract v3 and the restricted EqRows can be met together.**  The ideal machine of NetSem2.Sat2 (every exact result
rounded once) meets `Kernel.Ok3` (M3.Sat3.ideal_ok3) and `Kernel.EqRowsW` (M6att.EqW.ideal2_eqRowsW) for every eps, rope base, head
size, Pmax, shapes and norm lengths, and every Tmax up to 262144; in particular with the constants of the M3 / M6 theorems
(eps = 1/10^6, rope base 10^6, head size 2*64, Tmax = Pmax = 4096, the Qwen3-0.6B shapes WsQ and norm lengths NsQ of M3.Sat3).
-/
import M6att.EqW
import M3.Sat3

open scoped BigOperators
open B16 NetSem

namespace NetSem2

/-- **some machine meets contract v3 and EqRowsW together** -/
theorem contract3_eqrows_satisfiable (eps base : ℝ) (m0 Tmax Pmax : ℕ) (Ws : Finset (ℕ × ℕ)) (Ns : Finset ℕ)
    (hT : Tmax ≤ 262144) : ∃ K : Kernel, K.Ok3 eps base m0 Tmax Pmax Ws Ns ∧ K.EqRowsW Ws Tmax :=
  ⟨ideal2 eps base, ideal_ok3 hT, ideal2_eqRowsW eps base Ws Tmax⟩

/-- **contract v3 and EqRowsW together, with the constants and shapes of the M3 / M6 theorems** -/
theorem contract3_eqrows_qwen : ∃ K : Kernel, K.Ok3 (((1:ℕ):ℝ) / ((1000000:ℕ):ℝ)) 1000000 64 4096 4096 WsQ NsQ ∧
    K.EqRowsW WsQ 4096 :=
  contract3_eqrows_satisfiable _ _ _ _ _ _ _ (by norm_num)

end NetSem2
