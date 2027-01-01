/-
TM.KernelSat: the machine's rules can be met, all together.

* The kernel rules: the joint paper's ideal machine (`NetSem2.ideal2`: every exact result rounded once to a nearest bfloat16,
  exponentials below e^-104 counted as zero as in single precision, plus zero for an exact zero sum) meets contract v3
  (`NetSem2.ideal_ok3`, M3.Sat3) for every constant and shape, and `EqRowsW`, because its matrix product is each row's exact sum
  rounded once.  So `KernelRules` has a model (`kernelRules_nonempty`).
* The sampler rules: `rnSampler` (TM.Statement, section 9).
* The kernel and the sampler share no variable, so one kernel and one sampler meet every rule of the machine together
  (`machineRules_nonempty`).
The files NetSem.Bounds, NetSem.Ideal, NetSem2.Sat2 and M3.Sat3 are copied unchanged from the joint paper's Lean libraries
(COPIED.sha256).
-/
import TM.Statement
import M3.Sat3

open NetSem NetSem2

namespace TM

variable {V d H G m F : ℕ}

/-- the ideal machine meets EqRowsW: its matrix product is the exact sum of each row's products, rounded once -/
theorem ideal2_eqRowsW (eps base : ℝ) (Ws : Finset (ℕ × ℕ)) (Tmax : ℕ) : EqRowsW (ideal2 eps base) Ws Tmax := by
  intro T ι κ _ _ w x p i i' _ _ hw
  show rnd (∑ j, (w i j).val * (x p j).val) = rnd (∑ j, (w i' j).val * (x p j).val)
  rw [hw]

/-- **the kernel rules have a model**: for every host and rotary base, the ideal machine meets `KernelRules` -/
theorem kernelRules_nonempty (base : ℝ) (host : Net V d H G m F) : ∃ K : Kernel, KernelRules K base host :=
  ⟨ideal2 (1 / 1000000) base, ideal_ok3 (by norm_num), ideal2_eqRowsW _ _ _ _⟩

/-- **all the machine's rules have a model together**: one kernel meets the kernel rules and one sampler the sampler rules, for
every host, rotary base and temperature bound -/
theorem machineRules_nonempty (base : ℝ) (host : Net V d H G m F) (T0 : ℝ) :
    ∃ (K : Kernel) (S : Sampler), KernelRules K base host ∧ SamplerRules S T0 :=
  ⟨ideal2 (1 / 1000000) base, rnSampler, ⟨ideal_ok3 (by norm_num), ideal2_eqRowsW _ _ _ _⟩, rnSampler_rules T0⟩

end TM

#print axioms TM.kernelRules_nonempty
#print axioms TM.machineRules_nonempty
