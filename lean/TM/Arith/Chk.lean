/-
TM.Arith.Chk: the kernel check of a ramp table in parts, so that every part is a small kernel computation.
* `headOK`: skeleton, argument, guard, kill form and interval (one part);
* `rowTest`: one unit against its table (`unitOK`), checked in chunks of rows;
* `sizeTest`: the row sizes of one unit, checked in chunks of units;
* `valTest`: the values at one argument value, checked in chunks of the interval;
* `TableOK`: all of them, as the statement the proofs use; `tableOK_of_rampOK` and `all_of_chunks` put it together.
-/
import TM.Arith.Table

namespace TM.Arith

/-- chunk i (of n elements) of the list l passes the test f -/
def chunkAll {α : Type} (f : α → Bool) (l : List α) (n i : ℕ) : Bool := ((l.drop (i * n)).take n).all f

/-- **chunks cover the list**: if the k chunks of n elements pass, every element passes -/
theorem all_of_chunks {α : Type} (f : α → Bool) (l : List α) (n : ℕ) (k : ℕ) (hk : l.length ≤ k * n)
    (h : ∀ i, i < k → chunkAll f l n i = true) : ∀ x ∈ l, f x = true := by
  intro x hx
  obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hx
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [h0, Nat.mul_zero] at hk; omega
    · exact h0
  have hi : idx / n < k := by
    rw [Nat.div_lt_iff_lt_mul hn]; omega
  have hc := h (idx / n) hi
  unfold chunkAll at hc
  rw [List.all_eq_true] at hc
  apply hc
  have h1 : idx / n * n ≤ idx := Nat.div_mul_le_self idx n
  have h2 : idx - idx / n * n < n := by
    have := Nat.mod_lt idx hn
    rw [Nat.mod_eq_sub_div_mul] at this
    omega
  rw [List.mem_iff_getElem]
  refine ⟨idx - idx / n * n, ?_, ?_⟩
  · rw [List.length_take, List.length_drop]; omega
  · rw [List.getElem_take, List.getElem_drop]
    congr 1
    omega

/-- one unit against its table -/
def rowTest (T : RampT) (eo : ℤ) (x : UnitP × RampU × List ℤ) : Bool := unitOK T eo x.1 x.2.1 x.2.2

/-- the row sizes of one unit -/
def sizeTest (M : ℤ) (u : UnitP) : Bool := sizeB M u.gl scG && sizeB M u.ul scU

/-- the values at one argument value: every unit is at most 255 and the units write the functions of the outputs -/
def valTest (T : RampT) (v : ℤ) : Bool :=
  T.us.all (fun r => intLeB (r.s * v + r.c) 255) &&
    listEqB (sumsAt v T.rows (List.replicate T.outs.length 0)) (T.outs.map fun o => o.2.eval v)

/-- skeleton, argument, guard, kill form and interval -/
def headOK (wfc : ℕ) (T : RampT) : Bool := skOK T wfc && argOK T && guardOK T && killOK T && domOK T

/-- **a table passes its check** (with wf column wfc, output scale 2^eo, codes at most M in size) -/
structure TableOK (wfc : ℕ) (eo M : ℤ) (T : RampT) : Prop where
  head : headOK wfc T = true
  rows : ∀ x ∈ T.rows, rowTest T eo x = true
  sizes : ∀ u ∈ T.units, sizeTest M u = true
  vals : ∀ v ∈ rangeZ T.lo T.hi, valTest T v = true

theorem tableOK_of_rampOK {wfc : ℕ} {eo M : ℤ} {T : RampT} (h : rampOK wfc eo M T = true) : TableOK wfc eo M T := by
  unfold rampOK at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  refine ⟨?_, fun x hx => h3 x hx, fun u hu => ?_, fun v hv => ?_⟩
  · unfold headOK; simp only [Bool.and_eq_true]; exact ⟨⟨⟨⟨h1, h2⟩, h5⟩, h6⟩, h8⟩
  · unfold sizeTest; simp only [Bool.and_eq_true]; exact h7 u hu
  · unfold valuesOK at h4
    rw [List.all_eq_true] at h4
    exact h4 v hv

/-- every table of a list passes -/
def AllOK (wfc : ℕ) (eo M : ℤ) : List RampT → Prop
  | [] => True
  | T :: Ts => TableOK wfc eo M T ∧ AllOK wfc eo M Ts

theorem allOK_mem {wfc : ℕ} {eo M : ℤ} : ∀ {Ts : List RampT}, AllOK wfc eo M Ts → ∀ T ∈ Ts, TableOK wfc eo M T
  | [], _, _, hT => absurd hT List.not_mem_nil
  | T' :: Ts, h, T, hT => by
    rcases List.mem_cons.mp hT with rfl | hT
    · exact h.1
    · exact allOK_mem h.2 T hT

end TM.Arith
