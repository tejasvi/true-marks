/-
TM.Parse.Slot.Resid: **the row after the attention of a slot layer at a MARK**, column by column.  With
y1 = K.res x (K.attnPart grp A x), at a MARK p of a stream with the invariant, whose slots of the layer have one-hot selection
codes and whose integer row is 0 at the head output columns:
* at a column without an o row, y1 p c is x p c (the attention part is 0 there);
* at the column of a feature f (featsOf B), with js the position selPlace (Zr p) (f.head + b0) places before p,
  y1 p c = 2^oe times the normalised entry of the row js at the source column f.src (lemma S: TM.Parse.Slot.head_slot; the
  value row: vrow_val; the o row: orow_val; the residual addition is exact since x p c = 0 there).
-/
import TM.Parse.Slot.Copy2
import TM.Parse.GateFacts

set_option maxRecDepth 100000

open scoped BigOperators
open B16 NetSem

namespace TM.Parse.Slot

open NetSem NetSem2 NetSem2.M3 Cert M6att R1 Models.Qwen3_4B TM.Gen

variable {K : Kernel} {eps : ℝ} {Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}

/-- a normal bf16 number is at least 2^(ex - 127) in size -/
theorem abs_ge_ex {b : B16} (hb : 1 ≤ b.ex) : (2:ℝ) ^ ((b.ex : ℤ) - 127) ≤ |b.val| := by
  have hr := val_rep b hb
  rw [hr, abs_mul, abs_of_pos (by positivity : (0:ℝ) < (2:ℝ) ^ ((b.ex : ℤ) - 134))]
  have hm : (128:ℝ) ≤ |((if b.neg then -((128 + b.fr : ℕ) : ℤ) else ((128 + b.fr : ℕ) : ℤ)) : ℝ)| := by
    split_ifs <;> push_cast <;> [rw [abs_neg]; skip] <;> rw [abs_of_nonneg (by positivity)] <;> linarith
  have e : (2:ℝ) ^ ((b.ex : ℤ) - 127) = 128 * (2:ℝ) ^ ((b.ex : ℤ) - 134) := by
    rw [show ((b.ex : ℤ) - 127) = 7 + ((b.ex : ℤ) - 134) by ring, zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]; norm_num
  rw [e]
  exact mul_le_mul_of_nonneg_right hm (by positivity)

/-- the threshold of a column whose bits have an exponent field of at least 98 is at least 2^-29 -/
theorem thr_lo' (s : Fin 2560) (h : 98 ≤ fld TM.Parse.tqZ s.val / 128 % 256) :
    (2:ℝ) ^ (-29:ℤ) ≤ |(rowE TM.Parse.tqZ 2560 s).val| := by
  have hf : fld TM.Parse.tqZ s.val < 65536 := Nat.mod_lt _ (by norm_num)
  have hex : (rowE TM.Parse.tqZ 2560 s).ex = fld TM.Parse.tqZ s.val / 128 % 256 := by
    show (BitVec.ofNat 16 (fld TM.Parse.tqZ s.val)).toNat / 128 % 256 = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_lt_of_eq hf (by norm_num))]
  have h1 := abs_ge_ex (b := rowE TM.Parse.tqZ 2560 s) (by omega)
  have h2 : (2:ℝ) ^ (-29:ℤ) ≤ (2:ℝ) ^ (((rowE TM.Parse.tqZ 2560 s).ex : ℤ) - 127) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  linarith

/-- a feature of a block comes from an o row with one entry whose value row has one entry -/
theorem mem_featsOf {B : BlockData} {f : FeatC} (hf : f ∈ featsOf B) :
    ∃ r ∈ B.o, ∃ ii b src v, r.rest = [(ii, b)] ∧ restOf B.v ((ii / 128 / 4) * 128 + ii % 128) = some [(src, v)] ∧
      f = ⟨r.i, src, pexp b, ii / 128⟩ := by
  unfold featsOf at hf
  rw [List.mem_filterMap] at hf
  obtain ⟨r, hr, hm⟩ := hf
  refine ⟨r, hr, ?_⟩
  split at hm
  · rename_i ii b hrest
    split at hm
    · rename_i src v hv
      refine ⟨ii, b, src, v, hrest, hv, ?_⟩
      simp only [Option.some.injEq] at hm
      exact hm.symm
    · exact absurd hm (by simp)
  · exact absurd hm (by simp)

/-- the o row found for the output column of a feature is the feature's row -/
theorem find_of_nodup {rows : List RowSpec} (hnd : (rows.map (·.i)).Nodup) {r : RowSpec} (hr : r ∈ rows) :
    rows.find? (fun r' => r'.i == r.i) = some r := by
  induction rows with
  | nil => simp at hr
  | cons r0 rows ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.mp hr with h | h
    · subst h; simp
    · have hne : r0.i ≠ r.i := fun e => hnd.1 ⟨r, h, e.symm⟩
      rw [List.find?_cons_of_neg (by simpa using hne)]
      exact ih hnd.2 h

end TM.Parse.Slot

#print axioms TM.Parse.Slot.mem_featsOf
#print axioms TM.Parse.Slot.find_of_nodup
