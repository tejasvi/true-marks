/-
TM.Parse.Attn1: the row after the attention part of layer 1 (TM.Parse.Lay1.A) at a MARK p, column by column (the hand-over to the
class gates): the joint paper's R1.Attn4B, restated for layer 1's 32 heads, value and output rows (TM.Parse.Rows1) and thresholds
tqZ.  With y1 = K.res x (K.attnPart grp A x), on a text whose rows up to p are a MARK's input rows or ordinary rows (`RowAt`):
* at the 10 anchors, y1 p c = 1 (bits 16256);
* at an output column c (`isOut c`: its output row has one entry, of the head h = oJ c / 128, dimension oJ c % 128, weight bits
  oW c, 2^-49 .. 2^-47), with js = p - (h + 1): if the row at js is ordinary, y1 p c is finite, nonzero, and exactly (bv (oW c))
  times the normalised entry of that row at the source column oSrc c of the head's value row; if js holds a MARK's input row,
  y1 p c = +0;
* at every other column, y1 p c = +0.
Heads: TM.Parse.HInst1.head_mk1 (with the profile numbers `HInst1.NumsAll`); exact scaling: TM.Parse.Rows1.scale_down.
-/
import TM.Parse.Rows1
import TM.Parse.HInst1

set_option maxRecDepth 100000

open scoped BigOperators
open B16 NetSem

namespace TM.Parse.Attn1

open NetSem NetSem2 NetSem2.M3 Cert M6att R1 TM.Parse.Lay1 TM.Parse.Rows1 Models.Qwen3_4B

variable {K : Kernel} {eps : ℝ} {Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}

/-! ### the output columns as data -/

/-- the output row of column c exists -/
def isOut (c : ℕ) : Bool := (Data.L01.B.o.find? (fun r => r.i == c)).isSome
/-- its entry index j = h * 128 + f -/
def oJ (c : ℕ) : ℕ := ((Data.L01.B.o.find? (fun r => r.i == c)).map (fun r => (r.rest.headD (0, 0)).1)).getD 0
/-- its weight bits -/
def oW (c : ℕ) : ℕ := ((Data.L01.B.o.find? (fun r => r.i == c)).map (fun r => (r.rest.headD (0, 0)).2)).getD 0
/-- the source column of the value row i -/
def vsrc (i : ℕ) : ℕ := ((Data.L01.B.v.find? (fun r => r.i == i)).map (fun r => (r.rest.headD (0, 0)).1)).getD 0
/-- the head of an output column -/
def oHead (c : ℕ) : ℕ := oJ c / 128
/-- the source column of an output column: the column of its head's value row -/
def oSrc (c : ℕ) : Fin 2560 := ⟨vsrc (oJ c / 128 / 4 * 128 + oJ c % 128) % 2560, Nat.mod_lt _ (by norm_num)⟩

theorem o_out (c : ℕ) (hc : isOut c = true) :
    18 ≤ c ∧ c < 2560 ∧ oJ c < 4096 ∧ (oW c = 9984 ∨ oW c = 10112 ∨ oW c = 10240) ∧
    (∀ j', entryBits Data.L01.B.o vq c j' = if oJ c = j' then oW c else 0) ∧
    (Data.L01.B.v.find? (fun r' => r'.i == oJ c / 128 / 4 * 128 + oJ c % 128)).isSome = true := by
  unfold isOut at hc
  cases hf : Data.L01.B.o.find? (fun r => r.i == c) with
  | none => rw [hf] at hc; exact absurd hc (by decide)
  | some r =>
    have hmem := List.mem_of_find?_eq_some hf
    have hri : r.i = c := by
      have := List.find?_some hf
      simpa using this
    have hr := List.all_eq_true.mp chk_orows r hmem
    have hov := List.all_eq_true.mp chk_ov r hmem
    beta_reduce at hov
    simp only [Bool.and_eq_true, Bool.or_eq_true, Option.isNone_iff_eq_none, decide_eq_true_eq, beq_iff_eq] at hr
    obtain ⟨⟨⟨⟨⟨hv, h18⟩, hlt⟩, hrest⟩, hj⟩, hw⟩ := hr
    rw [hri] at h18 hlt
    have hoJ : oJ c = (r.rest.headD (0, 0)).1 := by unfold oJ; rw [hf]; rfl
    have hoW : oW c = (r.rest.headD (0, 0)).2 := by unfold oW; rw [hf]; rfl
    rw [hoJ, hoW]
    generalize hq : r.rest.headD (0, 0) = q at hrest hj hw hov ⊢
    refine ⟨h18, hlt, hj, ?_, fun j' => ?_, hov⟩
    · rcases hw with (h | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · simp only [entryBits, hf, hv, hrest, restAt]

theorem o_none (c : ℕ) (hc : isOut c = false) (j : ℕ) : entryBits Data.L01.B.o vq c j = 0 := by
  unfold isOut at hc
  cases hf : Data.L01.B.o.find? (fun r => r.i == c) with
  | none => simp [entryBits, hf]
  | some r => rw [hf] at hc; simp at hc

theorem v_src (i : ℕ) (hs : (Data.L01.B.v.find? (fun r => r.i == i)).isSome = true) :
    18 ≤ vsrc i ∧ vsrc i < 2560 ∧ 98 ≤ fld TM.Parse.tqZ (vsrc i) / 128 % 256 ∧
      ∀ c, entryBits Data.L01.B.v vq i c = if vsrc i = c then 16256 else 0 := by
  cases hf : Data.L01.B.v.find? (fun r => r.i == i) with
  | none => rw [hf] at hs; exact absurd hs (by decide)
  | some r =>
    have hmem := List.mem_of_find?_eq_some hf
    have hr := List.all_eq_true.mp chk_vrows r hmem
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, decide_eq_true_eq, beq_iff_eq] at hr
    obtain ⟨⟨⟨⟨⟨hv, -⟩, hrest⟩, h18⟩, hlt⟩, hthr⟩ := hr
    have hvs : vsrc i = (r.rest.headD (0, 0)).1 := by unfold vsrc; rw [hf]; rfl
    rw [hvs]
    generalize hsd : (r.rest.headD (0, 0)).1 = s at hrest h18 hlt hthr ⊢
    refine ⟨h18, hlt, hthr, fun c => ?_⟩
    simp only [entryBits, hf, hv, hrest, restAt]

/-! ### small facts -/

theorem anc_le (c : Fin 2560) (h : c ∈ KeyInst1.ancF) : c.val ≤ 17 := by
  simp only [KeyInst1.ancF, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with h | h | h | h | h | h | h | h | h | h <;> (rw [h]; decide)

theorem not_anc (c : Fin 2560) (h : 18 ≤ c.val) : c ∉ KeyInst1.ancF := fun ha => by
  have := anc_le c ha; omega

theorem iv_w (w : ℕ) (hw : w = 9984 ∨ w = 10112 ∨ w = 10240) :
    ∃ k : ℕ, 47 ≤ k ∧ k ≤ 49 ∧ (bv w).fin ∧ 1 ≤ (bv w).ex ∧ (bv w).val = (2:ℝ) ^ (-(k:ℤ)) := by
  rcases hw with h | h | h <;> subst h
  · refine ⟨49, by norm_num, by norm_num, by decide, by decide, ?_⟩
    rw [val_iv, show iv 9984 = 2 ^ 84 by decide]; norm_num [zpow_neg]
  · refine ⟨48, by norm_num, by norm_num, by decide, by decide, ?_⟩
    rw [val_iv, show iv 10112 = 2 ^ 85 by decide]; norm_num [zpow_neg]
  · refine ⟨47, by norm_num, by norm_num, by decide, by decide, ?_⟩
    rw [val_iv, show iv 10240 = 2 ^ 86 by decide]; norm_num [zpow_neg]

/-- the threshold of a column whose bits have an exponent field of at least 98 is at least 2^-29 -/
theorem thr_lo (s : Fin 2560) (h : 98 ≤ fld TM.Parse.tqZ s.val / 128 % 256) : (2:ℝ) ^ (-29:ℤ) ≤ |(rowE TM.Parse.tqZ 2560 s).val| := by
  have hf : fld TM.Parse.tqZ s.val < 65536 := Nat.mod_lt _ (by norm_num)
  have hex : (rowE TM.Parse.tqZ 2560 s).ex = fld TM.Parse.tqZ s.val / 128 % 256 := by
    show (BitVec.ofNat 16 (fld TM.Parse.tqZ s.val)).toNat / 128 % 256 = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_lt_of_eq hf (by norm_num))]
  have h1 := abs_val_ge_ex1 (b := rowE TM.Parse.tqZ 2560 s) (by omega)
  have h2 : (2:ℝ) ^ (-29:ℤ) ≤ (2:ℝ) ^ (((rowE TM.Parse.tqZ 2560 s).ex : ℤ) - 127) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  linarith

/-- an ordinary input row: the table certificate's facts for its entries -/
def OrdRow (r : Fin 2560 → B16) : Prop :=
  ∀ c, (r c).fin ∧ ((r c).val ≠ 0 ∨ r c = 0#16) ∧ |(r c).val| ≤ 2 ^ 20 ∧ |(rowE TM.Parse.tqZ 2560 c).val| ≤ |(r c).val|

/-- the rows up to a mark: marker rows, or ordinary rows with the veto condition (margin Kv) -/
def RowAt (Kv eps : ℝ) {T : ℕ} (x : Fin T → Fin 2560 → B16) (j : Fin T) : Prop :=
  (∀ c, x j c = if c ∈ KeyInst1.ancF then bv 16256 else 0#16) ∨
  (OrdRow (x j) ∧ ∑ c, vecV vq 2560 c * (x j c).val + (∑ c, |vecV vq 2560 c * (x j c).val|) / 100 ≤ -Kv * rho eps (x j))

set_option maxHeartbeats 4000000 in
/-- **the normalised entry of an ordinary row at a column of threshold >= 2^-29** is at least 2^-51 in size (and at most 5120) -/
theorem norm_lo {m0 : ℕ} (hK : K.Ok2 eps m0 Tmax Ws Ns) (heps : 0 < eps) (heps1 : eps ≤ 1) (hd : Sz2 Ns 2560)
    (n1 : Fin 2560 → B16) (hn1 : ∀ c, n1 c = bv 16256)
    {T : ℕ} (x : Fin T → Fin 2560 → B16) (j : Fin T) (hx : ∀ c, (x j c).fin ∧ |(x j c).val| ≤ 2 ^ 20)
    (s : Fin 2560) (hs : (2:ℝ) ^ (-29:ℤ) ≤ |(x j s).val|) :
    (K.norm n1 x j s).fin ∧ (2:ℝ) ^ (-51:ℤ) ≤ |(K.norm n1 x j s).val| ∧ |(K.norm n1 x j s).val| ≤ 2 * 2560 := by
  have hw : ∀ c, (n1 c).fin ∧ (n1 c).val = 1 := fun c => by rw [hn1]; exact bv_one
  obtain ⟨h1, h2, h3⟩ := ord_norm2 hK heps hw (by norm_num) hd x j hx s
  refine ⟨h1, ?_, by exact_mod_cast h2⟩
  have hρ := rho_pos heps (x j)
  have hsq : ∀ c, (x j c).val ^ 2 ≤ ((2:ℝ) ^ 20) ^ 2 := by
    intro c
    have h0 := abs_nonneg (x j c).val
    have h20 := (hx c).2
    rw [← sq_abs]
    exact pow_le_pow_left₀ h0 h20 2
  have hsum : ∑ c, (x j c).val ^ 2 ≤ ∑ _c : Fin 2560, ((2:ℝ) ^ 20) ^ 2 := Finset.sum_le_sum fun c _ => hsq c
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hρ2 : rho eps (x j) ^ 2 ≤ (2:ℝ) ^ 42 := by
    rw [rho_sq heps, Fintype.card_fin]
    have hdiv : (∑ c, (x j c).val ^ 2) / ((2560 : ℕ) : ℝ) ≤ (2:ℝ) ^ 40 := by
      rw [div_le_iff₀ (by norm_num)]
      push_cast at hsum ⊢
      nlinarith
    have : (2:ℝ) ^ 40 + 1 ≤ (2:ℝ) ^ 42 := by norm_num
    linarith
  have hρ21 : rho eps (x j) ≤ (2:ℝ) ^ 21 := by nlinarith
  set q := (x j s).val / rho eps (x j) with hq
  have hqlo : (2:ℝ) ^ (-50:ℤ) ≤ |q| := by
    rw [hq, abs_div, abs_of_pos hρ, le_div_iff₀ hρ]
    have e : (2:ℝ) ^ (-50:ℤ) * (2:ℝ) ^ 21 = (2:ℝ) ^ (-29:ℤ) := by norm_num [zpow_neg]
    calc (2:ℝ) ^ (-50:ℤ) * rho eps (x j) ≤ (2:ℝ) ^ (-50:ℤ) * (2:ℝ) ^ 21 :=
          mul_le_mul_of_nonneg_left hρ21 (by positivity)
      _ = (2:ℝ) ^ (-29:ℤ) := e
      _ ≤ |(x j s).val| := hs
  have h4 : |q| - |(K.norm n1 x j s).val - q| ≤ |(K.norm n1 x j s).val| := by
    have := abs_sub_abs_le_abs_sub q (K.norm n1 x j s).val
    rw [abs_sub_comm] at this
    linarith
  have e1 : (2:ℝ) ^ (-51:ℤ) + (2:ℝ) ^ (-134:ℤ) ≤ (2:ℝ) ^ (-50:ℤ) * (199 / 200) := by norm_num [zpow_neg]
  have h6 : |q| * (199 / 200) - (2:ℝ) ^ (-134:ℤ) ≤ |(K.norm n1 x j s).val| := by linarith
  have h7 : (2:ℝ) ^ (-50:ℤ) * (199 / 200) ≤ |q| * (199 / 200) := mul_le_mul_of_nonneg_right hqlo (by norm_num)
  have key1 : (2:ℝ) ^ (-51:ℤ) ≤ (2:ℝ) ^ (-50:ℤ) * (199 / 200) - (2:ℝ) ^ (-134:ℤ) := le_sub_iff_add_le.mpr e1
  have key2 : (2:ℝ) ^ (-50:ℤ) * (199 / 200) - (2:ℝ) ^ (-134:ℤ) ≤ |q| * (199 / 200) - (2:ℝ) ^ (-134:ℤ) :=
    sub_le_sub_right h7 _
  exact key1.trans (key2.trans h6)

theorem flatQ_inj32 (i i' : Fin 32 × HD 64) (he : flatQ i = flatQ i') : i = i' := by
  obtain ⟨h, f1, f2⟩ := i
  obtain ⟨h', f1', f2'⟩ := i'
  simp only [flatQ] at he
  have := f1.isLt; have := f2.isLt; have := f1'.isLt; have := f2'.isLt
  have e1 : h.val = h'.val := by omega
  have e2 : f1.val = f1'.val := by omega
  have e3 : f2.val = f2'.val := by omega
  rw [Fin.ext e1, Fin.ext e2, Fin.ext e3]

/-! ### the heads -/

set_option maxHeartbeats 4000000 in
/-- every head output of a layer of the 4B shapes is finite and at most 2^29 in size -/
theorem heads_bd (hK : K.Ok3 eps 1000000 64 Tmax Pmax Ws Ns) (heps : eps = ((1:ℕ):ℝ) / ((1000000:ℕ):ℝ))
    (hd : Sz2 Ns 2560) (hm : Sz2 Ns 128) (hsq : Sh2 Ws (Fin 32 × HD 64) (Fin 2560)) (hsk : Sh2 Ws (Fin 8 × HD 64) (Fin 2560))
    {A : Layer 2560 32 8 64 9728} {β Kv0 : ℝ} {vq0 : ℕ} {thr0 : Fin 2560 → B16}
    (hB : BlockOK Ws Ns A β (vecV vq0 2560) Kv0 thr0) (hβ : β ≤ 2 ^ 20) (hAn1 : ∀ c, A.n1 c = bv 16256)
    (grp : Fin 32 → Fin 8) {T : ℕ} (hTm : T ≤ Tmax)
    (x : Fin T → Fin 2560 → B16) (hxb : ∀ j c, (x j c).fin ∧ |(x j c).val| ≤ 2 ^ 20) (p : Fin T) (i : Fin 32 × HD 64) :
    (K.heads grp A (K.norm A.n1 x) i.1 p i.2).fin ∧ |(K.heads grp A (K.norm A.n1 x) i.1 p i.2).val| ≤ 2 ^ 29 := by
  have heps0 : 0 < eps := by rw [heps]; norm_num
  have hw1 : ∀ c, (A.n1 c).fin ∧ (A.n1 c).val = 1 := fun c => by rw [hAn1]; exact bv_one
  have hab : ∀ j c, (K.norm A.n1 x j c).fin ∧ |(K.norm A.n1 x j c).val| ≤ 2 * 2560 := by
    intro j c
    have h := ord_norm2 hK.toOk2 heps0 hw1 (by norm_num) hd x j (hxb j) c
    exact ⟨h.1, h.2.1⟩
  have hm2 : Sz2 Ns (2 * 64) := hm
  have hin := fun j => inner_bd2 hK.toOk2 heps0 true A (by norm_num) hd hm2 (by norm_num) hsq hsk hB.q hB.qb
    hB.k hB.kb hB.qn hB.kn (K.norm A.n1 x) j (hab j)
  have hvb' : ∀ i, ∑ c, |(A.v i c).val| ≤ 2 ^ 14 := by
    intro i
    have h1 := hB.vb i
    have h2 : (0:ℝ) ≤ ∑ c, |(A.v i c).val| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    push_cast at h1
    nlinarith
  have hvbd : ∀ a' j f, (K.vRows grp A (K.norm A.n1 x) a' j f).fin ∧
      |(K.vRows grp A (K.norm A.n1 x) a' j f).val| ≤ 2 ^ 28 := by
    intro a' j f
    have := lin_bd2 hK.toOk2 A.v (K.norm A.n1 x) j (grp a', f) hsk (fun c => hB.vf _ c) (fun c => (hab j c).1)
      (sum_prod_le _ _ (hvb' (grp a', f)) (fun c => (hab j c).2) (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
      (s := 24) (by
        rw [Finset.sum_add_distrib]
        have h2 : ∑ c : Fin 2560, |(K.norm A.n1 x j c).val| ≤ ∑ _c : Fin 2560, (2 * 2560 : ℝ) :=
          Finset.sum_le_sum fun c _ => (hab j c).2
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
        have h1 := hvb' (grp a', f)
        have : (2:ℝ) ^ (24:ℤ) = 16777216 := by norm_num
        push_cast at h2
        linarith)
    refine ⟨this.1, this.2.trans ?_⟩
    have : (2:ℝ) ^ ((24:ℤ) - 124) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
    linarith
  have hres := hK.toOk2.attn_bd (K.qRows A (K.norm A.n1 x)) (fun h => K.kRows A (K.norm A.n1 x) (grp h))
    (K.vRows grp A (K.norm A.n1 x)) (by simp [HD]) (by simp [HD]) hTm
    (fun a' j f => ⟨((hin j).1 a' f).1, ((hin j).1 a' f).2.trans (by norm_num)⟩)
    (fun a' j f => ⟨((hin j).2 (grp a') f).1, ((hin j).2 (grp a') f).2.trans (by norm_num)⟩)
    (fun a' j f => ⟨(hvbd a' j f).1, (hvbd a' j f).2.trans (by norm_num)⟩) i.1 p i.2 (2 ^ 28)
    (fun j _ => (hvbd i.1 j i.2).2)
  exact ⟨hres.1, hres.2.trans (by norm_num)⟩

/-! ### the row after the attention part at a mark -/

set_option maxHeartbeats 16000000 in
/-- **the row after the attention part at a mark p**, column by column, for any layer of the 4B shapes whose value and output rows
are those of layer 1 (`hAv`, `hAo`) and whose reading heads copy the value at their distance (`hhead`, from
TM.Parse.HInst1.head_mk1) -/
theorem y1_gen (hK : K.Ok3 eps 1000000 64 Tmax Pmax Ws Ns) (heps : eps = ((1:ℕ):ℝ) / ((1000000:ℕ):ℝ))
    (hd : Sz2 Ns 2560) (hm : Sz2 Ns 128) (hsq : Sh2 Ws (Fin 32 × HD 64) (Fin 2560))
    (hsk : Sh2 Ws (Fin 8 × HD 64) (Fin 2560)) (hso : Sh2 Ws (Fin 2560) (Fin 32 × HD 64))
    {A : Layer 2560 32 8 64 9728} {β Kv0 : ℝ} {vq0 : ℕ} {thr0 : Fin 2560 → B16}
    (hB : BlockOK Ws Ns A β (vecV vq0 2560) Kv0 thr0) (hβ : β ≤ 2 ^ 20) (hAn1 : ∀ c, A.n1 c = bv 16256)
    (hAo : ∀ (c : Fin 2560) (i : Fin 32 × HD 64), A.o c i = bv (entryBits Data.L01.B.o vq c.val (flatQ i)))
    (hAv : ∀ (i : Fin 8 × HD 64) (c : Fin 2560), A.v i c = bv (entryBits Data.L01.B.v vq (flatQ i) c.val))
    (grp : Fin 32 → Fin 8) (hgrp : ∀ h : Fin 32, h.val < 32 → (grp h).val = h.val / 4)
    {T : ℕ} (hTm : T ≤ Tmax) (x : Fin T → Fin 2560 → B16) (p : Fin T)
    (hxb : ∀ j c, (x j c).fin ∧ |(x j c).val| ≤ 2 ^ 20)
    (hhead : ∀ (h : Fin 32) (f : HD 64) (js : Fin T), h.val < 32 → js.val + (h.val + 1) = p.val →
      Nrm (K.vRows grp A (K.norm A.n1 x) h js f) →
      (K.heads grp A (K.norm A.n1 x) h p f).fin ∧
        (K.heads grp A (K.norm A.n1 x) h p f).val = (K.vRows grp A (K.norm A.n1 x) h js f).val)
    (hxp : ∀ c, x p c = if c ∈ KeyInst1.ancF then bv 16256 else 0#16) (c : Fin 2560) :
    (c ∈ KeyInst1.ancF → K.res x (K.attnPart grp A x) p c = bv 16256) ∧
    (isOut c.val = false → c ∉ KeyInst1.ancF → K.res x (K.attnPart grp A x) p c = 0#16) ∧
    (isOut c.val = true → ∀ js : Fin T, js.val + (oHead c.val + 1) = p.val →
      (OrdRow (x js) → (K.res x (K.attnPart grp A x) p c).fin ∧
        (K.res x (K.attnPart grp A x) p c).val = (bv (oW c.val)).val * (K.norm A.n1 x js (oSrc c.val)).val ∧
        (K.res x (K.attnPart grp A x) p c).val ≠ 0 ∧ (2:ℝ) ^ (-100:ℤ) ≤ |(K.res x (K.attnPart grp A x) p c).val| ∧
        |(K.res x (K.attnPart grp A x) p c).val| ≤ (2:ℝ) ^ (-32:ℤ)) ∧
      ((∀ c', x js c' = if c' ∈ KeyInst1.ancF then bv 16256 else 0#16) →
        K.res x (K.attnPart grp A x) p c = 0#16)) := by
  have heps0 : 0 < eps := by rw [heps]; norm_num
  have heps1 : eps ≤ 1 / 10 ^ 5 := by rw [heps]; norm_num
  have hw1 : ∀ c, (A.n1 c).fin ∧ (A.n1 c).val = 1 := fun c => by rw [hAn1]; exact bv_one
  have haf : ∀ j c', (K.norm A.n1 x j c').fin := fun j c' =>
    (ord_norm2 hK.toOk2 heps0 hw1 (by norm_num) hd x j (hxb j) c').1
  have hhd := fun (i : Fin 32 × HD 64) => heads_bd hK heps hd hm hsq hsk hB hβ hAn1 grp hTm x hxb p i
  have hattn : K.attnPart grp A x p c =
      K.lin A.o (fun p (i : Fin 32 × HD 64) => K.heads grp A (K.norm A.n1 x) i.1 p i.2) p c := rfl
  have hzero : isOut c.val = false → (K.attnPart grp A x p c).fin ∧ (K.attnPart grp A x p c).val = 0 := by
    intro hc
    rw [hattn]
    exact lin_zero2 hK.toOk2 A.o _ p c hso (fun i => hB.o c i) (fun i => (hhd i).1)
      (fun i => by rw [hAo, o_none c.val hc, bv_zero, NetSem2.val_zero16, zero_mul])
  refine ⟨fun hca => ?_, fun hc hna => ?_, fun hc js hjs => ?_⟩
  · -- an anchor: the attention part is 0 there
    have hc : isOut c.val = false := by
      cases hb : isOut c.val with
      | false => rfl
      | true => have := (o_out c.val hb).1; have := anc_le c hca; omega
    obtain ⟨hz1, hz2⟩ := hzero hc
    have hx1 : x p c = bv 16256 := by rw [hxp c, if_pos hca]
    have hr := M3.res_absorb hK.toOk2 x (K.attnPart grp A x) p c (by rw [hx1]; exact bv_one.1) hz1
      (by rw [hx1, bv_one.2]; norm_num) (by rw [hz2, abs_zero, hx1, bv_one.2]; norm_num) (by rw [hx1, bv_one.2]; norm_num)
    rw [hr, hx1]
  · -- no output row, no anchor
    obtain ⟨hz1, hz2⟩ := hzero hc
    have hx0 : x p c = 0#16 := by rw [hxp c, if_neg hna]
    exact M3.res_pz hK.toOk2 x (K.attnPart grp A x) p c hx0 hz1 hz2
  · -- an output column
    obtain ⟨h18, hlt, hj, hw, hoent, hvs⟩ := o_out c.val hc
    obtain ⟨k, hk45, hk48, hwf, hwex, hwv⟩ := iv_w (oW c.val) hw
    have hjs' : js.val + (oJ c.val / 128 + 1) = p.val := hjs
    generalize hjd : oJ c.val = j at hj hoent hvs hjs'
    obtain ⟨h, hhv⟩ : ∃ h : Fin 32, h.val = j / 128 := ⟨⟨j / 128, by omega⟩, rfl⟩
    obtain ⟨f, hfv⟩ : ∃ f : HD 64, flatF f = j % 128 :=
      ⟨(⟨j % 128 / 64, by omega⟩, ⟨j % 128 % 64, by omega⟩), by show j % 128 / 64 * 64 + j % 128 % 64 = j % 128; omega⟩
    have hh17 : h.val < 32 := h.isLt
    have hflq : flatQ (h, f) = j := by rw [flatQ_eq', hfv, hhv]; omega
    have hgh : (grp h).val = j / 128 / 4 := by rw [hgrp h hh17, hhv]
    have hvi : flatQ (grp h, f) = j / 128 / 4 * 128 + j % 128 := by rw [flatQ_eq', hfv, hgh]
    obtain ⟨hs18, hslt, hsthr, hvent⟩ := v_src _ hvs
    generalize hsd : vsrc (j / 128 / 4 * 128 + j % 128) = s at hs18 hslt hsthr hvent
    have hsF : oSrc c.val = ⟨s, hslt⟩ := by
      apply Fin.ext
      show vsrc (oJ c.val / 128 / 4 * 128 + oJ c.val % 128) % 2560 = s
      rw [hjd, hsd]; exact Nat.mod_eq_of_lt hslt
    have hv1 : A.v (grp h, f) ⟨s, hslt⟩ = bv 16256 := by
      rw [hAv, hvi, hvent]; simp
    have hv0 : ∀ c' : Fin 2560, c' ≠ ⟨s, hslt⟩ → (A.v (grp h, f) c').val = 0 := by
      intro c' hc'
      rw [hAv, hvi, hvent, if_neg (fun he => hc' (Fin.ext he.symm)), bv_zero, NetSem2.val_zero16]
    have ho1 : A.o c (h, f) = bv (oW c.val) := by
      rw [hAo, hoent, hflq, if_pos rfl]
    have ho0 : ∀ i : Fin 32 × HD 64, i ≠ (h, f) → (A.o c i).val = 0 := by
      intro i hi
      rw [hAo, hoent, if_neg (fun he => hi (flatQ_inj32 i (h, f) (he.symm.trans hflq.symm))), bv_zero,
        NetSem2.val_zero16]
    have hjsh : js.val + (h.val + 1) = p.val := by rw [hhv]; exact hjs'
    have hx0 : x p c = 0#16 := by rw [hxp c, if_neg (not_anc c h18)]
    refine ⟨fun hord => ?_, fun hmk => ?_⟩
    · -- an ordinary row at js
      have hxj : ∀ c', (x js c').fin ∧ |(x js c').val| ≤ 2 ^ 20 := fun c' => ⟨(hord c').1, (hord c').2.2.1⟩
      have hxs : (2:ℝ) ^ (-29:ℤ) ≤ |(x js ⟨s, hslt⟩).val| := (thr_lo ⟨s, hslt⟩ hsthr).trans (hord _).2.2.2
      obtain ⟨hnf, hnlo, hnhi⟩ := norm_lo hK.toOk2 heps0 (by rw [heps]; norm_num) hd A.n1 hAn1 x js hxj ⟨s, hslt⟩ hxs
      have hbex : 76 ≤ (K.norm A.n1 x js ⟨s, hslt⟩).ex := by
        have := ex_ge_of_abs (K.norm A.n1 x js ⟨s, hslt⟩) (-51) hnlo; omega
      have hbex2 : (K.norm A.n1 x js ⟨s, hslt⟩).ex ≤ 140 := by
        have := ex_le_of_abs (K.norm A.n1 x js ⟨s, hslt⟩) 13 (by norm_num) (hnhi.trans (by norm_num)); omega
      have hNb : Nrm (K.norm A.n1 x js ⟨s, hslt⟩) := nrm_of_ex (by omega)
      have hval : (K.vRows grp A (K.norm A.n1 x) h js f).fin ∧
          (K.vRows grp A (K.norm A.n1 x) h js f).val = (K.norm A.n1 x js ⟨s, hslt⟩).val :=
        M3.lin_single hK A.v (K.norm A.n1 x) js (grp h, f) hsk (fun c' => hB.vf _ c') (haf js) ⟨s, hslt⟩
          (fun c' hc' => by rw [hv0 c' hc', zero_mul]) (b := K.norm A.n1 x js ⟨s, hslt⟩) hnf (by omega) (by omega)
          (by rw [hv1, bv_one.2, one_mul]) ⟨by rw [hv1]; exact nrm_of_ex (by decide), hNb⟩
      have hNv : Nrm (K.vRows grp A (K.norm A.n1 x) h js f) := by
        have h1 := hNb; unfold Nrm at h1 ⊢; rw [hval.2]; exact h1
      have hhd2 := hhead h f js hh17 hjsh hNv
      obtain ⟨hb'f, hb'ex, hb'v⟩ := scale_down (K.norm A.n1 x js ⟨s, hslt⟩) k (by omega) hnf
      have hattv : (K.attnPart grp A x p c).fin ∧
          (K.attnPart grp A x p c).val = (scaled (K.norm A.n1 x js ⟨s, hslt⟩) k).val := by
        rw [hattn]
        refine M3.lin_single hK A.o (fun p (i : Fin 32 × HD 64) => K.heads grp A (K.norm A.n1 x) i.1 p i.2)
          p c hso (fun i => hB.o c i) (fun i => (hhd i).1) (h, f) (fun i hi => by rw [ho0 i hi, zero_mul])
          (b := scaled (K.norm A.n1 x js ⟨s, hslt⟩) k) hb'f (by rw [hb'ex]; omega) (by rw [hb'ex]; omega) ?_ ?_
        · show (A.o c (h, f)).val * (K.heads grp A (K.norm A.n1 x) h p f).val = _
          rw [ho1, hwv, hhd2.2, hval.2, hb'v]
        · refine ⟨by rw [ho1]; exact nrm_of_ex hwex, ?_⟩
          show Nrm (K.heads grp A (K.norm A.n1 x) h p f)
          have h1 := hNb; unfold Nrm at h1 ⊢; rw [hhd2.2, hval.2]; exact h1
      have hb0 : (K.norm A.n1 x js ⟨s, hslt⟩).val ≠ 0 := by
        intro h0; rw [h0, abs_zero] at hnlo
        have : (0:ℝ) < (2:ℝ) ^ (-51:ℤ) := by positivity
        linarith
      have hne : (scaled (K.norm A.n1 x js ⟨s, hslt⟩) k).val ≠ 0 := by
        rw [hb'v]; exact mul_ne_zero (by positivity) hb0
      have hbig : |(K.attnPart grp A x p c).val| ≤ (2:ℝ) ^ (120:ℤ) := by
        rw [hattv.2, hb'v, abs_mul, abs_of_pos (by positivity : (0:ℝ) < (2:ℝ) ^ (-(k:ℤ)))]
        have h1 : (2:ℝ) ^ (-(k:ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
        have h3 : (0:ℝ) ≤ |(K.norm A.n1 x js ⟨s, hslt⟩).val| := abs_nonneg _
        calc (2:ℝ) ^ (-(k:ℤ)) * |(K.norm A.n1 x js ⟨s, hslt⟩).val| ≤ 1 * (2 * 2560) :=
              mul_le_mul h1 hnhi h3 (by norm_num)
          _ ≤ (2:ℝ) ^ (120:ℤ) := by norm_num
      have hres := M3.res_exact hK.toOk2 x (K.attnPart grp A x) p c (by rw [hx0]; decide) hattv.1
        (b := K.attnPart grp A x p c) hattv.1 (by rw [hx0, NetSem2.val_zero16, zero_add]) hbig
      refine ⟨hres.1, ?_, ?_, ?_, ?_⟩
      · rw [hres.2, hattv.2, hb'v, hwv, hsF]
      · rw [hres.2, hattv.2]; exact hne
      · rw [hres.2, hattv.2, hb'v, abs_mul, abs_of_pos (by positivity : (0:ℝ) < (2:ℝ) ^ (-(k:ℤ)))]
        have h1 : (2:ℝ) ^ (-49:ℤ) ≤ (2:ℝ) ^ (-(k:ℤ)) := zpow_le_zpow_right₀ (by norm_num) (by omega)
        calc (2:ℝ) ^ (-100:ℤ) = (2:ℝ) ^ (-49:ℤ) * (2:ℝ) ^ (-51:ℤ) := by norm_num
          _ ≤ (2:ℝ) ^ (-(k:ℤ)) * |(K.norm A.n1 x js ⟨s, hslt⟩).val| :=
              mul_le_mul h1 hnlo (by positivity) (by positivity)
      · rw [hres.2, hattv.2, hb'v, abs_mul, abs_of_pos (by positivity : (0:ℝ) < (2:ℝ) ^ (-(k:ℤ)))]
        have h1 : (2:ℝ) ^ (-(k:ℤ)) ≤ (2:ℝ) ^ (-45:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
        have h3 : (0:ℝ) ≤ |(K.norm A.n1 x js ⟨s, hslt⟩).val| := abs_nonneg _
        calc (2:ℝ) ^ (-(k:ℤ)) * |(K.norm A.n1 x js ⟨s, hslt⟩).val| ≤ (2:ℝ) ^ (-45:ℤ) * (2 * 2560) :=
              mul_le_mul h1 hnhi h3 (by positivity)
          _ ≤ (2:ℝ) ^ (-32:ℤ) := by norm_num [zpow_neg]
    · -- a mark at js
      have hs_na : (⟨s, hslt⟩ : Fin 2560) ∉ KeyInst1.ancF := not_anc _ hs18
      have hn0 := mark_norm16 hK heps0 heps1 hd A.n1 hAn1 x js KeyInst1.ancF KeyInst1.ancF_card hmk ⟨s, hslt⟩
      rw [if_neg hs_na] at hn0
      have hval0 : (K.vRows grp A (K.norm A.n1 x) h js f).fin ∧ (K.vRows grp A (K.norm A.n1 x) h js f).val = 0 :=
        lin_zero2 hK.toOk2 A.v (K.norm A.n1 x) js (grp h, f) hsk (fun c' => hB.vf _ c') (haf js) (fun c' => by
          by_cases hc' : c' = ⟨s, hslt⟩
          · rw [hc', hn0.2, mul_zero]
          · rw [hv0 c' hc', zero_mul])
      have hNv : Nrm (K.vRows grp A (K.norm A.n1 x) h js f) := Or.inl hval0.2
      have hhd2 := hhead h f js hh17 hjsh hNv
      have hatt0 : (K.attnPart grp A x p c).fin ∧ (K.attnPart grp A x p c).val = 0 := by
        rw [hattn]
        exact lin_zero2 hK.toOk2 A.o _ p c hso (fun i => hB.o c i) (fun i => (hhd i).1) (fun i => by
          by_cases hi : i = (h, f)
          · subst hi
            show (A.o c (h, f)).val * (K.heads grp A (K.norm A.n1 x) h p f).val = 0
            rw [hhd2.2, hval0.2, mul_zero]
          · rw [ho0 i hi, zero_mul])
      exact M3.res_pz hK.toOk2 x _ p c hx0 hatt0.1 hatt0.2

set_option maxHeartbeats 4000000 in
/-- **the row after the attention part of layer 1 at a MARK p** (the hand-over to the class gates), on a text whose rows up to
p are a MARK's input rows or ordinary rows (`RowAt`) -/
theorem y1_col (hK : K.Ok3 eps 1000000 64 Tmax Pmax Ws Ns) (heps : eps = ((1:ℕ):ℝ) / ((1000000:ℕ):ℝ))
    (hE : K.EqRowsW Ws Tmax) (hd : Sz2 Ns 2560) (hm : Sz2 Ns 128) (hsq : Sh2 Ws (Fin 32 × HD 64) (Fin 2560))
    (hsk : Sh2 Ws (Fin 8 × HD 64) (Fin 2560)) (hso : Sh2 Ws (Fin 2560) (Fin 32 × HD 64))
    {β Kv0 : ℝ} {thr0 : Fin 2560 → B16} (hB : BlockOK Ws Ns A β (vecV vq 2560) Kv0 thr0) (hβ : β ≤ 2 ^ 20)
    (hN : HInst1.NumsAll) (grp : Fin 32 → Fin 8) (hgrp : ∀ h : Fin 32, h.val < 32 → (grp h).val = h.val / 4)
    {T : ℕ} (hT4 : T ≤ 4096) (hTm : T ≤ Tmax) (hPm : 4096 ≤ Pmax)
    (x : Fin T → Fin 2560 → B16) (p : Fin T)
    (hxb : ∀ j c, (x j c).fin ∧ |(x j c).val| ≤ 2 ^ 20)
    {Kv : ℝ} (hKv : 456 ≤ Kv) (hrow : ∀ j : Fin T, j ≤ p → RowAt Kv eps x j)
    (hxp : ∀ c, x p c = if c ∈ KeyInst1.ancF then bv 16256 else 0#16) (c : Fin 2560) :
    (c ∈ KeyInst1.ancF → K.res x (K.attnPart grp A x) p c = bv 16256) ∧
    (isOut c.val = false → c ∉ KeyInst1.ancF → K.res x (K.attnPart grp A x) p c = 0#16) ∧
    (isOut c.val = true → ∀ js : Fin T, js.val + (oHead c.val + 1) = p.val →
      (OrdRow (x js) → (K.res x (K.attnPart grp A x) p c).fin ∧
        (K.res x (K.attnPart grp A x) p c).val = (bv (oW c.val)).val * (K.norm A.n1 x js (oSrc c.val)).val ∧
        (K.res x (K.attnPart grp A x) p c).val ≠ 0 ∧ (2:ℝ) ^ (-100:ℤ) ≤ |(K.res x (K.attnPart grp A x) p c).val| ∧
        |(K.res x (K.attnPart grp A x) p c).val| ≤ (2:ℝ) ^ (-32:ℤ)) ∧
      ((∀ c', x js c' = if c' ∈ KeyInst1.ancF then bv 16256 else 0#16) →
        K.res x (K.attnPart grp A x) p c = 0#16)) := by
  have hrow' : ∀ j' : Fin T, j' ≤ p → (∀ c', x j' c' = if c' ∈ KeyInst1.ancF then bv 16256 else 0#16) ∨
      ∑ c', vecV vq 2560 c' * (x j' c').val + (∑ c', |vecV vq 2560 c' * (x j' c').val|) / 100 ≤ -Kv * rho eps (x j') := by
    intro j' hj'
    rcases hrow j' hj' with h1 | ⟨-, h2⟩
    · exact Or.inl h1
    · exact Or.inr h2
  exact y1_gen hK heps hd hm hsq hsk hso (A := A) hB hβ A_n1 (fun _ _ => rfl) (fun _ _ => rfl) grp hgrp hTm x p
    hxb (fun h f js _ hjs hn => HInst1.head_mk1 hK heps hE hd hm hsq hsk hB hβ hN grp hT4 hTm hPm x p hxb hKv hrow' hxp h
      js hjs f hn) hxp c

end TM.Parse.Attn1
