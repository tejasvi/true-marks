/-
TM.Parse.Slot.HeadX: one design-(A) head at a MARK for a layer whose query and key rows are bounded by 2^X (X ≤ 37), as the slot
heads of layers 8 and 9 (their query rows hold 32 library queries each; TM.Parse.Chk.L08/L09 give BlockOKX with X = 24).
`head4AX` is R1.Head4A.head4A with
* TM.Gen.BlockOKX in place of BlockOK (queries and keys at most 2^35 by TM.Gen.inner_bd2X);
* the keys -1 asked only in the head's own group (layers 8 and 9 have key rows in groups 0 and 1 only);
* the ending by the pick lemma TM.Look.attn_pick_of_levels (contract v3), with the floor (Ptgt - SK) / sqrt 128 of the
  target and the bound (exD + slack) / sqrt 128 of every other position (M3.HeadGen.score_near).
-/
import R1.Head4A
import TM.Gen.BlockX
import TM.Look.Heads

set_option maxRecDepth 100000

open scoped BigOperators
open B16 NetSem

namespace TM.Parse.Slot

open NetSem NetSem2 NetSem2.M3 Cert M6att R1 TM.Gen

variable {K : Kernel} {eps : ℝ} {Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}

set_option maxHeartbeats 4000000 in
/-- **one design-(A) head at a MARK, query and key rows up to 2^X: exact copy of the value at distance δ** -/
theorem head4AX (hK : K.Ok3 eps 1000000 64 Tmax Pmax Ws Ns) (heps : eps = ((1:ℕ):ℝ) / ((1000000:ℕ):ℝ))
    {A : Layer 2560 32 8 64 9728} {β Kv0 : ℝ} {vq : Nat} {thr : Fin 2560 → B16} {X : ℕ}
    (hB : BlockOKX Ws Ns A β (vecV vq 2560) Kv0 thr X) (hβ : β ≤ 2 ^ 20) (hAn1 : ∀ c, A.n1 c = bv 16256)
    (grp : Fin 32 → Fin 8) {T : ℕ} (hT4 : T ≤ 4096) (hTm : T ≤ Tmax) (hPm : 4096 ≤ Pmax)
    (x : Fin T → Fin 2560 → B16) (p : Fin T)
    (hxb : ∀ j c, (x j c).fin ∧ |(x j c).val| ≤ 2 ^ 20) (h : Fin 32)
    (hkey : ∀ j : Fin T, j ≤ p → ∀ f,
      (K.norm A.kn (fun (i : Fin 8 × Fin T) f => K.lin A.k (K.norm A.n1 x) i.2 (i.1, f)) (grp h, j) f).fin ∧
      (K.norm A.kn (fun (i : Fin 8 × Fin T) f => K.lin A.k (K.norm A.n1 x) i.2 (i.1, f)) (grp h, j) f).val = -1)
    {Qv : HD 64 → ℝ}
    (hQ : ∀ f, (K.norm A.qn (fun (i : Fin 32 × Fin T) f => K.lin A.q (K.norm A.n1 x) i.2 (i.1, f)) (h, p) f).fin ∧
      (K.norm A.qn (fun (i : Fin 32 × Fin T) f => K.lin A.q (K.norm A.n1 x) i.2 (i.1, f)) (h, p) f).val = Qv f)
    {NX : Fin 64 → ℝ} {δ : ℕ} {Ptgt Poth SK : ℝ} (N : HeadNums4A Qv NX δ Ptgt Poth SK) (hδ : 1 ≤ δ)
    (js : Fin T) (hjs : js.val + δ = p.val) (f : HD 64) (hn : Nrm (K.vRows grp A (K.norm A.n1 x) h js f)) :
    (K.heads grp A (K.norm A.n1 x) h p f).fin ∧
      (K.heads grp A (K.norm A.n1 x) h p f).val = (K.vRows grp A (K.norm A.n1 x) h js f).val := by
  have heps0 : 0 < eps := by rw [heps]; norm_num
  have hw1 : ∀ c, (A.n1 c).fin ∧ (A.n1 c).val = 1 := fun c => by rw [hAn1]; exact bv_one
  set a := K.norm A.n1 x with ha
  have hab : ∀ j c, (a j c).fin ∧ |(a j c).val| ≤ 2 * 2560 := by
    intro j c
    have h := ord_norm2 hK.toOk2 heps0 hw1 (by norm_num) hB.dsz x j (hxb j) c
    exact ⟨h.1, h.2.1⟩
  have hin := fun j => inner_bd2X hK.toOk2 heps0 A (by norm_num) hB.dsz hB.msz (by norm_num) hB.sq hB.sk hB.qkX hB.q hB.qb
    hB.k hB.kb hB.qn hB.kn a j (hab j)
  have hqa : ∀ a' j f, (K.qRows A a a' j f).fin ∧ |(K.qRows A a a' j f).val| ≤ (2:ℝ) ^ (40:ℤ) :=
    fun a' j f => ⟨((hin j).1 a' f).1, ((hin j).1 a' f).2.trans (by norm_num)⟩
  have hka : ∀ a' j f, (K.kRows A a (grp a') j f).fin ∧ |(K.kRows A a (grp a') j f).val| ≤ (2:ℝ) ^ (40:ℤ) :=
    fun a' j f => ⟨((hin j).2 (grp a') f).1, ((hin j).2 (grp a') f).2.trans (by norm_num)⟩
  have hvb' : ∀ i, ∑ c, |(A.v i c).val| ≤ 2 ^ 14 := by
    intro i
    have h1 := hB.vb i
    have h2 : (0:ℝ) ≤ ∑ c, |(A.v i c).val| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    push_cast at h1
    nlinarith
  have hvbd : ∀ a' j f, (K.vRows grp A a a' j f).fin ∧ |(K.vRows grp A a a' j f).val| ≤ 2 ^ 28 := by
    intro a' j f
    have := lin_bd2 hK.toOk2 A.v a j (grp a', f) hB.sk (fun c => hB.vf _ c) (fun c => (hab j c).1)
      (sum_prod_le _ _ (hvb' (grp a', f)) (fun c => (hab j c).2) (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
      (s := 24) (by
        rw [Finset.sum_add_distrib]
        have h2 : ∑ c : Fin 2560, |(a j c).val| ≤ ∑ _c : Fin 2560, (2 * 2560 : ℝ) :=
          Finset.sum_le_sum fun c _ => (hab j c).2
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
        have h1 := hvb' (grp a', f)
        have : (2:ℝ) ^ (24:ℤ) = 16777216 := by norm_num
        push_cast at h2
        linarith)
    refine ⟨this.1, this.2.trans ?_⟩
    have : (2:ℝ) ^ ((24:ℤ) - 124) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
    linarith
  have hva : ∀ a' j f, (K.vRows grp A a a' j f).fin ∧ |(K.vRows grp A a a' j f).val| ≤ (2:ℝ) ^ (100:ℤ) :=
    fun a' j f => ⟨(hvbd a' j f).1, (hvbd a' j f).2.trans (by norm_num)⟩
  -- positions
  have hpT : p.val < 4096 := lt_of_lt_of_le p.isLt hT4
  have hpP : p.val < Pmax := lt_of_lt_of_le hpT hPm
  have hjP : ∀ j : Fin T, j ≤ p → j.val < Pmax := fun j hj => lt_of_le_of_lt (Fin.le_def.mp hj) hpP
  have hjsp : js ≤ p := Fin.le_def.mpr (by omega)
  -- query and keys
  set Xq : Fin 32 → Fin T → HD 64 → B16 := fun h j f =>
    K.norm A.qn (fun (i : Fin 32 × Fin T) f => K.lin A.q a i.2 (i.1, f)) (h, j) f with hXq
  set Xk : Fin 8 → Fin T → HD 64 → B16 := fun g j f =>
    K.norm A.kn (fun (i : Fin 8 × Fin T) f => K.lin A.k a i.2 (i.1, f)) (g, j) f with hXk
  have hxq : ∀ f, (Xq h p f).fin ∧ |(Xq h p f).val| ≤ (2:ℝ) ^ (40:ℤ) :=
    fun f => ⟨(hQ f).1, by rw [(hQ f).2]; exact (N.qb f).trans (by norm_num)⟩
  have hxk : ∀ j ≤ p, ∀ f, (Xk (grp h) j f).fin ∧ |(Xk (grp h) j f).val| ≤ (2:ℝ) ^ (40:ℤ) := by
    intro j hj f
    exact ⟨(hkey j hj f).1, by rw [(hkey j hj f).2]; norm_num⟩
  have hsq128 : Real.sqrt (Fintype.card (HD 64)) = Real.sqrt 128 := by rw [card_HD64]
  have hlo := sqrt128_lo
  have hhi := sqrt128_hi
  -- size
  have hsz : ∀ j ≤ p, ∑ f, |(K.rope Xq h p f).val * (K.rope Xk (grp h) j f).val| ≤
      4096 * Real.sqrt (Fintype.card (HD 64)) := by
    intro j hj
    rw [hsq128]
    have hz := size_class hK Xq Xk h (grp h) p j hpP (hjP j hj) hxq (hxk j hj) Qv (fun _ => -1) (fun f => (hQ f).2)
      (fun f => (hkey j hj f).2) NX (fun _ => 99 / 70) N.nx0 (fun _ => by norm_num) N.nx (fun i => by norm_num) SK
      (by
        have e : ∀ i, psz (fun _ : HD 64 => (-1:ℝ)) i = 2 := fun i => by norm_num [psz]
        simp only [e]
        exact N.sk)
    have e : ∑ i, NX i * (99 / 70) = ∑ i : Fin 64, NX i * (99 / 70) := rfl
    linarith [N.sz]
  -- exD and slack
  have hexd : ∀ j ≤ p, exD 1000000 (Xq h p) (Xk (grp h) j) p j = exDot 1000000 Qv (fun _ => -1) ((p.val - j.val : ℕ) : ℝ) ∧
      slk (Xq h p) (Xk (grp h) j) ≤ SK := by
    intro j hj
    obtain ⟨e1, e2⟩ := exd_class (Xq h p) (Xk (grp h) j) p j hj Qv (fun _ => -1) (fun f => (hQ f).2) (fun f => (hkey j hj f).2)
    refine ⟨e1, ?_⟩
    rw [e2]
    have e : ∀ i, psz (fun _ : HD 64 => (-1:ℝ)) i = 2 := fun i => by norm_num [psz]
    simp only [e]
    exact N.sk
  -- the ending: the pick lemma
  have hs := sqrt_card_pos (m := 64) (by norm_num)
  set sq := Real.sqrt (Fintype.card (HD 64)) with hsqdef
  have hh : TM.Look.HeadOK 64 Tmax (K.qRows A a) (fun a' => K.kRows A a (grp a')) (K.vRows grp A a) :=
    ⟨cardHD 64, by rw [cardHD]; norm_num, hTm, hqa, hka, hva⟩
  have hsz' : ∀ j ≤ p, ∑ f, |(K.qRows A a h p f).val * (K.kRows A a (grp h) j f).val| ≤
      4096 * Real.sqrt (Fintype.card (HD 64)) := hsz
  refine TM.Look.attn_pick_of_levels hK hh h p js hjsp hsz' (lo := (Ptgt - SK) / sq)
    (fun j => (exD 1000000 (Xq h p) (Xk (grp h) j) p j + slk (Xq h p) (Xk (grp h) j)) / sq) ?_ ?_ ?_ f hn
  · -- the floor of the target
    have hjsP : js.val < Pmax := lt_of_le_of_lt (Fin.le_def.mp hjsp) hpP
    obtain ⟨b1, -⟩ := score_near hK (by norm_num) Xq Xk h (grp h) p js hpP hjsP hxq (hxk js hjsp)
    obtain ⟨e1, e2⟩ := hexd js hjsp
    rw [e1, show ((p.val - js.val : ℕ) : ℝ) = (δ : ℝ) by rw [show p.val - js.val = δ by omega]] at b1
    have hpk := N.pk
    rw [div_le_iff₀ hs]
    show Ptgt - SK ≤ score (K.rope Xq h p) (K.rope Xk (grp h) js) * sq
    linarith
  · -- every other position below its bound
    intro j hj _
    have hjP' := hjP j hj
    obtain ⟨-, a2⟩ := score_near hK (by norm_num) Xq Xk h (grp h) p j hpP hjP' hxq (hxk j hj)
    rw [le_div_iff₀ hs]
    exact a2
  · -- the lead of 200
    intro j hj hne
    obtain ⟨e1, e2⟩ := hexd j hj
    have hnd : p.val - j.val ≠ δ := by
      intro h0; apply hne; exact Fin.ext (by have := Fin.le_def.mp hj; omega)
    have hpo := N.po (p.val - j.val) (by omega) hnd
    have hmg := N.mg
    rw [e1]
    have hsq' : sq = Real.sqrt 128 := hsq128
    rw [div_add' _ _ _ hs.ne', div_le_div_iff_of_pos_right hs]
    rw [hsq'] at *
    linarith
end TM.Parse.Slot

#print axioms TM.Parse.Slot.head4AX
