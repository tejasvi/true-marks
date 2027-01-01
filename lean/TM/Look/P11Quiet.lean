/-
TM.Look.P11Quiet: layer 11 leaves every row but a MARK's unchanged (the clause `Stream11.ord` of P11).

Layer 11 has no MLP, and its attention writes only the 518 columns of POOL_A (LL_temp), at 2^-47 or 2^-48 times the head
outputs.  At an ordinary row the entries there are at least the table certificate's thresholds tq (HostFacts.thrOrd), at a YES
or GIVEN row they are the input row's (Yes10.keep; POOL_A holds no copy column), at least tqZ = tq there (PlainRow.thr; POOL_A
holds no reserved column).  So the joint paper's quiet-layer theorem (TM.Gen.layer_quiet2X', with the bound 2^24 on the key
rows) applies to the stream itself, read as a table of its rows, with every non-MARK position ordinary.  The block conditions
are the kernel check TM.Look.Chk.L11.block_ok.
-/
import TM.Look.L11Rows
import TM.Look.Chk.L11
import TM.Gen.BlockX

set_option maxRecDepth 100000

open NetSem NetSem2

namespace TM.Look.L11

open Cert TM.Parse TM.Gen

/-! ## 1. Facts of the data -/

/-- the output rows stand only at POOL_A columns -/
theorem o_zero_off {c : ℕ} (hc : c ∉ Q4.colPoolA) (i : ℕ) : entryBits B.o TM.Look.vq40 c i = 0 := by
  unfold entryBits
  have hnone : B.o.find? (fun r => r.i == c) = none := by
    rw [List.find?_eq_none]
    intro x hx
    have h := List.all_eq_true.mp o_rows x hx
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have hlen : Q4.colPoolA.length = 518 := by decide
    have hmem : x.i ∈ Q4.colPoolA := by
      have := h.1.2
      rw [← hlen] at this
      exact List.idxOf_lt_length_iff.mp this
    simp only [beq_iff_eq]
    intro he; rw [he] at hmem; exact hc hmem
  rw [hnone]

/-- layer 11's output matrix is 0 off POOL_A -/
theorem A11_o_zero_off (c : Fin dq) (hc : c.val ∉ Q4.colPoolA) (i : Fin Hq × HD mq) : A11.o c i = 0#16 := by
  show bentry B.o TM.Look.vq40 c.val (flatQ i) = 0#16
  unfold bentry; rw [o_zero_off hc]; rfl

/-- layer 11 has no MLP: its gate matrix is 0 -/
theorem A11_g_zero (j : Fin Fq) (c : Fin dq) : A11.g j c = 0#16 := by
  show bentry B.g TM.Look.vq40 j.val c.val = 0#16
  rfl

/-- on POOL_A the thresholds tqZ of the interface are the table certificate's tq -/
theorem tqZ_pool : (List.range 518).all (fun t =>
    fld Q4.tqZ (Q4.colPoolA.getD t 0) == fld Models.Qwen3_4B.tq (Q4.colPoolA.getD t 0)) = true := by decide +kernel

theorem thrZ_pool (c : Fin dq) (hc : c.val ∈ Q4.colPoolA) : thrZ c = Cert.rowE Models.Qwen3_4B.tq dq c := by
  obtain ⟨t, ht, hct⟩ : ∃ t, t < 518 ∧ Q4.colPoolA.getD t 0 = c.val := by
    obtain ⟨t, ht, he⟩ := List.getElem_of_mem hc
    refine ⟨t, ?_, ?_⟩
    · have : Q4.colPoolA.length = 518 := by decide
      omega
    · rw [List.getD_eq_getElem _ _ ht, he]
  have h := List.all_eq_true.mp tqZ_pool t (List.mem_range.mpr ht)
  rw [beq_iff_eq, hct] at h
  unfold thrZ Cert.rowE
  rw [h]

/-- the interface's thresholds tqZ are those of TM.Parse -/
theorem q4_tqZ' : Q4.tqZ = TM.Parse.tqZ := by decide

/-! ## 2. Rows of the streams -/

/-- a column of the width, read by `at'` -/
theorem at'_fin (r : Fin dq → B16) (c : Fin dq) : at' r c.val = (r c).val := by
  unfold at'; simp

/-- every entry of a MARK row after the parse is at most 1 in size (anchors 1, the rest within the norm budget) -/
theorem parseRow_le_one {pl : Option (TM.System1.Line Nm)} {r : Fin dq → B16} (h : ParseRow pl r) (c : Fin dq) :
    |(r c).val| ≤ 1 := by
  by_cases hc : c.val ∈ Q4.anchors
  · have := h.anchors c.val hc
    rw [at'_fin] at this
    rw [this]; norm_num
  · have hb := h.budget
    have hsq : (r c).val ^ 2 ≤ normRest r := by
      unfold normRest
      have := Finset.single_le_sum (f := fun c : Fin dq => if c.val ∈ Q4.anchors then 0 else (r c).val ^ 2)
        (fun i _ => by split_ifs <;> positivity) (Finset.mem_univ c)
      simpa [hc] using this
    have h1 : (r c).val ^ 2 ≤ 1 := by linarith
    exact (sq_le_one_iff_abs_le_one _).mp h1

/-- the copy values of a record are at most 5/4096 in size -/
theorem recCopyVal_le (n : Nm) (v i : ℕ) : |recCopyVal n v i| ≤ 5 / 4096 := by
  unfold recCopyVal
  split_ifs <;> norm_num

/-- a copy column is the copy column of some index below 60 -/
theorem copy_idx {c : ℕ} (hc : c ∈ Q4.colCopy) : ∃ i < 60, cCopy i = c := by
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem hc
  have hlen : Q4.colCopy.length = 60 := by decide
  exact ⟨i, by omega, by unfold cCopy; rw [List.getD_eq_getElem _ _ hi, he]⟩

/-- every entry of the stream after layer 10 is finite and at most 2^20 in size -/
theorem stream10_bound {host : Net Vq dq Hq Gq mq Fq} {rowE : Fin Vq → Fin dq → B16} (hHF : HostFacts host rowE)
    {parse : List (Fin Vq) → Option (TM.System1.Line Nm)} {T : ℕ} {ts : Fin T → Fin Vq} {x y : Fin T → Fin dq → B16}
    (hx : ParseOK host parse rowE ts x) (h10 : Stream10 parse ts x y) (j : Fin T) (c : Fin dq) :
    (y j c).fin ∧ |(y j c).val| ≤ 2 ^ 20 := by
  by_cases hm : ts j = q4.MARK
  · have hM := h10.mark j hm
    refine ⟨hM.fin c, ?_⟩
    by_cases he : c.val ∈ Q4.colCopy ∨ c.val ∈ payloadCols
    · rw [hM.erased c he]; norm_num
    · push Not at he
      rw [hM.keep c he.1 he.2]
      exact (parseRow_le_one (hx.marks j hm) c).trans (by norm_num)
  · have hin := hx.others j hm
    have hP := hHF.plain (ts j) hm
    by_cases hv : ts j = q4.YES ∨ ts j = q4.GIVEN
    · have hY := h10.verd j hv
      refine ⟨hY.fin c, ?_⟩
      by_cases hc : c.val ∈ Q4.colCopy
      · obtain ⟨i, hi, hci⟩ := copy_idx hc
        have hcopy := hY.copy
        cases hr : recAt parse ts j with
        | some nv =>
          rw [hr] at hcopy
          obtain ⟨n, v⟩ := nv
          have h1 := hcopy i hi
          rw [hci, at'_fin] at h1
          rw [h1]; exact (recCopyVal_le n v i).trans (by norm_num)
        | none =>
          rw [hr] at hcopy
          have h1 := hcopy.1 i hi
          rw [hci, at'_fin] at h1
          exact h1.trans (by norm_num)
      · rw [hY.keep c hc, hin]; exact hP.size c
    · push Not at hv
      rw [h10.ord j hm hv.1 hv.2, hin]
      exact ⟨hP.fin c, hP.size c⟩

/-- **layer 11 leaves every row but a MARK's unchanged** -/
theorem p11_ord {host : Net Vq dq Hq Gq mq Fq} {rowE : Fin Vq → Fin dq → B16} (hHF : HostFacts host rowE)
    {K : Kernel} (hK : KernelRules K 1000000 host)
    {parse : List (Fin Vq) → Option (TM.System1.Line Nm)} {T : ℕ} {ts : Fin T → Fin Vq} (hsh : Shape q4 ts)
    {x y : Fin T → Fin dq → B16} (hx : ParseOK host parse rowE ts x) (h10 : Stream10 parse ts x y)
    (j : Fin T) (hj : ts j ≠ q4.MARK) : K.layer host.grp A11 y j = y j := by
  obtain ⟨hK3, -⟩ := hK
  have heps : (0 : ℝ) < 1 / 1000000 := by norm_num
  have hdsz : Sz2 (normLens dq mq) 2560 := ⟨by norm_num, by simp [normLens, dq, mq]⟩
  have hmsz : Sz2 (normLens dq mq) (2 * 64) := ⟨by norm_num, by simp [normLens, dq, mq]⟩
  have hsq : Sh2 (shapes Vq dq Hq Gq mq Fq) (Fin 32 × HD 64) (Fin 2560) :=
    ⟨by simp, by simp [shapes, Fintype.card_prod, HD, Vq, dq, Hq, Gq, mq, Fq]⟩
  have hsk : Sh2 (shapes Vq dq Hq Gq mq Fq) (Fin 8 × HD 64) (Fin 2560) :=
    ⟨by simp, by simp [shapes, Fintype.card_prod, HD, Vq, dq, Hq, Gq, mq, Fq]⟩
  have hso : Sh2 (shapes Vq dq Hq Gq mq Fq) (Fin 2560) (Fin 32 × HD 64) :=
    ⟨by simp [Fintype.card_prod, HD], by simp [shapes, Fintype.card_prod, HD, Vq, dq, Hq, Gq, mq, Fq]⟩
  have hsg : Sh2 (shapes Vq dq Hq Gq mq Fq) (Fin 9728) (Fin 2560) := ⟨by simp, by simp [shapes, Vq, dq, Hq, Gq, mq, Fq]⟩
  have hsd : Sh2 (shapes Vq dq Hq Gq mq Fq) (Fin 2560) (Fin 9728) := ⟨by simp, by simp [shapes, Vq, dq, Hq, Gq, mq, Fq]⟩
  have hB := TM.Look.Chk.L11.block_ok hdsz hmsz hsq hsk hso hsg hsd
  have hall := stream10_bound hHF hx h10
  have hQ : Quiet2X (shapes Vq dq Hq Gq mq Fq) (normLens dq mq) A11 y (fun j => ts j ≠ q4.MARK) (1 / 1000000)
      ((TM.Look.Data.L11.B.bN : ℝ) / TM.Look.Data.L11.B.bD) 24 := {
    dpos := hB.dpos, dsz := hB.dsz, msz := hB.msz, hsz := hB.hsz, sq := hB.sq, sk := hB.sk, so := hB.so, sg := hB.sg,
    sd := hB.sd, n1 := hB.n1, n2 := hB.n2,
    emb := fun i hi c => by
      refine ⟨(hall i c).1, ?_, (hall i c).2⟩
      have hin := hx.others i hi
      have hP := hHF.plain (ts i) hi
      by_cases hv : ts i = q4.YES ∨ ts i = q4.GIVEN
      · have hY := h10.verd i hv
        by_cases hc : c.val ∈ Q4.colCopy
        · by_cases h0 : (y i c).val = 0
          · exact Or.inr (hY.pz c hc h0)
          · exact Or.inl h0
        · rw [hY.keep c hc, hin]; exact hP.zero c
      · push Not at hv
        rw [h10.ord i hi hv.1 hv.2, hin]; exact hP.zero c,
    q := hB.q, qb := hB.qb, k := hB.k, kb := hB.kb, qkX := hB.qkX, qn := hB.qn, kn := hB.kn, v := hB.vf, vb := hB.vb,
    βlo := hB.βlo, βhi := hB.βhi, o := hB.o, ob := hB.ob,
    oz := fun c => by
      by_cases hc : c.val ∈ Q4.colPoolA
      · rcases hB.oz c with h | h
        · exact Or.inl h
        · refine Or.inr fun i hi => h.trans ?_
          have hin := hx.others i hi
          have hP := hHF.plain (ts i) hi
          have hthr : |(Cert.rowE TM.Parse.tqZ 2560 c).val| ≤ |(y i c).val| := by
            have hz : Cert.rowE TM.Parse.tqZ 2560 c = thrZ c := by
              unfold thrZ; rw [q4_tqZ']
            rw [hz]
            by_cases hv : ts i = q4.YES ∨ ts i = q4.GIVEN
            · have hY := h10.verd i hv
              have hnc : c.val ∉ Q4.colCopy := by
                intro hcc
                have : (List.filter (fun t => decide (t ∈ Q4.colCopy)) Q4.colPoolA).length = 0 := by decide
                have hmem : c.val ∈ List.filter (fun t => decide (t ∈ Q4.colCopy)) Q4.colPoolA := by
                  simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨hc, hcc⟩
                rw [List.length_eq_zero_iff] at this
                rw [this] at hmem; exact absurd hmem (by simp)
              rw [hY.keep c hnc, hin]
              exact hP.thr c
            · push Not at hv
              rw [h10.ord i hi hv.1 hv.2, hin]
              exact hP.thr c
          have h1024 : (0 : ℝ) < 1024 := by norm_num
          exact div_le_div_of_nonneg_right hthr h1024.le
      · exact Or.inl fun i => by rw [A11_o_zero_off c hc i, val_zero16],
    g := hB.g, gb := hB.gb, u := hB.u, ub := hB.ub, dn := hB.dn,
    gate := fun i => Or.inl fun c => by rw [A11_g_zero i c, val_zero16] }
  exact layer_quiet2X' hK3.toOk2 heps hQ y j j hsh.1 hall rfl hj

end TM.Look.L11
