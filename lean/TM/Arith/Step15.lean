/-
TM.Arith.Step15: layer 15 at a MARK row after the look-up.
* `markIn15`, `units15_ok`: what the units of layer 15 see and need at the row after layer 14;
* `out15`: on the support of u_v the row after layer 15 is exactly u_v 2^49 (v = verdict1 of the row's line and look-ups),
  and off it the row after layer 14.
-/
import TM.Arith.Step14

set_option maxRecDepth 100000

open scoped BigOperators
open B16 NetSem NetSem2

namespace TM.Arith

open TM TM.System1 TM.Arith.Data

variable {host : Net Vq dq Hq Gq mq Fq} {K : Kernel} {base : ℝ}

/-! ### Facts -/

theorem iface_arith_disj : ifaceCols.all (fun c => !Q4.colArith.contains c) = true := by decide +kernel
theorem units15_len : units15.length ≤ Fq := by decide +kernel
theorem units15_size : units15.all (sizeTest 196) = true := by decide +kernel

theorem uVecB_abs (v : Verdict) (c : ℕ) : |uVecB v c| ≤ 63 := by
  unfold uVecB
  cases v <;> simp only <;> split_ifs <;> norm_num

theorem not_arith_of_iface {c : ℕ} (hc : c ∈ ifaceCols) : c ∉ Q4.colArith := by
  intro h'
  have := List.all_eq_true.mp iface_arith_disj c hc
  simp only [Bool.not_eq_true'] at this
  have h2 : Q4.colArith.contains c = true := List.elem_iff.mpr h'
  rw [h2] at this; exact absurd this (by decide)

theorem arith_of_A1 {c : ℕ} (hc : c ∈ A1cols) : c ∈ Q4.colArith :=
  List.elem_iff.mp (List.all_eq_true.mp A1cols_arith c hc)

theorem arith_of_A2 {c : ℕ} (hc : c ∈ A2cols) : c ∈ Q4.colArith :=
  List.elem_iff.mp (List.all_eq_true.mp A2cols_arith c hc)

theorem not_A1_of_A2 {c : ℕ} (hc : c ∈ A2cols) : c ∉ A1cols := by
  intro h'
  have := List.all_eq_true.mp A12_disj c hc
  simp only [Bool.not_eq_true'] at this
  have h2 : A1cols.contains c = true := List.elem_iff.mpr h'
  rw [h2] at this; exact absurd this (by decide)

/-! ### What layer 15 reads -/

/-- the gate form of a unit of layer 15 reads interface columns and the outputs of layers 13 and 14 -/
theorem read15 {u : UnitP} (hu : u ∈ units15) {c : ℕ} (hc : anc c = false)
    (hb : bitsAt u.gl c ≠ 0 ∨ bitsAt u.ul c ≠ 0) : c ∈ ifaceCols ∨ c ∈ A1cols ∨ c ∈ A2cols := by
  obtain ⟨x, hx, rfl⟩ : ∃ x ∈ List.zip units15 a3plan, x.1 = u := by
    have h := exists_zip_left a3_len hu
    obtain ⟨b, hb⟩ := h
    exact ⟨(u, b), hb, rfl⟩
  have h := a3_ok x hx
  obtain ⟨_, _, _, hnd, _, hwg, _, hne, _⟩ := a3chk_parts h
  rcases hb with hb | hb
  · rcases bitsAt_cases x.1.gl c with h0 | ⟨e, he, rfl, _⟩
    · exact absurd h0 hb
    · have hm : e ∈ nonAnc x.1.gl := by
        unfold nonAnc; rw [List.mem_filter]; exact ⟨he, by simp [hc]⟩
      unfold coefEqB at hwg
      simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at hwg
      obtain ⟨l, hl, hle⟩ := hwg.2 e hm
      have hcol : e.1 ∈ (x.2.1.1.map (·.1)) := by
        rw [← nbeq_iff.mp hle]; exact List.mem_map_of_mem hl
      -- the plan's gate forms read interface columns and the outputs of layers 13 and 14
      have hx2 : x.2 ∈ a3plan := (List.of_mem_zip hx).2
      unfold a3plan at hx2
      rcases List.mem_cons.mp hx2 with h2 | h2
      · rw [h2] at hcol; exact absurd hcol List.not_mem_nil
      · obtain ⟨u', hu', hxu⟩ := List.mem_map.mp h2
        rw [← hxu] at hcol
        obtain ⟨l', hl', hl'1⟩ := List.mem_map.mp hcol
        have hc15 := List.all_eq_true.mp (List.all_eq_true.mp cols15_ok u' hu') l' hl'
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hc15
        rw [← hl'1]
        rcases hc15.1 with (h3 | h3) | h3
        · exact Or.inl (mem_of_mask h3)
        · exact Or.inr (Or.inl (mem_of_mask h3))
        · exact Or.inr (Or.inr (mem_of_mask h3))
  · exfalso
    rcases bitsAt_cases x.1.ul c with h0 | ⟨e, he, rfl, _⟩
    · exact hb h0
    · have hm : e ∈ nonAnc x.1.ul := by
        unfold nonAnc; rw [List.mem_filter]; exact ⟨he, by simp [hc]⟩
      rw [hne] at hm
      exact absurd hm List.not_mem_nil

/-! ### Layer 15 at a MARK row -/

/-- the codes after layer 14, on the interface and the arithmetic's columns -/
theorem z2_code {pl : Option (Line Nm)} {lk : Fin 14 → Option ℕ} {r : Fin dq → B16} (hr : LookRow pl lk r) {c : ℕ}
    (hc : c ∈ ifaceCols ++ Q4.colArith) :
    at' r c + ((LinZ.coef (a1list (zRow r)) c : ℝ) + (LinZ.coef (a2list (z1 (zRow r))) c : ℝ)) * (2:ℝ) ^ (-14:ℤ) =
      (z2 (zRow r) c : ℝ) * (2:ℝ) ^ (-14:ℤ) := by
  rw [zRow_code hr c hc]
  unfold z2 z1
  push_cast
  ring

/-- **what the units of layer 15 see at the row after layer 14** -/
theorem markIn15 {pl : Option (Line Nm)} {lk : Fin 14 → Option ℕ} {r : Fin dq → B16} (hr : LookRow pl lk r)
    (hpl : LineOK pl) (r2 : Fin dq → B16)
    (h2 : ∀ c, (r2 c).fin ∧ (r2 c).val = (r c).val + ((LinZ.coef (a1list (zRow r)) c.val : ℝ) +
      (LinZ.coef (a2list (z1 (zRow r))) c.val : ℝ)) * (2:ℝ) ^ (-14:ℤ)) :
    MarkIn units15 (z2 (zRow r)) r2 where
  fin c := by
    refine ⟨(h2 c).1, ?_⟩
    rw [(h2 c).2]
    have ha := (lr_small hr c).2
    have hb1 : |(LinZ.coef (a1list (zRow r)) c.val : ℝ)| ≤ 196 := by exact_mod_cast (write13 hr hpl c.val).2
    have hb2 : |(LinZ.coef (a2list (z1 (zRow r))) c.val : ℝ)| ≤ 1 := by exact_mod_cast (write14 hr hpl c.val).2
    have h2' : (0:ℝ) < (2:ℝ) ^ (-14:ℤ) := by positivity
    have h3 : (2:ℝ) ^ (-14:ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
    have h4 := abs_add_le (LinZ.coef (a1list (zRow r)) c.val : ℝ) (LinZ.coef (a2list (z1 (zRow r))) c.val : ℝ)
    calc |(r c).val + ((LinZ.coef (a1list (zRow r)) c.val : ℝ) + (LinZ.coef (a2list (z1 (zRow r))) c.val : ℝ)) *
          (2:ℝ) ^ (-14:ℤ)|
        ≤ |(r c).val| + |(LinZ.coef (a1list (zRow r)) c.val : ℝ) + (LinZ.coef (a2list (z1 (zRow r))) c.val : ℝ)| *
          (2:ℝ) ^ (-14:ℤ) := by refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_of_pos h2']
      _ ≤ 1 + 197 * 1 := by nlinarith [abs_nonneg ((LinZ.coef (a1list (zRow r)) c.val : ℝ) +
            (LinZ.coef (a2list (z1 (zRow r))) c.val : ℝ))]
      _ ≤ 2 ^ 20 := by norm_num
  ancOne c h := by
    rw [(h2 c).2, coef_off (by rw [a1list_cols]; exact off_cols A1_off (Or.inl h)),
      coef_off (by rw [a2list_cols]; exact off_cols A2_off (Or.inl h)), lr_anc hr c h]; simp
  vetoZero c h := by
    rw [(h2 c).2, coef_off (by rw [a1list_cols]; exact off_cols A1_off (Or.inr h)),
      coef_off (by rw [a2list_cols]; exact off_cols A2_off (Or.inr h)), lr_veto hr c h]; simp
  read c ha _ hb := by
    obtain ⟨u, hu, hb'⟩ := hb
    have hc : c.val ∈ ifaceCols ++ Q4.colArith := by
      rcases read15 hu ha hb' with h | h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (arith_of_A1 h)
      · exact List.mem_append_right _ (arith_of_A2 h)
    rw [(h2 c).2, ← at'_val]
    exact z2_code hr hc
  sq := by
    have hcross : ∀ c : Fin dq, (r2 c).val ^ 2 = (r c).val ^ 2 +
        (((LinZ.coef (a1list (zRow r)) c.val : ℤ) ^ 2 : ℤ) : ℝ) * (2:ℝ) ^ (-28:ℤ) +
        (((LinZ.coef (a2list (z1 (zRow r))) c.val : ℤ) ^ 2 : ℤ) : ℝ) * (2:ℝ) ^ (-28:ℤ) := by
      intro c
      rw [(h2 c).2]
      have h28 : (2:ℝ) ^ (-28:ℤ) = (2:ℝ) ^ (-14:ℤ) * (2:ℝ) ^ (-14:ℤ) := by
        rw [← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]; norm_num
      by_cases h1 : LinZ.coef (a1list (zRow r)) c.val = 0
      · by_cases h2' : LinZ.coef (a2list (z1 (zRow r))) c.val = 0
        · rw [h1, h2']; simp
        · have hc : c.val ∈ A2cols := by rw [← a2list_cols (z1 (zRow r))]; exact coef_mem_cols h2'
          rw [h1, ← at'_val, hr.arith c.val (arith_of_A2 hc), h28]; push_cast; ring
      · have hc : c.val ∈ A1cols := by rw [← a1list_cols (zRow r)]; exact coef_mem_cols h1
        have h2' : LinZ.coef (a2list (z1 (zRow r))) c.val = 0 := by
          apply coef_off
          rw [a2list_cols]
          intro h'
          exact not_A1_of_A2 h' hc
        rw [h2', ← at'_val, hr.arith c.val (arith_of_A1 hc), h28]; push_cast; ring
    rw [Finset.sum_congr rfl fun c _ => hcross c, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.sum_mul]
    have hs1 : ∑ c : Fin dq, (((LinZ.coef (a1list (zRow r)) c.val : ℤ) ^ 2 : ℤ) : ℝ) ≤ 168361 := by
      have := sum_sq_coef (a1_nd (zRow r)) (a1_lt (zRow r))
      have h2' : ∑ c : Fin dq, (LinZ.coef (a1list (zRow r)) c.val) ^ 2 ≤ 168361 := by
        rw [this]; exact a1_sq_any hr hpl
      exact_mod_cast h2'
    have hs2 : ∑ c : Fin dq, (((LinZ.coef (a2list (z1 (zRow r))) c.val : ℤ) ^ 2 : ℤ) : ℝ) ≤ 24 := by
      have hnd : ((a2list (z1 (zRow r))).map (·.1)).Nodup := by
        rw [a2list_cols]; exact (by decide +kernel : A2cols.Nodup)
      have hlt : ∀ e ∈ a2list (z1 (zRow r)), e.1 < dq := fun e he => by
        have h : e.1 ∈ A2cols := by rw [← a2list_cols (z1 (zRow r))]; exact List.mem_map_of_mem he
        exact nblt_iff.mp (List.all_eq_true.mp (by decide +kernel : A2cols.all (fun c => Nat.blt c dq) = true) e.1 h)
      have := sum_sq_coef hnd hlt
      have h2' : ∑ c : Fin dq, (LinZ.coef (a2list (z1 (zRow r))) c.val) ^ 2 ≤ 24 := by
        rw [this]; exact a2_sq (a2_bin hr hpl)
      exact_mod_cast h2'
    have hr2 := lr_sq hr
    have h28 : (0:ℝ) < (2:ℝ) ^ (-28:ℤ) := by positivity
    have h28' : (168385:ℝ) * (2:ℝ) ^ (-28:ℤ) ≤ 7 / 10000 := by norm_num
    nlinarith

/-! ### The units of layer 15 -/

theorem zip15 {u : UnitP} (hu : u ∈ units15) : ∃ x ∈ List.zip units15 a3plan, x.1 = u := by
  obtain ⟨b, hb⟩ := exists_zip_left a3_len hu
  exact ⟨(u, b), hb, rfl⟩

theorem lin15 {x : UnitP × (LinZ × ℤ) × LinZ} (hx : x ∈ List.zip units15 a3plan) {l : ℕ × ℤ} (hl : l ∈ x.2.1.1) :
    (l.1 ∈ ifaceCols ∨ l.1 ∈ A1cols ∨ l.1 ∈ A2cols) ∧ vetoMask.testBit l.1 = false := by
  have hx2 : x.2 ∈ a3plan := (List.of_mem_zip hx).2
  unfold a3plan at hx2
  rcases List.mem_cons.mp hx2 with h2 | h2
  · rw [h2] at hl; exact absurd hl List.not_mem_nil
  · obtain ⟨u', hu', hxu⟩ := List.mem_map.mp h2
    rw [← hxu] at hl
    have hc15 := List.all_eq_true.mp (List.all_eq_true.mp cols15_ok u' hu') l hl
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hc15
    refine ⟨?_, hc15.2⟩
    rcases hc15.1 with (h3 | h3) | h3
    · exact Or.inl (mem_of_mask h3)
    · exact Or.inr (Or.inl (mem_of_mask h3))
    · exact Or.inr (Or.inr (mem_of_mask h3))

theorem gl15 {x : UnitP × (LinZ × ℤ) × LinZ} (hx : x ∈ List.zip units15 a3plan) {e : ℕ × ℕ} (he : e ∈ x.1.gl)
    (ha : anc e.1 = false) : ∃ l ∈ x.2.1.1, l.1 = e.1 := by
  obtain ⟨_, _, _, _, _, hwg, _⟩ := a3chk_parts (a3_ok x hx)
  have hm : e ∈ nonAnc x.1.gl := by
    unfold nonAnc; rw [List.mem_filter]; exact ⟨he, by simp [ha]⟩
  unfold coefEqB at hwg
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at hwg
  obtain ⟨l, hl, hle⟩ := hwg.2 e hm
  exact ⟨l, hl, nbeq_iff.mp hle⟩

/-- **the static facts of the units of layer 15** -/
theorem unitStatic15 : ∀ u ∈ units15, UnitStatic vetoT u := by
  intro u hu
  obtain ⟨x, hx, rfl⟩ := zip15 hu
  obtain ⟨hcg, hcu, _, hnd, hcol, hwg, hanc, hne, _, _, hadg, hadu, hdn⟩ := a3chk_parts (a3_ok x hx)
  refine ⟨rowDec_of (s0 := 17) (s1 := 3) (fun c => rfl) hdn hadg,
    rowDec_of (s0 := 10) (s1 := -4) (fun c => rfl) (by rw [hne]; simp) hadu, ?_, ?_,
    enc_of_kv (kv_of_qall qchk15 x.1 (List.of_mem_zip hx).1), fun c hc => anc_noveto' hc⟩
  · intro c hc
    rcases bitsAt_cases x.1.gl c with h0 | ⟨e, he, rfl, _⟩
    · exact h0
    · exfalso
      cases ha : anc e.1
      · obtain ⟨l, hl, hle⟩ := gl15 hx he ha
        have := (lin15 hx hl).2
        rw [hle] at this
        exact hc (vetoAt_none_of_mask this)
      · exact hc (anc_noveto' ha)
  · intro c hc
    rcases bitsAt_cases x.1.ul c with h0 | ⟨e, he, rfl, _⟩
    · exact h0
    · exfalso
      cases ha : anc e.1
      · have hm : e ∈ nonAnc x.1.ul := by
          unfold nonAnc; rw [List.mem_filter]; exact ⟨he, by simp [ha]⟩
        rw [hne] at hm; exact absurd hm List.not_mem_nil
      · exact hc (anc_noveto' ha)

/-- the codes after layer 14 on the columns layer 15 reads: at most 196 in size -/
theorem z2_small {pl : Option (Line Nm)} {lk : Fin 14 → Option ℕ} {r : Fin dq → B16} (hr : LookRow pl lk r)
    (hpl : LineOK pl) {c : ℕ} (hc : c ∈ ifaceCols ∨ c ∈ A1cols ∨ c ∈ A2cols) : |z2 (zRow r) c| ≤ 196 := by
  unfold z2 z1
  rcases hc with hc | hc | hc
  · have h1 : LinZ.coef (a1list (zRow r)) c = 0 := by
      apply coef_off; rw [a1list_cols]; intro h'; exact not_arith_of_iface hc (arith_of_A1 h')
    have h2 : LinZ.coef (a2list (z1 (zRow r))) c = 0 := by
      apply coef_off; rw [a2list_cols]; intro h'; exact not_arith_of_iface hc (arith_of_A2 h')
    unfold z1 at h2
    rw [h1, h2]
    rcases zRow_bin hr hc with h | h <;> rw [h] <;> norm_num
  · have h2 : LinZ.coef (a2list (z1 (zRow r))) c = 0 := by
      apply coef_off; rw [a2list_cols]; intro h'; exact not_A1_of_A2 h' hc
    unfold z1 at h2
    rw [h2, zRow_arith hr (arith_of_A1 hc), zero_add, add_zero]
    exact (write13 hr hpl c).2
  · have h1 : LinZ.coef (a1list (zRow r)) c = 0 := by
      apply coef_off; rw [a1list_cols]; exact not_A1_of_A2 hc
    have h2 := (write14 hr hpl c).2
    unfold z1 at h2
    rw [h1, zRow_arith hr (arith_of_A2 hc), zero_add, zero_add]
    exact h2.trans (by norm_num)

/-- the gate of an AND unit at the codes after layer 14 is at most 1 -/
theorem a3gate_le {pl : Option (Line Nm)} {lk : Fin 14 → Option ℕ} {r : Fin dq → B16} (hr : LookRow pl lk r)
    (hpl : LineOK pl) {u : A3U} (hu : u ∈ a3units) : a3gate (z2 (zRow r)) u ≤ 1 := by
  have har : ∀ c ∈ Q4.colArith, zRow r c = 0 := fun c hc => zRow_arith hr hc
  cases pl with
  | some L =>
    have h := Sem.gates_held (Sem.ifaceZ_of_iface hr.codes (fun c hc => zRow_code hr c (List.mem_append_left _ hc)))
      (hpl L rfl) hr.small har u hu
    have h2 : max (a3gate (z2 (zRow r)) u) 0 ≤ 1 := by rw [h]; split_ifs <;> norm_num
    exact (le_max_left _ _).trans h2
  | none =>
    have h := Sem.gates_mal (Sem.malZ_of_malformed hr.codes (fun c hc => zRow_code hr c (List.mem_append_left _ hc)))
      har u hu
    have : a3gate (z2 (zRow r)) u ≤ max (a3gate (z2 (zRow r)) u) 0 := le_max_left _ _
    linarith

/-- the gate of every unit of layer 15 at the codes after layer 14 is at most 1 -/
theorem gN15_le {pl : Option (Line Nm)} {lk : Fin 14 → Option ℕ} {r : Fin dq → B16} (hr : LookRow pl lk r)
    (hpl : LineOK pl) {x : UnitP × (LinZ × ℤ) × LinZ} (hx : x ∈ List.zip units15 a3plan) :
    gN x.1 (z2 (zRow r)) ≤ 1 := by
  rw [a3_gN (a3_ok x hx)]
  have hx2 : x.2 ∈ a3plan := (List.of_mem_zip hx).2
  unfold a3plan at hx2
  rcases List.mem_cons.mp hx2 with h2 | h2
  · rw [h2]; simp [eval_nil]
  · obtain ⟨u', hu', hxu⟩ := List.mem_map.mp h2
    rw [← hxu]
    simp only
    rw [← a3gate_lin]
    exact a3gate_le hr hpl hu'

theorem dn15_abs {x : UnitP × (LinZ × ℤ) × LinZ} (hx : x ∈ List.zip units15 a3plan) (c : Fin dq) :
    |coefAt x.1.dl (fun _ => 49 - 7) c.val| ≤ 126 := by
  have hnd := a3plan_snd_nodup x.2 (List.of_mem_zip hx).2
  rw [a3_dn (a3_ok x hx) hnd]
  have hx2 : x.2 ∈ a3plan := (List.of_mem_zip hx).2
  have hcl : c.val < 2560 := c.isLt
  unfold a3plan at hx2
  rcases List.mem_cons.mp hx2 with h2 | h2
  · rw [h2]; unfold dNO; rw [coef_range_map _ 2560 c.val hcl]
    exact (uVecB_abs _ _).trans (by norm_num)
  · obtain ⟨u', _, hxu⟩ := List.mem_map.mp h2
    rw [← hxu]; unfold dOf; rw [coef_range_map _ 2560 c.val hcl]
    have h1 := uVecB_abs u'.verdict c.val
    have h2 := uVecB_abs .no c.val
    rw [abs_le] at h1 h2 ⊢; constructor <;> linarith

/-- **the units of layer 15 at the row after layer 14** -/
theorem units15_ok {pl : Option (Line Nm)} {lk : Fin 14 → Option ℕ} {r : Fin dq → B16} (hr : LookRow pl lk r)
    (hpl : LineOK pl) : UnitsOK units15 (z2 (zRow r)) 49 := by
  have hz15 : units15 = (List.zip units15 a3plan).map (·.1) := (List.map_fst_zip (le_of_eq a3_len)).symm
  refine ⟨units15_len, qchk15, unitStatic15, ?_, ?_, ?_, ?_, by norm_num, by norm_num⟩
  · intro u hu
    obtain ⟨x, hx, rfl⟩ := zip15 hu
    obtain ⟨hcg, hcu, _, _, _, _, _, hne, _⟩ := a3chk_parts (a3_ok x hx)
    have hz1 : ∀ c, anc c = true → |zz (z2 (zRow r)) c| ≤ max 196 1 := fun c hc => by
      simp only [zz, hc, if_true, abs_one]; norm_num
    refine unitAt_of2 (List.all_eq_true.mp units15_size x.1 (List.of_mem_zip hx).1) hcg hcu ?_ ?_
      ((gN15_le hr hpl hx).trans (by norm_num)) (a3_uN (a3_ok x hx) _) (by norm_num) (fun _ => by norm_num)
    · intro e he
      cases ha : anc e.1
      · obtain ⟨l, hl, hle⟩ := gl15 hx he ha
        simp only [zz, ha, Bool.false_eq_true, if_false]
        rw [← hle]
        exact (z2_small hr hpl (lin15 hx hl).1).trans (by norm_num)
      · exact hz1 _ ha
    · intro e he
      cases ha : anc e.1
      · have hm : e ∈ nonAnc x.1.ul := by
          unfold nonAnc; rw [List.mem_filter]; exact ⟨he, by simp [ha]⟩
        rw [hne] at hm; exact absurd hm List.not_mem_nil
      · exact hz1 _ ha
  · intro u hu
    obtain ⟨x, hx, rfl⟩ := zip15 hu
    obtain ⟨_, _, _, _, _, _, _, _, _, hwd, _⟩ := a3chk_parts (a3_ok x hx)
    have hnd := a3plan_snd_nodup x.2 (List.of_mem_zip hx).2
    unfold rowDec
    rw [List.all_eq_true]
    exact (walkE_spec 42 x.2.2 x.1.dl hnd hwd).2
  · intro c
    rw [hz15, List.map_map]
    have hb : ∀ x ∈ List.zip units15 a3plan,
        ((fun u => |coefAt u.dl (fun _ => 49 - 7) c.val * (max (gN u (z2 (zRow r))) 0 * uN u (z2 (zRow r)))|) ∘
          (·.1)) x ≤ 126 := by
      intro x hx
      simp only [Function.comp]
      rw [a3_uN (a3_ok x hx), mul_one, abs_mul, abs_of_nonneg (le_max_right (gN x.1 (z2 (zRow r))) 0)]
      have h1 : max (gN x.1 (z2 (zRow r))) 0 ≤ 1 := max_le (gN15_le hr hpl hx) (by norm_num)
      have h2 := dn15_abs hx c
      nlinarith [abs_nonneg (coefAt x.1.dl (fun _ => 49 - 7) c.val), le_max_right (gN x.1 (z2 (zRow r))) 0]
    refine (sum_le_of _ (fun _ => (126:ℤ)) _ hb).trans ?_
    simp only [List.map_const', List.sum_replicate, smul_eq_mul]
    have : (List.zip units15 a3plan).length = 10 := by decide +kernel
    rw [this]; norm_num
  · intro c
    rw [outN_a3, Sem.a3vec_chain hr hpl (zRow_code hr) c]
    exact (uVecB_eq _ c ▸ uVecB_abs _ _).trans (by norm_num)

end TM.Arith
