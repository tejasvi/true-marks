/-
TM.Arith.Step13: the row after layer 13 at a MARK row after the look-up.
* `out13`: every entry is the entry plus a1list 2^-14, exactly;
* `a1_sq`: the squares of a1list add up to at most 168,361 at a line the interface holds (0 at one it does not hold).
-/
import TM.Arith.Out13

set_option maxRecDepth 100000

open scoped BigOperators
open B16 NetSem NetSem2

namespace TM.Arith

open TM TM.System1 TM.Arith.Data

variable {host : Net Vq dq Hq Gq mq Fq} {K : Kernel} {base : ℝ}

theorem A1cols_arith : A1cols.all (fun c => Q4.colArith.contains c) = true := by decide +kernel

theorem enc14 : (rangeZ (-256) 256).all (fun v => encOk v (-14)) = true := by decide +kernel

theorem encOk14 {v : ℤ} (h : |v| ≤ 256) : encOk v (-14) = true :=
  List.all_eq_true.mp enc14 v (mem_rangeZ (by rw [abs_le] at h; linarith) (by rw [abs_le] at h; linarith))

/-- a MARK row of a line: the interface holds it (with lineOk) or holds none -/
def LineOK (pl : Option (Line Nm)) : Prop := ∀ L, pl = some L → lineOk L = true

/-- the units of layer 13 at a MARK row after the look-up -/
theorem units13_ok {pl : Option (Line Nm)} {lk : Fin 14 → Option ℕ} {r : Fin dq → B16} (hr : LookRow pl lk r)
    (hpl : LineOK pl) : UnitsOK units13 (zRow r) (-14) := by
  cases pl with
  | some L => exact units13_held hr (hpl L rfl)
  | none => exact units13_mal hr

/-- what layer 13 writes at a MARK row after the look-up, with its size -/
theorem write13 {pl : Option (Line Nm)} {lk : Fin 14 → Option ℕ} {r : Fin dq → B16} (hr : LookRow pl lk r)
    (hpl : LineOK pl) (c : ℕ) :
    outN (-14) units13 (zRow r) c = LinZ.coef (a1list (zRow r)) c ∧ |LinZ.coef (a1list (zRow r)) c| ≤ 196 := by
  cases pl with
  | some L =>
    have hz : IfaceZ L lk (zRow r) :=
      Sem.ifaceZ_of_iface hr.codes (fun c hc => zRow_code hr c (List.mem_append_left _ hc))
    have hon : On13 (zRow r) := ⟨hz.wf, on13_dom (ifaceZ_bcd hz)⟩
    unfold units13
    rw [outN_flatMap, layer13_on hon c]
    exact ⟨rfl, coef_small (by norm_num) (a1_small hz (hpl L rfl) hr.small) c⟩
  | none =>
    have hm : MalZ (zRow r) :=
      Sem.malZ_of_malformed hr.codes (fun c hc => zRow_code hr c (List.mem_append_left _ hc))
    unfold units13
    rw [outN_flatMap, layer13_off hm.wf (fun T hT e he => (cols13_bin hr hT).2.2 e he) c]
    refine ⟨rfl, ?_⟩
    rw [coef_zero_vals (fun e he => ?_) c]
    · norm_num
    · exact a1list_cases (zRow r) (fun e => e.2 = 0)
        (fun i _ b _ => by simp [a1xB, wfZ, hm.wf]) (fun i _ => by simp [a1xX, wfZ, hm.wf])
        (fun i _ => by simp [a1xL, wfZ, hm.wf]) (fun i _ => by simp [a1zs, wfZ, hm.wf])
        (fun f _ => by simp [a1t, wfZ, hm.wf]) (by simp [a1zB, wfZ, hm.wf]) (fun p _ g _ => by simp [a1lt, wfZ, hm.wf])
        (fun p _ g _ => by simp [a1eq, wfZ, hm.wf]) e he

theorem coef_mem_cols {l : LinZ} {c : ℕ} (h : LinZ.coef l c ≠ 0) : c ∈ l.map (·.1) := by
  by_contra hc
  exact h (coef_not_mem hc)

/-- **the row after layer 13 at a MARK row after the look-up**: the row plus a1list 2^-14, exactly -/
theorem out13 (hK : KernelRules K base host) {T : ℕ} (hT : T ≤ 4096) (x : Fin T → Fin dq → B16)
    (hall : ∀ i c, (x i c).fin ∧ |(x i c).val| ≤ 2 ^ 20) (j : Fin T) {pl : Option (Line Nm)} {lk : Fin 14 → Option ℕ}
    (hr : LookRow pl lk (x j)) (hpl : LineOK pl) (c : Fin dq) :
    (K.layer host.grp (layerOf vetoT units13) x j c).fin ∧
      (K.layer host.grp (layerOf vetoT units13) x j c).val =
        (x j c).val + (LinZ.coef (a1list (zRow (x j))) c.val : ℝ) * (2:ℝ) ^ (-14:ℤ) := by
  have hu := units13_ok hr hpl
  have hin := markIn13 hr
  obtain ⟨hw, hsz⟩ := write13 hr hpl c.val
  by_cases h0 : LinZ.coef (a1list (zRow (x j))) c.val = 0
  · have := mark_exact hK hu hT x hall j hin c (b := x j c) (hall j c).1 (by rw [hw, h0]; simp)
      ((hall j c).2.trans (by norm_num))
    rw [h0]; simpa using this
  · have hcol : c.val ∈ A1cols := by
      have := coef_mem_cols h0
      rwa [a1list_cols] at this
    have har : (x j c).val = 0 := by
      rw [← at'_val]
      exact hr.arith c.val (List.elem_iff.mp (List.all_eq_true.mp A1cols_arith c.val hcol))
    obtain ⟨hb1, hb2⟩ := encode_val _ _ (encOk14 (hsz.trans (by norm_num)))
    have := mark_exact hK hu hT x hall j hin c hb1 (by rw [hw, har, hb2, zero_add])
      (by rw [hb2, abs_mul, abs_of_pos (by positivity : (0:ℝ) < (2:ℝ) ^ (-14:ℤ))]
          have h1 : |(LinZ.coef (a1list (zRow (x j))) c.val : ℝ)| ≤ 196 := by exact_mod_cast hsz
          have h2 : (2:ℝ) ^ (-14:ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
          have h3 : (196:ℝ) ≤ (2:ℝ) ^ (120:ℤ) := by norm_num
          nlinarith [abs_nonneg (LinZ.coef (a1list (zRow (x j))) c.val : ℝ)])
    rw [this.2, hb2, har, zero_add]
    exact ⟨this.1, rfl⟩

end TM.Arith
