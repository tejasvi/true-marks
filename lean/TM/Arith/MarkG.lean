/-
TM.Arith.MarkG: the codes of a MARK row after the look-up as whole numbers, and one arithmetic layer at a MARK row.
* `iface_read`: every interface code of a MARK row (`LookRow`) is 0 or 2^-14; `zRow r` reads the row as whole numbers and
  `zRow_code` gives at' r c = zRow r c 2^-14 on the interface and the arithmetic's columns;
* `MarkIn`, `UnitsOK`: what a MARK row and the units of a layer need;
* `mark_mlp`: the MLP part of the layer at the MARK row is exactly outN 2^eo;
* `mark_exact`, `mark_absorb`: the layer's output at the MARK row when the residual sum is a bf16 number, and when the
  MLP part is so large that the entry is absorbed.
-/
import TM.Arith.FactsG

set_option maxRecDepth 100000

open scoped BigOperators
open B16 NetSem NetSem2

namespace TM.Arith

open TM TM.System1 TM.Arith.Data

/-! ### The codes of a MARK row -/

/-- every code column of the interface, clause by clause of `IfaceCodes` -/
def codeCols : List ℕ :=
  [cWF] ++ [Form.given, .product, .exact, .quot, .rem, .sum, .lt, .gt, .eq].map cForm ++
  (List.finRange 14).map cName ++ (List.finRange 14).map cNumber ++ (List.finRange 14).map cFound ++
  ((List.finRange 14).filter (fun s => 2 ≤ s.val)).map cMinus ++
  (List.finRange 14).flatMap (fun s => (List.finRange 9).flatMap fun j => (List.finRange 4).map (cBit s j)) ++
  (List.finRange 9).flatMap (fun j => (List.finRange 4).map (cV1 j)) ++
  (List.finRange 9).flatMap (fun j => (List.finRange 4).map (cV2 j))

theorem iface_sub : ifaceCols.all (codeCols.contains ·) = true := by decide +kernel

theorem cv_cases (b : Bool) : cv b = 0 ∨ cv b = cv true := by cases b <;> simp [cv]

theorem cv_of {x : ℝ} {b : Bool} (h : x = cv b) : x = 0 ∨ x = cv true := by rw [h]; exact cv_cases b

/-- the interface codes of a line the interface holds are 0 or 2^-14 -/
theorem iface_held {L : Line Nm} {lk : Fin 14 → Option ℕ} {r : Fin dq → B16} (hc : IfaceCodes L lk r) :
    ∀ c ∈ ifaceCols, at' r c = 0 ∨ at' r c = cv true := by
  intro c hcol
  have hm : c ∈ codeCols := List.elem_iff.mp (List.all_eq_true.mp iface_sub c hcol)
  unfold codeCols at hm
  rcases List.mem_append.mp hm with h8 | h9
  · rcases List.mem_append.mp h8 with h7 | h8
    · rcases List.mem_append.mp h7 with h6 | h7
      · rcases List.mem_append.mp h6 with h5 | h6
        · rcases List.mem_append.mp h5 with h4 | h5
          · rcases List.mem_append.mp h4 with h3 | h4
            · rcases List.mem_append.mp h3 with h2 | h3
              · rcases List.mem_append.mp h2 with h1 | h2
                · rw [List.mem_singleton.mp h1]; exact cv_of hc.wf
                · obtain ⟨f, _, rfl⟩ := List.mem_map.mp h2; exact cv_of (hc.form f)
              · obtain ⟨s, _, rfl⟩ := List.mem_map.mp h3; exact cv_of (hc.name s)
            · obtain ⟨s, _, rfl⟩ := List.mem_map.mp h4; exact cv_of (hc.number s)
          · obtain ⟨s, _, rfl⟩ := List.mem_map.mp h5; exact cv_of (hc.found s)
        · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h6
          have h2 : 2 ≤ s.val := by simpa using (List.mem_filter.mp hs).2
          exact cv_of (hc.minus s h2)
      · obtain ⟨s, _, h⟩ := List.mem_flatMap.mp h7
        obtain ⟨j, _, h'⟩ := List.mem_flatMap.mp h
        obtain ⟨k, _, rfl⟩ := List.mem_map.mp h'
        exact cv_of (hc.bit s j k)
    · obtain ⟨j, _, h'⟩ := List.mem_flatMap.mp h8
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp h'
      exact cv_of (hc.v1 j k)
  · obtain ⟨j, _, h'⟩ := List.mem_flatMap.mp h9
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp h'
    exact cv_of (hc.v2 j k)

/-- **every interface code of a MARK row after the look-up is 0 or 2^-14** -/
theorem iface_read {pl : Option (Line Nm)} {lk : Fin 14 → Option ℕ} {r : Fin dq → B16} (hr : LookRow pl lk r) :
    ∀ c ∈ ifaceCols, at' r c = 0 ∨ at' r c = cv true := by
  have hc := hr.codes
  cases pl with
  | some L => exact iface_held hc
  | none => exact hc.bits

/-- the whole number a MARK row holds at column c, in units of 2^-14 -/
noncomputable def zRow (r : Fin dq → B16) (c : ℕ) : ℤ := ⌊at' r c * (2:ℝ) ^ (14:ℤ)⌋

theorem zRow_of {r : Fin dq → B16} {c : ℕ} (h : at' r c = 0 ∨ at' r c = cv true) :
    at' r c = (zRow r c : ℝ) * (2:ℝ) ^ (-14:ℤ) := by
  unfold zRow
  rcases h with h | h
  · rw [h]; simp
  · rw [h]; unfold cv; simp only [if_true]
    rw [show (2:ℝ) ^ (-14:ℤ) * (2:ℝ) ^ (14:ℤ) = 1 by
      rw [← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]; norm_num]
    simp

/-- **the codes of a MARK row as whole numbers**, on the interface and the arithmetic's columns -/
theorem zRow_code {pl : Option (Line Nm)} {lk : Fin 14 → Option ℕ} {r : Fin dq → B16} (hr : LookRow pl lk r) :
    ∀ c ∈ ifaceCols ++ Q4.colArith, at' r c = (zRow r c : ℝ) * (2:ℝ) ^ (-14:ℤ) := by
  intro c hc
  rcases List.mem_append.mp hc with h | h
  · exact zRow_of (iface_read hr c h)
  · exact zRow_of (Or.inl (hr.arith c h))

/-! ### One arithmetic layer at a MARK row -/

variable {host : Net Vq dq Hq Gq mq Fq} {K : Kernel} {base : ℝ}

/-- what the units of a layer see at a MARK row -/
structure MarkIn (us : List UnitP) (z : ℕ → ℤ) (r : Fin dq → B16) : Prop where
  fin : ∀ c, (r c).fin ∧ |(r c).val| ≤ 2 ^ 20
  ancOne : ∀ c : Fin dq, anc c.val = true → (r c).val = 1
  vetoZero : ∀ c : Fin dq, vetoAt vetoT c.val ≠ none → (r c).val = 0
  read : ∀ c : Fin dq, anc c.val = false → vetoAt vetoT c.val = none →
    (∃ u ∈ us, bitsAt u.gl c.val ≠ 0 ∨ bitsAt u.ul c.val ≠ 0) → (r c).val = (z c.val : ℝ) * (2:ℝ) ^ (-14:ℤ)
  sq : ∑ c, (r c).val ^ 2 ≤ 10 + 363 / 10000

/-- what the units of a layer need at the codes z -/
structure UnitsOK (us : List UnitP) (z : ℕ → ℤ) (eo : ℤ) : Prop where
  len : us.length ≤ Fq
  quiet : QOK us
  stat : ∀ u ∈ us, UnitStatic vetoT u
  uat : ∀ u ∈ us, UnitAt u z
  dec : ∀ u ∈ us, rowDec u.dl (fun _ => eo - 7) = true
  sz : ∀ c : Fin dq, (us.map fun u => |coefAt u.dl (fun _ => eo - 7) c.val * (max (gN u z) 0 * uN u z)|).sum ≤ 2 ^ 24
  rep : ∀ c : Fin dq, |outN eo us z c.val| ≤ 256
  eo1 : -126 ≤ eo
  eo2 : eo ≤ 90

theorem shapes_sg : Sh2 (shapes Vq dq Hq Gq mq Fq) (Fin Fq) (Fin dq) :=
  sh2_host (a := 9728) (b := 2560) (by simp) (by simp) (by norm_num) (by decide)

theorem shapes_sd : Sh2 (shapes Vq dq Hq Gq mq Fq) (Fin dq) (Fin Fq) :=
  sh2_host (a := 2560) (b := 9728) (by simp) (by simp) (by norm_num) (by decide)

/-- **the MLP part of an arithmetic layer at a MARK row** is exactly outN 2^eo, after the attention residual -/
theorem mark_mlp (hK : KernelRules K base host) {us : List UnitP} {z : ℕ → ℤ} {eo : ℤ} (hu : UnitsOK us z eo) {T : ℕ}
    (hT : T ≤ 4096) (y : Fin T → Fin dq → B16) (hall : ∀ i c, (y i c).fin ∧ |(y i c).val| ≤ 2 ^ 20) (j : Fin T)
    (hin : MarkIn us z (y j)) (c : Fin dq) :
    (K.mlpPart (layerOf vetoT us) (K.res y (K.attnPart host.grp (layerOf vetoT us) y)) j c).fin ∧
      (K.mlpPart (layerOf vetoT us) (K.res y (K.attnPart host.grp (layerOf vetoT us) y)) j c).val =
        (outN eo us z c.val : ℝ) * (2:ℝ) ^ eo := by
  set y' := K.res y (K.attnPart host.grp (layerOf vetoT us) y) with hy'
  have hv : ∀ c, (y' j c).fin ∧ (y' j c).val = (y j c).val := fun c => res_attn hK hu.quiet hT y hall j c
  have hb : NormRow vetoT us z (K.norm (layerOf vetoT us).n2 y' j) := by
    refine normRow_mark hK y' j (fun c => ⟨(hv c).1, by rw [(hv c).2]; exact (hin.fin c).2⟩)
      (fun c hc => by rw [(hv c).2]; exact hin.ancOne c hc) (fun c hc => by rw [(hv c).2]; exact hin.vetoZero c hc)
      (fun c ha hve hr => by rw [(hv c).2]; exact hin.read c ha hve hr) ?_
    have : ∑ c, (y' j c).val ^ 2 = ∑ c, (y j c).val ^ 2 := Finset.sum_congr rfl fun c _ => by rw [(hv c).2]
    rw [this]; exact hin.sq
  exact mlp_mark hK.1 shapes_sg shapes_sd hu.len y' j hb hu.stat hu.uat eo hu.eo1 hu.eo2 hu.dec c (hu.sz c) (hu.rep c)

theorem layer_eq (grp : Fin Hq → Fin Gq) (L : Layer dq Hq Gq mq Fq) {T : ℕ} (y : Fin T → Fin dq → B16) :
    K.layer grp L y = K.res (K.res y (K.attnPart grp L y)) (K.mlpPart L (K.res y (K.attnPart grp L y))) := rfl

/-- **the output of an arithmetic layer at a MARK row** when entry plus write is a bf16 number b -/
theorem mark_exact (hK : KernelRules K base host) {us : List UnitP} {z : ℕ → ℤ} {eo : ℤ} (hu : UnitsOK us z eo) {T : ℕ}
    (hT : T ≤ 4096) (y : Fin T → Fin dq → B16) (hall : ∀ i c, (y i c).fin ∧ |(y i c).val| ≤ 2 ^ 20) (j : Fin T)
    (hin : MarkIn us z (y j)) (c : Fin dq) {b : B16} (hb : b.fin)
    (hsum : (y j c).val + (outN eo us z c.val : ℝ) * (2:ℝ) ^ eo = b.val) (h120 : |b.val| ≤ (2:ℝ) ^ (120:ℤ)) :
    (K.layer host.grp (layerOf vetoT us) y j c).fin ∧ (K.layer host.grp (layerOf vetoT us) y j c).val = b.val := by
  have hOk2 : K.Ok2 (1 / 1000000) mq 4096 (shapes Vq dq Hq Gq mq Fq) (normLens dq mq) := hK.1.toOk2
  have hv := res_attn hK hu.quiet hT y hall j c
  have hm := mark_mlp hK hu hT y hall j hin c
  rw [layer_eq]
  exact res_exact hOk2 _ _ j c hv.1 hm.1 hb (by rw [hv.2, hm.2]; exact hsum) h120

/-- **the output of an arithmetic layer at a MARK row** when the write b absorbs the entry -/
theorem mark_absorb (hK : KernelRules K base host) {us : List UnitP} {z : ℕ → ℤ} {eo : ℤ} (hu : UnitsOK us z eo) {T : ℕ}
    (hT : T ≤ 4096) (y : Fin T → Fin dq → B16) (hall : ∀ i c, (y i c).fin ∧ |(y i c).val| ≤ 2 ^ 20) (j : Fin T)
    (hin : MarkIn us z (y j)) (c : Fin dq) {b : B16} (hb : b.fin) (hex : 2 ≤ b.ex)
    (hw : (outN eo us z c.val : ℝ) * (2:ℝ) ^ eo = b.val) (hsmall : |(y j c).val| < |b.val| / 512)
    (h120 : |b.val| ≤ (2:ℝ) ^ (119:ℤ)) :
    (K.layer host.grp (layerOf vetoT us) y j c).fin ∧ (K.layer host.grp (layerOf vetoT us) y j c).val = b.val := by
  have hOk2 : K.Ok2 (1 / 1000000) mq 4096 (shapes Vq dq Hq Gq mq Fq) (normLens dq mq) := hK.1.toOk2
  have hv := res_attn hK hu.quiet hT y hall j c
  have hm := mark_mlp hK hu hT y hall j hin c
  rw [layer_eq]
  set y' := K.res y (K.attnPart host.grp (layerOf vetoT us) y)
  set m := K.mlpPart (layerOf vetoT us) y'
  have hr := hOk2.add_ok (fun i : Fin T × Fin dq => y' i.1 i.2) (fun i => m i.1 i.2) (j, c) hv.1 hm.1 (by
    show |(y' j c).val + (m j c).val| ≤ _
    rw [hv.2, hm.2, hw]
    have h1 := abs_add_le (y j c).val b.val
    have h2 : (2:ℝ) ^ (119:ℤ) + (2:ℝ) ^ (119:ℤ) = (2:ℝ) ^ (120:ℤ) := by norm_num
    have h3 : |b.val| / 512 ≤ |b.val| := by have := abs_nonneg b.val; linarith
    linarith)
  have hr' : IsRound ((y' j c).val + (m j c).val) (K.res y' m j c) := hr
  refine ⟨hr'.fin, round_rel hb hex hr' ?_⟩
  rw [hv.2, hm.2, hw, add_sub_cancel_right]
  exact hsmall

end TM.Arith
