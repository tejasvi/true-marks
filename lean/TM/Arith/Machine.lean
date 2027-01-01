/-
TM.Arith.Machine: a layer `layerOf vt us` at a MARK row, from the machine contract, in whole numbers.
* `coefAt_spec`: when every entry of a row decodes at its scale, column c of the row is worth (its coefficient) 2^scale.
* `gate_prod`, `up_prod`: at a normalised MARK row (anchors 16, veto columns 0, every column a unit reads z 2^-10), the gate
  products of a unit are 128 times whole numbers adding up to its gate form, its up products whole numbers adding up to its up
  form.
* `hidden_unit`: under the per-unit facts of the certificate at the codes z (sizes, gate at most 256, up value and products
  of 8 significant bits), the hidden value of the unit is exactly 128 max(n, 0) b (Exact.unit_exact); slots without a unit
  give 0.
* `mlp_mark`: under the per-column facts of the down rows, the MLP part at the MARK is exactly (sum over the units of
  d max(n, 0) b) 2^eo in every column.
-/
import TM.Arith.Model

open scoped BigOperators
open NetSem NetSem2 B16

namespace TM.Arith

variable {K : Kernel} {eps base : ℝ} {m0 Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}

/-! ### Rows of a unit -/

/-- every entry of a row decodes at the scale of its column -/
def rowDec (l : List (ℕ × ℕ)) (sc : ℕ → ℤ) : Bool := l.all fun e => (decodeInt e.2 (sc e.1)).isSome

theorem bitsAt_cases (l : List (ℕ × ℕ)) (c : ℕ) : bitsAt l c = 0 ∨ ∃ e ∈ l, e.1 = c ∧ bitsAt l c = e.2 := by
  induction l with
  | nil => left; rfl
  | cons e es ih =>
    simp only [bitsAt]
    split_ifs with h
    · right; exact ⟨e, List.mem_cons_self, h, rfl⟩
    · rcases ih with h0 | ⟨e', he', h1, h2⟩
      · left; exact h0
      · right; exact ⟨e', List.mem_cons_of_mem _ he', h1, h2⟩

/-- the coefficient of column c of a row: its decoded entry (0 if none) -/
def coefAt (l : List (ℕ × ℕ)) (sc : ℕ → ℤ) (c : ℕ) : ℤ := (decodeInt (bitsAt l c) (sc c)).getD 0

theorem decodeInt_zero (s : ℤ) : decodeInt 0 s = some 0 := by
  unfold decodeInt; simp

theorem coefAt_spec {l : List (ℕ × ℕ)} {sc : ℕ → ℤ} (hl : rowDec l sc = true) (c : ℕ) :
    (bv (bitsAt l c)).fin ∧ (bv (bitsAt l c)).val = (coefAt l sc c : ℝ) * (2:ℝ) ^ (sc c) ∧
      (coefAt l sc c ≠ 0 → Nrm (bv (bitsAt l c))) := by
  have hdec : ∃ a, decodeInt (bitsAt l c) (sc c) = some a := by
    rcases bitsAt_cases l c with h0 | ⟨e, he, h1, h2⟩
    · rw [h0]; exact ⟨0, decodeInt_zero _⟩
    · have := List.all_eq_true.mp hl e he
      rw [h2, ← h1]
      exact Option.isSome_iff_exists.mp this
  obtain ⟨a, ha⟩ := hdec
  have hc : coefAt l sc c = a := by unfold coefAt; rw [ha]; rfl
  rw [hc]
  exact decodeInt_spec ha

theorem coefAt_zero {l : List (ℕ × ℕ)} {sc : ℕ → ℤ} {c : ℕ} (h : bitsAt l c = 0) : coefAt l sc c = 0 := by
  unfold coefAt; rw [h, decodeInt_zero]; rfl

/-! ### Scales and the codes as the units see them -/

/-- the scale of a gate entry: 2^3 on an anchor (normalised 16, gate 128 a), 2^17 on a code column (normalised z 2^-10) -/
def scG (c : ℕ) : ℤ := if anc c then 3 else 17

/-- the scale of an up entry: 2^-4 on an anchor, 2^10 on a code column -/
def scU (c : ℕ) : ℤ := if anc c then -4 else 10

/-- the codes with the anchors: 1 on an anchor, z elsewhere -/
def zz (z : ℕ → ℤ) (c : ℕ) : ℤ := if anc c then 1 else z c

/-- the gate form of unit u at the codes z -/
noncomputable def gN (u : UnitP) (z : ℕ → ℤ) : ℤ := ∑ c : Fin dq, coefAt u.gl scG c.val * zz z c.val

/-- the up form of unit u at the codes z -/
noncomputable def uN (u : UnitP) (z : ℕ → ℤ) : ℤ := ∑ c : Fin dq, coefAt u.ul scU c.val * zz z c.val

/-- what a normalised MARK row holds for the units: 16 at the anchors, 0 on the veto's support, z 2^-10 at every other column
that some unit reads -/
structure NormRow (vt : List (ℕ × ℤ)) (us : List UnitP) (z : ℕ → ℤ) (b : Fin dq → B16) : Prop where
  fin : ∀ c, (b c).fin
  anchor : ∀ c : Fin dq, anc c.val → (b c).val = 16
  veto : ∀ c : Fin dq, vetoAt vt c.val ≠ none → (b c).val = 0
  read : ∀ c : Fin dq, anc c.val = false → vetoAt vt c.val = none → (∃ u ∈ us, bitsAt u.gl c.val ≠ 0 ∨ bitsAt u.ul c.val ≠ 0) →
    (b c).val = (z c.val : ℝ) * (2:ℝ) ^ (-10:ℤ)

/-- the static facts of one unit: its rows decode, it has no gate entry on the veto's support, 2^kv v is a bf16 number -/
structure UnitStatic (vt : List (ℕ × ℤ)) (u : UnitP) : Prop where
  decG : rowDec u.gl scG = true
  decU : rowDec u.ul scU = true
  noVeto : ∀ c, vetoAt vt c ≠ none → bitsAt u.gl c = 0
  noVetoU : ∀ c, vetoAt vt c ≠ none → bitsAt u.ul c = 0
  enc : ∀ c v, vetoAt vt c = some v → encOk v u.kv = true
  ancVeto : ∀ c, anc c = true → vetoAt vt c = none

theorem nrm_of_int {b : B16} {z : ℤ} {e : ℤ} (hz : z ≠ 0) (he : -126 ≤ e) (hb : b.val = (z : ℝ) * (2:ℝ) ^ e) : Nrm b := by
  right
  rw [hb, abs_mul, abs_of_pos (by positivity : (0:ℝ) < (2:ℝ) ^ e)]
  have h1 : (1:ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz
  have h2 : (2:ℝ) ^ (-126:ℤ) ≤ (2:ℝ) ^ e := zpow_le_zpow_right₀ (by norm_num) he
  nlinarith [show (0:ℝ) ≤ (2:ℝ) ^ (-126:ℤ) by positivity]

/-- **the gate products of a unit at a MARK**: 128 times (coefficient times code) -/
theorem gate_prod {vt : List (ℕ × ℤ)} {us : List UnitP} {z : ℕ → ℤ} {b : Fin dq → B16} (hb : NormRow vt us z b)
    {u : UnitP} (hu : u ∈ us) (hs : UnitStatic vt u) (c : Fin dq) :
    (bv (gateBits vt u c.val)).val * (b c).val = ((coefAt u.gl scG c.val * zz z c.val : ℤ) : ℝ) * (2:ℝ) ^ (7:ℤ) ∧
      (coefAt u.gl scG c.val * zz z c.val = 0 ∨ (Nrm (bv (gateBits vt u c.val)) ∧ Nrm (b c))) ∧
      (bv (gateBits vt u c.val)).fin := by
  unfold gateBits
  cases hv : vetoAt vt c.val with
  | some v =>
    simp only
    have hz : coefAt u.gl scG c.val = 0 := coefAt_zero (hs.noVeto c.val (by rw [hv]; simp))
    have hb0 := hb.veto c (by rw [hv]; simp)
    obtain ⟨hf, _⟩ := encode_val v u.kv (hs.enc c.val v hv)
    refine ⟨?_, Or.inl (by rw [hz, zero_mul]), hf⟩
    rw [hb0, hz]; simp
  | none =>
    simp only
    obtain ⟨hf, hval, hnrm⟩ := coefAt_spec hs.decG c.val
    refine ⟨?_, ?_, hf⟩
    · rw [hval]
      by_cases ha : anc c.val = true
      · have e1 : scG c.val = 3 := by simp [scG, ha]
        have e2 : zz z c.val = 1 := by simp [zz, ha]
        rw [e1, e2, hb.anchor c ha]
        push_cast
        rw [show (2:ℝ) ^ (7:ℤ) = 2 ^ (3:ℤ) * 16 by norm_num]
        ring
      · have ha' : anc c.val = false := by simpa using ha
        have e1 : scG c.val = 17 := by simp [scG, ha']
        have e2 : zz z c.val = z c.val := by simp [zz, ha']
        rw [e1, e2]
        by_cases h0 : coefAt u.gl scG c.val = 0
        · rw [h0]; simp
        · have hr := hb.read c ha' hv ⟨u, hu, Or.inl (fun h => h0 (coefAt_zero h))⟩
          rw [hr]
          push_cast
          rw [mul_mul_mul_comm, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
          ring_nf
    · by_cases h0 : coefAt u.gl scG c.val * zz z c.val = 0
      · exact Or.inl h0
      · right
        have hc : coefAt u.gl scG c.val ≠ 0 := fun h => h0 (by rw [h, zero_mul])
        have hzz : zz z c.val ≠ 0 := fun h => h0 (by rw [h, mul_zero])
        refine ⟨hnrm hc, ?_⟩
        unfold zz at hzz
        by_cases ha : anc c.val = true
        · right; rw [hb.anchor c ha]; norm_num
        · have ha' : anc c.val = false := by simpa using ha
          rw [if_neg ha] at hzz
          have hr := hb.read c ha' hv ⟨u, hu, Or.inl (fun h => hc (coefAt_zero h))⟩
          exact nrm_of_int hzz (by norm_num) hr

/-- **the up products of a unit at a MARK**: coefficient times code -/
theorem up_prod {vt : List (ℕ × ℤ)} {us : List UnitP} {z : ℕ → ℤ} {b : Fin dq → B16} (hb : NormRow vt us z b)
    {u : UnitP} (hu : u ∈ us) (hs : UnitStatic vt u) (c : Fin dq) :
    (bv (bitsAt u.ul c.val)).val * (b c).val = ((coefAt u.ul scU c.val * zz z c.val : ℤ) : ℝ) ∧
      (coefAt u.ul scU c.val * zz z c.val = 0 ∨ (Nrm (bv (bitsAt u.ul c.val)) ∧ Nrm (b c))) ∧
      (bv (bitsAt u.ul c.val)).fin := by
  obtain ⟨hf, hval, hnrm⟩ := coefAt_spec hs.decU c.val
  refine ⟨?_, ?_, hf⟩
  · rw [hval]
    by_cases ha : anc c.val = true
    · have e1 : scU c.val = -4 := by simp [scU, ha]
      have e2 : zz z c.val = 1 := by simp [zz, ha]
      rw [e1, e2, hb.anchor c ha]
      push_cast
      rw [show (2:ℝ) ^ (-4:ℤ) = 1 / 16 by norm_num [zpow_neg]]
      ring
    · have ha' : anc c.val = false := by simpa using ha
      have e1 : scU c.val = 10 := by simp [scU, ha']
      have e2 : zz z c.val = z c.val := by simp [zz, ha']
      rw [e1, e2]
      by_cases h0 : coefAt u.ul scU c.val = 0
      · rw [h0]; simp
      · cases hv : vetoAt vt c.val with
        | some v => exact absurd (coefAt_zero (hs.noVetoU c.val (by rw [hv]; simp))) h0
        | none =>
          have hr := hb.read c ha' hv ⟨u, hu, Or.inr (fun h => h0 (coefAt_zero h))⟩
          rw [hr]
          push_cast
          rw [mul_mul_mul_comm, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
          norm_num
  · by_cases h0 : coefAt u.ul scU c.val * zz z c.val = 0
    · exact Or.inl h0
    · right
      have hc : coefAt u.ul scU c.val ≠ 0 := fun h => h0 (by rw [h, zero_mul])
      have hzz : zz z c.val ≠ 0 := fun h => h0 (by rw [h, mul_zero])
      refine ⟨hnrm hc, ?_⟩
      unfold zz at hzz
      by_cases ha : anc c.val = true
      · right; rw [hb.anchor c ha]; norm_num
      · have ha' : anc c.val = false := by simpa using ha
        rw [if_neg ha] at hzz
        cases hv : vetoAt vt c.val with
        | some v => exact absurd (coefAt_zero (hs.noVetoU c.val (by rw [hv]; simp))) hc
        | none =>
          have hr := hb.read c ha' hv ⟨u, hu, Or.inr (fun h => hc (coefAt_zero h))⟩
          exact nrm_of_int hzz (by norm_num) hr

/-! ### One unit, and the MLP part at a MARK -/

/-- the facts at the codes z that make a unit exact: row sizes at most 2^24, gate at most 256, the up value and every product
gate times up value with at most 8 significant bits -/
structure UnitAt (u : UnitP) (z : ℕ → ℤ) : Prop where
  sizeG : ∑ c : Fin dq, |coefAt u.gl scG c.val * zz z c.val| ≤ 2 ^ 24
  sizeU : ∑ c : Fin dq, |coefAt u.ul scU c.val * zz z c.val| ≤ 2 ^ 24
  gmax : gN u z ≤ 256
  urep : ∃ (mb : ℤ) (tb : ℕ), uN u z = mb * 2 ^ tb ∧ |mb| ≤ 256 ∧ tb ≤ 100
  prod : 0 < gN u z → ∃ (mm : ℤ) (t : ℕ), gN u z * uN u z = mm * 2 ^ t ∧ |mm| ≤ 256 ∧ t ≤ 100

theorem layerOf_g {vt : List (ℕ × ℤ)} {us : List UnitP} {j : Fin Fq} {u : UnitP} (hj : us[j.val]? = some u) (c : Fin dq) :
    (layerOf vt us).g j c = bv (gateBits vt u c.val) := by
  show (match us[j.val]? with | some u => bv (gateBits vt u c.val) | none => 0#16) = _
  rw [hj]

theorem layerOf_u {vt : List (ℕ × ℤ)} {us : List UnitP} {j : Fin Fq} {u : UnitP} (hj : us[j.val]? = some u) (c : Fin dq) :
    (layerOf vt us).u j c = bv (bitsAt u.ul c.val) := by
  show (match us[j.val]? with | some u => bv (bitsAt u.ul c.val) | none => 0#16) = _
  rw [hj]

theorem layerOf_dn {vt : List (ℕ × ℤ)} {us : List UnitP} {j : Fin Fq} {u : UnitP} (hj : us[j.val]? = some u) (c : Fin dq) :
    (layerOf vt us).dn c j = bv (bitsAt u.dl c.val) := by
  show (match us[j.val]? with | some u => bv (bitsAt u.dl c.val) | none => 0#16) = _
  rw [hj]

theorem layerOf_g0 {vt : List (ℕ × ℤ)} {us : List UnitP} {j : Fin Fq} (hj : us[j.val]? = none) (c : Fin dq) :
    (layerOf vt us).g j c = 0#16 := by
  show (match us[j.val]? with | some u => bv (gateBits vt u c.val) | none => 0#16) = _
  rw [hj]

theorem layerOf_u0 {vt : List (ℕ × ℤ)} {us : List UnitP} {j : Fin Fq} (hj : us[j.val]? = none) (c : Fin dq) :
    (layerOf vt us).u j c = 0#16 := by
  show (match us[j.val]? with | some u => bv (bitsAt u.ul c.val) | none => 0#16) = _
  rw [hj]

theorem layerOf_dn0 {vt : List (ℕ × ℤ)} {us : List UnitP} {j : Fin Fq} (hj : us[j.val]? = none) (c : Fin dq) :
    (layerOf vt us).dn c j = 0#16 := by
  show (match us[j.val]? with | some u => bv (bitsAt u.dl c.val) | none => 0#16) = _
  rw [hj]

theorem zero16_fin' : B16.fin (0#16) := by decide

/-- **one unit at a MARK**: the hidden value is exactly 128 max(n, 0) b with n and b its gate and up forms at the codes -/
theorem hidden_unit (hK : K.Ok3 eps base m0 Tmax Pmax Ws Ns) (hsg : Sh2 Ws (Fin Fq) (Fin dq)) {vt : List (ℕ × ℤ)}
    {us : List UnitP} {z : ℕ → ℤ} {T : ℕ} (bb : Fin T → Fin dq → B16) (p : Fin T) (hb : NormRow vt us z (bb p))
    (j : Fin Fq) {u : UnitP} (hj : us[j.val]? = some u) (hs : UnitStatic vt u) (ha : UnitAt u z) :
    (K.hidden (layerOf vt us) bb p j).fin ∧
      (K.hidden (layerOf vt us) bb p j).val = ((128 * max (gN u z) 0 * uN u z : ℤ) : ℝ) := by
  have hu : u ∈ us := List.mem_of_getElem? hj
  have hG := fun c => gate_prod hb hu hs c
  have hU := fun c => up_prod hb hu hs c
  exact unit_exact hK hsg bb p j
    (fun c => by rw [layerOf_g hj]; exact (hG c).2.2)
    (fun c => by rw [layerOf_u hj]; exact (hU c).2.2)
    hb.fin
    (fun c => coefAt u.gl scG c.val * zz z c.val)
    (fun c => by rw [layerOf_g hj]; exact (hG c).1)
    (fun c => by rw [layerOf_g hj]; exact (hG c).2.1)
    ha.sizeG (gN u z) rfl ha.gmax
    (fun c => coefAt u.ul scU c.val * zz z c.val)
    (fun c => by rw [layerOf_u hj]; exact (hU c).1)
    (fun c => by rw [layerOf_u hj]; exact (hU c).2.1)
    ha.sizeU (uN u z) rfl ha.urep ha.prod

/-- **a slot without a unit**: the hidden value is 0 -/
theorem hidden_none (hK : K.Ok3 eps base m0 Tmax Pmax Ws Ns) (hsg : Sh2 Ws (Fin Fq) (Fin dq)) (vt : List (ℕ × ℤ))
    {us : List UnitP} {T : ℕ} (bb : Fin T → Fin dq → B16) (p : Fin T) (hbf : ∀ c, (bb p c).fin)
    (j : Fin Fq) (hj : us[j.val]? = none) :
    (K.hidden (layerOf vt us) bb p j).fin ∧ (K.hidden (layerOf vt us) bb p j).val = 0 := by
  have hz : ∀ (w : Fin Fq → Fin dq → B16), (∀ c, w j c = 0#16) → IsRound 0 (K.lin w bb p j) := by
    intro w hw
    have h := gate_exact hK w bb p j hsg (fun c => by rw [hw c]; exact zero16_fin') hbf (fun _ => 0)
      (fun c => by rw [hw c, val_zero16, zero_mul]; simp) (fun c => Or.inl rfl) (by simp)
    simpa using h
  have hgr := hz (layerOf vt us).g (fun c => layerOf_g0 hj c)
  have hur := hz (layerOf vt us).u (fun c => layerOf_u0 hj c)
  exact hidden_off hK.toOk2 bb p j hgr.fin (Or.inl hgr.zero) hur.fin

/-- what slot j holds: f of its unit, 0 without a unit -/
def slotVal (us : List UnitP) (f : UnitP → ℤ) (j : ℕ) : ℤ := match us[j]? with
  | some u => f u
  | none => 0

theorem slotVal_some {us : List UnitP} {f : UnitP → ℤ} {j : ℕ} {u : UnitP} (h : us[j]? = some u) : slotVal us f j = f u := by
  unfold slotVal; rw [h]

theorem slotVal_none {us : List UnitP} {f : UnitP → ℤ} {j : ℕ} (h : us[j]? = none) : slotVal us f j = 0 := by
  unfold slotVal; rw [h]

theorem abs_slotVal (us : List UnitP) (f : UnitP → ℤ) (j : ℕ) : |slotVal us f j| = slotVal us (fun u => |f u|) j := by
  cases h : us[j]? with
  | some u => rw [slotVal_some h, slotVal_some h]
  | none => rw [slotVal_none h, slotVal_none h, abs_zero]

/-- a sum over the hidden slots of what the units give: the sum over the units -/
theorem sum_slots (f : UnitP → ℤ) : ∀ (us : List UnitP) (F : ℕ), us.length ≤ F →
    ∑ j : Fin F, slotVal us f j.val = (us.map f).sum
  | [], F, _ => by simp [slotVal]
  | u :: rest, F, h => by
    obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by simp at h; omega⟩
    rw [Fin.sum_univ_succ]
    have h0 : slotVal (u :: rest) f (0 : Fin (F' + 1)).val = f u := by simp [slotVal]
    have h1 : ∀ k : Fin F', slotVal (u :: rest) f k.succ.val = slotVal rest f k.val := by
      intro k; simp [slotVal]
    rw [h0, Finset.sum_congr rfl (fun k _ => h1 k), sum_slots f rest F' (by simp at h; omega)]
    simp

/-- the output of the units in column c, in units of 2^eo: the sum of d max(n, 0) b -/
noncomputable def outN (eo : ℤ) (us : List UnitP) (z : ℕ → ℤ) (c : ℕ) : ℤ :=
  (us.map fun u => coefAt u.dl (fun _ => eo - 7) c * (max (gN u z) 0 * uN u z)).sum

/-- **the MLP part at a MARK**: exactly the output of the units, in every column -/
theorem mlp_mark (hK : K.Ok3 eps base m0 Tmax Pmax Ws Ns) (hsg : Sh2 Ws (Fin Fq) (Fin dq))
    (hsd : Sh2 Ws (Fin dq) (Fin Fq)) {vt : List (ℕ × ℤ)} {us : List UnitP} (hlen : us.length ≤ Fq) {z : ℕ → ℤ}
    {T : ℕ} (x : Fin T → Fin dq → B16) (p : Fin T) (hb : NormRow vt us z (K.norm (layerOf vt us).n2 x p))
    (hstat : ∀ u ∈ us, UnitStatic vt u) (hat : ∀ u ∈ us, UnitAt u z) (eo : ℤ) (he1 : -126 ≤ eo) (he2 : eo ≤ 90)
    (hdec : ∀ u ∈ us, rowDec u.dl (fun _ => eo - 7) = true) (c : Fin dq)
    (hsz : (us.map fun u => |coefAt u.dl (fun _ => eo - 7) c.val * (max (gN u z) 0 * uN u z)|).sum ≤ 2 ^ 24)
    (hrep : |outN eo us z c.val| ≤ 256) :
    (K.mlpPart (layerOf vt us) x p c).fin ∧
      (K.mlpPart (layerOf vt us) x p c).val = (outN eo us z c.val : ℝ) * (2:ℝ) ^ eo := by
  set L := layerOf vt us with hL
  set bb := K.norm L.n2 x with hbb
  have hH : ∀ j : Fin Fq, (K.hidden L bb p j).fin ∧
      (K.hidden L bb p j).val = (slotVal us (fun u => 128 * max (gN u z) 0 * uN u z) j.val : ℝ) := by
    intro j
    cases hj : us[j.val]? with
    | some u =>
      have hu : u ∈ us := List.mem_of_getElem? hj
      rw [slotVal_some hj]
      exact hidden_unit hK hsg bb p hb j hj (hstat u hu) (hat u hu)
    | none =>
      rw [slotVal_none hj]
      have := hidden_none hK hsg vt bb p hb.fin j hj
      exact ⟨this.1, by rw [this.2]; simp⟩
  have hprod : ∀ j : Fin Fq, (L.dn c j).val * (K.hidden L bb p j).val =
      (slotVal us (fun u => coefAt u.dl (fun _ => eo - 7) c.val * (max (gN u z) 0 * uN u z)) j.val : ℝ) * (2:ℝ) ^ eo ∧
      (slotVal us (fun u => coefAt u.dl (fun _ => eo - 7) c.val * (max (gN u z) 0 * uN u z)) j.val = 0 ∨
        (Nrm (L.dn c j) ∧ Nrm (K.hidden L bb p j))) ∧ (L.dn c j).fin := by
    intro j
    obtain ⟨hhf, hhv⟩ := hH j
    cases hj : us[j.val]? with
    | some u =>
      have hu : u ∈ us := List.mem_of_getElem? hj
      obtain ⟨hdf, hdv, hdn⟩ := coefAt_spec (hdec u hu) c.val
      rw [slotVal_some hj] at hhv ⊢
      rw [hL, layerOf_dn hj c, ← hL]
      refine ⟨?_, ?_, hdf⟩
      · rw [hdv, hhv]
        push_cast
        rw [show (2:ℝ) ^ eo = (2:ℝ) ^ (eo - 7) * 128 by
          rw [show (128:ℝ) = (2:ℝ) ^ (7:ℤ) by norm_num, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]; congr 1; ring]
        ring
      · by_cases h0 : coefAt u.dl (fun _ => eo - 7) c.val * (max (gN u z) 0 * uN u z) = 0
        · exact Or.inl h0
        · right
          have hc : coefAt u.dl (fun _ => eo - 7) c.val ≠ 0 := fun h => h0 (by rw [h, zero_mul])
          have hm : 128 * max (gN u z) 0 * uN u z ≠ 0 := by
            intro h; apply h0
            have : max (gN u z) 0 * uN u z = 0 := by linarith
            rw [this, mul_zero]
          exact ⟨hdn hc, nrm_of_int (e := 0) hm (by norm_num) (by rw [hhv]; simp)⟩
    | none =>
      rw [slotVal_none hj]
      rw [hL, layerOf_dn0 hj c, ← hL]
      exact ⟨by rw [val_zero16, zero_mul]; simp, Or.inl rfl, zero16_fin'⟩
  have hsum := sum_slots (fun u => coefAt u.dl (fun _ => eo - 7) c.val * (max (gN u z) 0 * uN u z)) us Fq hlen
  have hsabs : ∑ j : Fin Fq, |slotVal us (fun u => coefAt u.dl (fun _ => eo - 7) c.val * (max (gN u z) 0 * uN u z)) j.val| =
      (us.map fun u => |coefAt u.dl (fun _ => eo - 7) c.val * (max (gN u z) 0 * uN u z)|).sum := by
    rw [← sum_slots (fun u => |coefAt u.dl (fun _ => eo - 7) c.val * (max (gN u z) 0 * uN u z)|) us Fq hlen]
    exact Finset.sum_congr rfl fun j _ => abs_slotVal _ _ _
  have h := lin_exact_val hK L.dn (K.hidden L bb) p c hsd (fun j => (hprod j).2.2) (fun j => (hH j).1) eo he1 he2
    (fun j => slotVal us (fun u => coefAt u.dl (fun _ => eo - 7) c.val * (max (gN u z) 0 * uN u z)) j.val)
    (fun j => (hprod j).1) (fun j => (hprod j).2.1) (by rw [hsabs]; exact hsz)
    (by rw [hsum]; exact hrep)
  rw [hsum] at h
  exact h

end TM.Arith
