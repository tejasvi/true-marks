/-
TM.Look.MarkE3: the output of the MLP of a layer without heads at a MARK row in integer form with the shifts s is the integer
model's (`mlp_modelE`), and the layer leaves the MARK row in integer form z' with the same shifts (`layer_intE`).

Adapted from the parse framework's TM.Parse.MarkOut (`hidI_form`, `dnRowOK`, `prod_dn`, `mlp_model`), TM.Parse.MarkLayer (`dnEntOK`,
`dnSize`, `intLayerOK`) and TM.Parse.MarkLayerInt (`restSq_int`, `outI_anc`, `layer_int`), with the shifts s of
TM.Look.MarkE1: the products of the down row of column c are whole multiples of 2^(-15 - s c), and the new entry of column c
is z'_c 2^(-14 - s c).  The data checks (`intLayerOKE`, computed by the kernel): no q, k, v, o rows; every gate row meets
`gateRowOKE`; every up row is the single entry 2^-11 at anchor 1 or at a column that is no anchor; every down row is off the
anchors and the veto's support, its entries times 2^(s c) are whole multiples of 2^118 (of 2^(132 + s c0) for an erasure or a
copy reading c0), and its sizes add up to at most 2^24 units of 2^(-15 - s c).
-/
import TM.Look.MarkE2
import TM.Parse.MarkLayerInt

set_option maxRecDepth 100000

open scoped BigOperators
open B16 NetSem NetSem2

namespace TM.Look

open Cert TM.Parse

variable {K : Kernel} {eps base : ℝ} {m0 Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}

/-- the column that the up row of unit j reads (0 if none) -/
def upC (B : BlockData) (j : Nat) : Nat := (upCol B j).getD 0

/-- a down entry of the integer model at column c: a unit below 9728; the entry times 2^(s c) a whole multiple of 2^118 (of
2^(132 + s c0) for an erasure or a copy reading the column c0) -/
def dnEntOKE (s : ℕ → ℕ) (B : BlockData) (c : Nat) (e : Nat × Nat) : Bool :=
  decide (e.1 < 9728) &&
    (if upNonAnc B e.1 then ivb e.2 * 2 ^ s c % 2 ^ (132 + s (upC B e.1)) == 0 else ivb e.2 * 2 ^ s c % 2 ^ 118 == 0)

/-- the size of the down row of column c, in units of 2^(-15 - s c): |w| 2^(15 + s c) times 256 (AND) or 2^(-6 - s c0)
(erasure or copy) -/
def dnSizeE (s : ℕ → ℕ) (B : BlockData) (c : Nat) (rest : List (Nat × Nat)) : ℚ :=
  (rest.map fun e => |valQ e.2| * 2 ^ (15 + s c) *
    (if upNonAnc B e.1 then 1 / (64 * 2 ^ s (upC B e.1)) else 256)).sum

/-- the data check of one down row -/
def dnRowOKE (s : ℕ → ℕ) (B : BlockData) (vq : Nat) (r : RowSpec) : Bool :=
  r.vexp.isNone && decide (r.i < 2560) && !(anc.contains r.i) && fld vq r.i % 32768 == 0 &&
    decide ((r.rest.map (·.1)).Nodup) && r.rest.all (dnEntOKE s B r.i) && decide (dnSizeE s B r.i r.rest ≤ 2 ^ 24)

/-- **the data checks of a layer without heads, with the shifts s** -/
def intLayerOKE (s : ℕ → ℕ) (B : BlockData) (vq : Nat) : Bool :=
  B.q.isEmpty && B.k.isEmpty && B.v.isEmpty && B.o.isEmpty &&
  B.g.all (fun r => gateRowOKE s vq r.rest) && B.u.all upOK && B.dn.all (dnRowOKE s B vq)

theorem upC_of {B : BlockData} {j c0 : Nat} (h : upCol B j = some c0) : upC B j = c0 := by
  unfold upC; rw [h]; rfl

/-- the hidden values of the integer model, in the regime: a whole number of size at most 256 for a unit whose up row reads an
anchor, a whole multiple of 2^(-14 - s c0) of size at most 256 times that for a unit whose up row reads another column c0 -/
theorem hidI_formE {s : ℕ → ℕ} {B : BlockData} {vq : Nat} {z : Fin 2560 → ℤ} (hsmall : ∀ c, |z c| ≤ 256)
    (hup : B.u.all upOK = true) {z' : ℕ → ℤ} (hreg : RegimeE s B vq (zN z) z') (j : Nat) (hj : j < 9728) :
    (upNonAnc B j = false → ∃ n : ℤ, hidIE s B (zN z) j = n ∧ |n| ≤ 256) ∧
    (upNonAnc B j = true → ∃ w : ℤ, hidIE s B (zN z) j = w / 2 ^ (14 + s (upC B j)) ∧ |w| ≤ 256) := by
  have hzN : ∀ c, |zN z c| ≤ 256 := by
    intro c; unfold zN; split_ifs
    · exact hsmall _
    · norm_num
  unfold hidIE upNonAnc upC
  unfold upCol
  cases hu : restOf B.u j with
  | none => exact ⟨fun _ => ⟨0, by simp, by norm_num⟩, fun h => by simp at h⟩
  | some rest =>
    have hmem : ∃ ru ∈ B.u, ru.rest = rest := by
      unfold restOf at hu
      cases hf : B.u.find? (fun r => r.i == j) with
      | none => rw [hf] at hu; simp at hu
      | some ru =>
        rw [hf] at hu
        simp only [Option.map_some, Option.some.injEq] at hu
        exact ⟨ru, find_mem hf, hu⟩
    obtain ⟨ru, hru, hre⟩ := hmem
    have hok := List.all_eq_true.mp hup ru hru
    unfold upOK at hok
    simp only [Bool.and_eq_true] at hok
    rw [hre] at hok
    match rest, hok with
    | [(c0, bu)], hok =>
      by_cases hb : bu = 14848
      · subst hb
        simp only [valQ_14848]
        have hgr := hreg.gate j hj
        refine ⟨fun hna => ?_, fun hna => ?_⟩
        · -- the up row reads an anchor: the hidden value G / 128
          have hca : c0 ∈ anc := by simpa using hna
          unfold xhatQE
          rw [if_pos hca]
          rcases hgr with h0 | hneg | ⟨n, hn1, hn2, hGn⟩
          · exact ⟨0, by rw [if_neg (by omega)]; simp, by norm_num⟩
          · exact ⟨0, by rw [if_neg (by omega)]; simp, by norm_num⟩
          · refine ⟨n, ?_, by rw [abs_le]; constructor <;> omega⟩
            rw [if_pos (by omega), hGn]; push_cast; ring
        · -- another column: the gate is 0, at most -128, or 128; the hidden value z_c0 2^(-14 - s c0)
          have hca : c0 ∉ anc := by simpa using hna
          unfold xhatQE
          rw [if_neg hca]
          have hcopy := hreg.copy j hj (by
            intro c0' hc0'
            unfold upCol at hc0'
            rw [hu] at hc0'
            cases hc0'
            exact hca)
          rcases hcopy with h0 | hneg | h128
          · exact ⟨0, by rw [if_neg (by omega)]; simp, by norm_num⟩
          · exact ⟨0, by rw [if_neg (by omega)]; simp, by norm_num⟩
          · refine ⟨zN z c0, ?_, hzN c0⟩
            rw [if_pos (by omega), h128]
            simp only [Option.getD_some]
            push_cast
            rw [pow_add]
            field_simp
            ring
      · exfalso
        simp only [Bool.and_eq_true, beq_iff_eq] at hok
        exact hb hok.2.1.1
    | [], hok => simp at hok
    | _ :: _ :: _, hok => simp at hok

/-- a whole number ivb with ivb 2^m a nonzero multiple of 2^k (k >= 118): at least 2^118 / 2^m in size -/
theorem ivb_lower {v : ℤ} {m k : ℕ} (hk : 118 ≤ k) (hdiv : v * 2 ^ m % 2 ^ k = 0) (hv : v ≠ 0) :
    (2:ℝ) ^ (118:ℕ) ≤ |(v : ℝ)| * 2 ^ m := by
  obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hdiv
  have hq0 : q ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hq
    have : (2:ℤ) ^ m ≠ 0 := by positivity
    exact hv (by simpa [this] using hq)
  have hq1 : (1:ℝ) ≤ |(q : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hq0
  have hR : (v : ℝ) * 2 ^ m = 2 ^ k * q := by exact_mod_cast hq
  have habs : |(v : ℝ)| * 2 ^ m = 2 ^ k * |(q : ℝ)| := by
    rw [← abs_of_pos (by positivity : (0:ℝ) < 2 ^ m), ← abs_mul, hR, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 ^ k)]
  rw [habs]
  calc (2:ℝ) ^ (118:ℕ) ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
    _ = 2 ^ k * 1 := (mul_one _).symm
    _ ≤ 2 ^ k * |(q : ℝ)| := by gcongr

/-- the product of a down entry at column c with a hidden value of the model is a whole multiple of 2^(-15 - s c), of size at
most the entry's share of the down row's size budget -/
theorem prod_dnE {s : ℕ → ℕ} {B : BlockData} {vq : Nat} {z : Fin 2560 → ℤ} (hsmall : ∀ c, |z c| ≤ 256)
    (hup : B.u.all upOK = true) {z' : ℕ → ℤ} (hreg : RegimeE s B vq (zN z) z') {c : Nat}
    {e : Nat × Nat} (he : dnEntOKE s B c e = true) :
    ∃ q : ℤ, (valQ e.2 * hidIE s B (zN z) e.1 : ℚ) = q / 2 ^ (15 + s c) ∧
      (|q| : ℚ) ≤ |valQ e.2| * 2 ^ (15 + s c) * (if upNonAnc B e.1 then 1 / (64 * 2 ^ s (upC B e.1)) else 256) := by
  unfold dnEntOKE at he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at he
  obtain ⟨hj, hdiv⟩ := he
  have hf := hidI_formE hsmall hup hreg e.1 hj
  by_cases hna : upNonAnc B e.1 = true
  · rw [if_pos hna] at hdiv
    rw [if_pos hna]
    simp only [beq_iff_eq] at hdiv
    obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hdiv
    obtain ⟨w, hw, hwb⟩ := hf.2 hna
    set c0 := upC B e.1
    have hv : valQ e.2 = (q : ℚ) * 2 ^ (132 + s c0) / (2 ^ s c * 2 ^ 133) := by
      unfold valQ
      have hq' : (ivb e.2 : ℚ) * 2 ^ s c = 2 ^ (132 + s c0) * q := by exact_mod_cast hq
      field_simp
      linear_combination hq'
    refine ⟨q * w, ?_, ?_⟩
    · rw [hw, hv]; push_cast
      rw [pow_add, pow_add, pow_add]
      field_simp
    · rw [hv]
      have hw' : (|(w : ℚ)|) ≤ 256 := by exact_mod_cast hwb
      have e1 : |(q : ℚ) * 2 ^ (132 + s c0) / (2 ^ s c * 2 ^ 133)| * 2 ^ (15 + s c) * (1 / (64 * 2 ^ s c0)) =
          256 * |(q : ℚ)| := by
        rw [abs_div, abs_mul, abs_of_pos (by positivity : (0:ℚ) < 2 ^ (132 + s c0)),
          abs_of_pos (by positivity : (0:ℚ) < 2 ^ s c * 2 ^ 133)]
        rw [pow_add, pow_add]
        field_simp
        ring
      rw [e1]
      push_cast
      rw [abs_mul]
      have hq0 : (0:ℚ) ≤ |(q : ℚ)| := abs_nonneg _
      nlinarith
  · have hna' : upNonAnc B e.1 = false := by simpa using hna
    rw [if_neg hna] at hdiv
    rw [if_neg hna]
    simp only [beq_iff_eq] at hdiv
    obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hdiv
    obtain ⟨n, hn, hnb⟩ := hf.1 hna'
    have hv : valQ e.2 = (q : ℚ) * 2 ^ 118 / (2 ^ s c * 2 ^ 133) := by
      unfold valQ
      have hq' : (ivb e.2 : ℚ) * 2 ^ s c = 2 ^ 118 * q := by exact_mod_cast hq
      field_simp
      linear_combination hq'
    refine ⟨q * n, ?_, ?_⟩
    · rw [hn, hv]; push_cast
      rw [pow_add]
      field_simp
    · rw [hv]
      have hn' : (|(n : ℚ)|) ≤ 256 := by exact_mod_cast hnb
      have e1 : |(q : ℚ) * 2 ^ 118 / (2 ^ s c * 2 ^ 133)| * 2 ^ (15 + s c) * 256 = 256 * |(q : ℚ)| := by
        rw [abs_div, abs_mul, abs_of_pos (by positivity : (0:ℚ) < 2 ^ 118),
          abs_of_pos (by positivity : (0:ℚ) < 2 ^ s c * 2 ^ 133)]
        rw [pow_add]
        field_simp
      rw [e1]
      push_cast
      rw [abs_mul]
      have hq0 : (0:ℚ) ≤ |(q : ℚ)| := abs_nonneg _
      nlinarith

/-- **the output of the MLP of a layer without heads is the integer model's**, in the regime -/
theorem mlp_modelE (hK : K.Ok3 eps base m0 Tmax Pmax Ws Ns) (heps : eps = 1 / 1000000) (hd : Sz2 Ns 2560)
    (hsg : Sh2 Ws (Fin 9728) (Fin 2560)) (hsd : Sh2 Ws (Fin 2560) (Fin 9728)) {B : BlockData} {vq : Nat}
    (hgf : ∀ (j : Fin 9728) (c : Fin 2560), ((layerOf B vq 2560 32 8 64 9728).g j c).fin)
    (hvanc : ∀ a ∈ anc, fld vq a % 32768 = 0) {s : ℕ → ℕ} (hs : ShiftOK s)
    (hgok : B.g.all (fun r => gateRowOKE s vq r.rest) = true)
    (hun : B.u.all noVeto = true) (hup : B.u.all upOK = true)
    (hdnv : B.dn.all noVeto = true) (hdok : B.dn.all (dnRowOKE s B vq) = true)
    (hdnf : ∀ (c : Fin 2560) (j : Fin 9728), ((layerOf B vq 2560 32 8 64 9728).dn c j).fin)
    {T : ℕ} (y : Fin T → Fin 2560 → B16) (p : Fin T) {z : Fin 2560 → ℤ} (hy : IntRowE (y p) z s)
    (hzv : ∀ c : Fin 2560, fld vq c.val % 32768 ≠ 0 → z c = 0)
    {z' : ℕ → ℤ} (hreg : RegimeE s B vq (zN z) z') (c : Fin 2560) :
    (K.mlpPart (layerOf B vq 2560 32 8 64 9728) y p c).fin ∧
      (K.mlpPart (layerOf B vq 2560 32 8 64 9728) y p c).val = ((outIE s B (zN z) c.val : ℚ) : ℝ) := by
  set A := layerOf B vq 2560 32 8 64 9728 with hA
  set h := K.hidden A (K.norm A.n2 y) with hhdef
  have hh : ∀ j, (h p j).fin ∧ (h p j).val = ((hidIE s B (zN z) j.val : ℚ) : ℝ) :=
    fun j => hid_modelE hK heps hd hsg hgf hvanc hs hgok hun hup y p hy hzv hreg j
  have hsc := hs c.val
  show (K.lin A.dn h p c).fin ∧ (K.lin A.dn h p c).val = _
  cases hf : B.dn.find? (fun r => r.i == c.val) with
  | none =>
    have hent : ∀ j : Fin 9728, A.dn c j = 0#16 := fun j => by
      show bentry B.dn vq c.val j.val = _; exact bentry_none hdnv hf j.val
    have h0 := lin_zero2 hK.toOk2 A.dn h p c hsd (fun j => by rw [hent j]; decide) (fun j => (hh j).1)
      (fun j => by rw [hent j, val_zero16, zero_mul])
    refine ⟨h0.1, ?_⟩
    rw [h0.2]
    unfold outIE
    rw [restOf_none hf]
    simp
  | some rd =>
    have hok := List.all_eq_true.mp hdok rd (find_mem hf)
    unfold dnRowOKE at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hnd⟩, hents⟩, hsz⟩ := hok
    have hri : rd.i = c.val := by
      have := List.find?_some hf
      simpa using this
    rw [hri] at hents hsz
    have hent : ∀ j : Fin 9728, A.dn c j = bv (restAt rd.rest j.val) := fun j => by
      show bentry B.dn vq c.val j.val = _; exact bentry_found hdnv hf j.val
    have hlt : ∀ e ∈ rd.rest, e.1 < 9728 := by
      intro e he
      have := List.all_eq_true.mp hents e he
      unfold dnEntOKE at this
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      exact this.1
    have hsmall : ∀ c, |z c| ≤ 256 := hy.small
    -- every product is a whole multiple of 2^(-15 - s c)
    have hq : ∀ j : Fin 9728, ∃ q : ℤ, (valQ (restAt rd.rest j.val) * hidIE s B (zN z) j.val : ℚ) = q / 2 ^ (15 + s c.val) ∧
        (|q| : ℚ) ≤ |valQ (restAt rd.rest j.val)| * 2 ^ (15 + s c.val) *
          (if upNonAnc B j.val then 1 / (64 * 2 ^ s (upC B j.val)) else 256) := by
      intro j
      by_cases hm : ∃ e ∈ rd.rest, e.1 = j.val
      · obtain ⟨e, he, hej⟩ := hm
        have hre := restAt_eq_of_mem hnd he
        rw [← hej, hre]
        exact prod_dnE hsmall hup hreg (List.all_eq_true.mp hents e he)
      · push Not at hm
        rw [restAt_eq_zero hm, valQ_zero]
        exact ⟨0, by simp, by simp⟩
    choose zd hzd using hq
    have hprod : ∀ j : Fin 9728, (A.dn c j).val * (h p j).val = (zd j : ℝ) * (2:ℝ) ^ (-15 - (s c.val : ℤ)) := by
      intro j
      rw [hent j, (hh j).2, ← valQ_cast, ← Rat.cast_mul, (hzd j).1, zpow_m15]
      push_cast
      rw [pow_add]
      ring
    -- the factors of a nonzero product are normal
    have hnrm : ∀ j : Fin 9728, (A.dn c j).val * (h p j).val = 0 ∨ (Nrm (A.dn c j) ∧ Nrm (h p j)) := by
      intro j
      by_cases h0 : (A.dn c j).val * (h p j).val = 0
      · exact Or.inl h0
      · right
        have hd0 : (A.dn c j).val ≠ 0 := fun h' => h0 (by rw [h', zero_mul])
        have hh0 : (h p j).val ≠ 0 := fun h' => h0 (by rw [h', mul_zero])
        refine ⟨Or.inr ?_, Or.inr ?_⟩
        · -- a nonzero down entry: at least 2^(-15 - s c) in size
          rw [hent j] at hd0 ⊢
          have hm : ∃ e ∈ rd.rest, e.1 = j.val := by
            by_contra hm
            push Not at hm
            apply hd0
            rw [restAt_eq_zero hm, bv_zero, val_zero16]
          obtain ⟨e, he, hej⟩ := hm
          have hre := restAt_eq_of_mem hnd he
          rw [← hej, hre] at hd0 ⊢
          have hde := List.all_eq_true.mp hents e he
          unfold dnEntOKE at hde
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hde
          have hv0 : ivb e.2 ≠ 0 := by intro h'; apply hd0; rw [val_ivb, h']; simp
          have hlow : (2:ℝ) ^ (118:ℕ) ≤ |(ivb e.2 : ℝ)| * 2 ^ s c.val := by
            split_ifs at hde with hna
            · simp only [beq_iff_eq] at hde
              exact ivb_lower (k := 132 + s (upC B e.1)) (by omega) hde.2 hv0
            · simp only [beq_iff_eq] at hde
              exact ivb_lower le_rfl hde.2 hv0
          rw [val_ivb, abs_mul, abs_of_pos (by positivity : (0:ℝ) < (2:ℝ) ^ (-133:ℤ))]
          have h2 : (2:ℝ) ^ (-126:ℤ) * 2 ^ s c.val * 2 ^ (133:ℕ) ≤ 2 ^ (118:ℕ) := by
            rw [← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero]
            exact zpow_le_zpow_right₀ (by norm_num) (by push_cast; omega)
          have h3 : (2:ℝ) ^ (-133:ℤ) * 2 ^ (133:ℕ) = 1 := by
            rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]; norm_num
          have hpos : (0:ℝ) < 2 ^ s c.val * 2 ^ (133:ℕ) := by positivity
          have key : (2:ℝ) ^ (-126:ℤ) * (2 ^ s c.val * 2 ^ (133:ℕ)) ≤
              |(ivb e.2 : ℝ)| * (2:ℝ) ^ (-133:ℤ) * (2 ^ s c.val * 2 ^ (133:ℕ)) := by
            have e1 : |(ivb e.2 : ℝ)| * (2:ℝ) ^ (-133:ℤ) * (2 ^ s c.val * 2 ^ (133:ℕ)) =
                |(ivb e.2 : ℝ)| * 2 ^ s c.val * ((2:ℝ) ^ (-133:ℤ) * 2 ^ (133:ℕ)) := by ring
            rw [e1, h3, mul_one]
            linarith [h2, hlow]
          exact le_of_mul_le_mul_right key hpos
        · -- a nonzero hidden value: a whole number or a whole multiple of 2^(-14 - s c0)
          rw [(hh j).2] at hh0 ⊢
          have hf := hidI_formE hsmall hup hreg j.val j.isLt
          by_cases hna : upNonAnc B j.val = true
          · obtain ⟨w, hw, _⟩ := hf.2 hna
            rw [hw] at hh0 ⊢
            have hw0 : w ≠ 0 := by intro h'; apply hh0; rw [h']; simp
            have hw1 : (1:ℝ) ≤ |(w : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hw0
            have hs0 := hs (upC B j.val)
            push_cast
            rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 ^ (14 + s (upC B j.val))), le_div_iff₀ (by positivity)]
            have : (2:ℝ) ^ (-126:ℤ) * 2 ^ (14 + s (upC B j.val)) ≤ 1 := by
              rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]; exact zpow_le_one_of_nonpos₀ (by norm_num) (by push_cast; omega)
            linarith
          · obtain ⟨n, hn, _⟩ := hf.1 (by simpa using hna)
            rw [hn] at hh0 ⊢
            have hn0 : n ≠ 0 := by intro h'; apply hh0; rw [h']; simp
            have hn1 : (1:ℝ) ≤ |(n : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn0
            push_cast
            have : (2:ℝ) ^ (-126:ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
            linarith
    -- the size budget
    let Fb : ℕ → ℕ → ℚ := fun j b => |valQ b| * 2 ^ (15 + s c.val) *
      (if upNonAnc B j then 1 / (64 * 2 ^ s (upC B j)) else 256)
    have hFb0 : ∀ j, Fb j 0 = 0 := fun j => by simp only [Fb, valQ_zero, abs_zero, zero_mul]
    have hsum_b := sum_restAt_gen (d := 9728) Fb hFb0 rd.rest hnd hlt
    have hzsum : (∑ j : Fin 9728, |zd j| : ℤ) ≤ 2 ^ 24 := by
      have h1 : ((∑ j : Fin 9728, |zd j| : ℤ) : ℚ) ≤ ∑ j : Fin 9728, Fb j.val (restAt rd.rest j.val) := by
        push_cast
        exact Finset.sum_le_sum fun j _ => (hzd j).2
      have h2 : ∑ j : Fin 9728, Fb j.val (restAt rd.rest j.val) = dnSizeE s B c.val rd.rest := by rw [hsum_b]; rfl
      have h3 : ((∑ j : Fin 9728, |zd j| : ℤ) : ℚ) ≤ 2 ^ 24 := by rw [h2] at h1; linarith
      exact_mod_cast h3
    have hp15 : (0:ℝ) < (2:ℝ) ^ (-15 - (s c.val : ℤ)) := by positivity
    have habs : ∑ j : Fin 9728, |(A.dn c j).val * (h p j).val| =
        ((∑ j : Fin 9728, |zd j| : ℤ) : ℝ) * (2:ℝ) ^ (-15 - (s c.val : ℤ)) := by
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hprod j, abs_mul, abs_of_pos hp15]
    have hzR : ((∑ j : Fin 9728, |zd j| : ℤ) : ℝ) ≤ 2 ^ 24 := by exact_mod_cast hzsum
    have hsize : ∑ j : Fin 9728, |(A.dn c j).val * (h p j).val| ≤ (2:ℝ) ^ (24:ℤ) * (2:ℝ) ^ (-15 - (s c.val : ℤ)) := by
      rw [habs]
      apply mul_le_mul_of_nonneg_right _ hp15.le
      rw [show (2:ℝ) ^ (24:ℤ) = 2 ^ 24 by norm_num]
      exact hzR
    have h120 : ∑ j : Fin 9728, |(A.dn c j).val * (h p j).val| ≤ (2:ℝ) ^ (120:ℤ) := by
      refine hsize.trans ?_
      rw [← zpow_add₀ two_ne_zero]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hR := hK.lin_exact24 A.dn h p c hsd (fun j => hdnf c j)
      (fun j => (hh j).1) (-15 - (s c.val : ℤ)) (by omega) hnrm (fun j => ⟨zd j, hprod j⟩) hsize h120
    -- the exact sum is the model's output
    have hsumQ : ∑ j : Fin 9728, (A.dn c j).val * (h p j).val = ((outIE s B (zN z) c.val : ℚ) : ℝ) := by
      let F : ℕ → ℕ → ℚ := fun j b => valQ b * hidIE s B (zN z) j
      have hF0 : ∀ j, F j 0 = 0 := fun j => by simp only [F, valQ_zero, zero_mul]
      have hs := sum_restAt_gen (d := 9728) F hF0 rd.rest hnd hlt
      have e1 : ∀ j : Fin 9728, (A.dn c j).val * (h p j).val = ((F j.val (restAt rd.rest j.val) : ℚ) : ℝ) := by
        intro j
        rw [hent j, (hh j).2, ← valQ_cast]
        simp only [F]
        push_cast
        ring
      rw [Finset.sum_congr rfl (fun j _ => e1 j), ← Rat.cast_sum, hs]
      unfold outIE
      rw [restOf_found hf]
    -- the regime: the output is (z' - z) 2^(-14 - s c), a bf16 number
    have hstep := hreg.step c.val c.isLt
    unfold stepIE at hstep
    rw [zN_fin] at hstep
    have hsm := (hreg.small c.val c.isLt).2
    rw [zN_fin] at hsm
    have hout : ((outIE s B (zN z) c.val : ℚ) : ℝ) = ((z' c.val - z c : ℤ) : ℝ) * (2:ℝ) ^ (-14 - (s c.val : ℤ)) := by
      have hq : (outIE s B (zN z) c.val : ℚ) = ((z' c.val - z c : ℤ) : ℚ) / 2 ^ (14 + s c.val) := by
        rw [eq_div_iff (by positivity)]
        push_cast
        linarith
      rw [hq, zpow_m14]
      push_cast
      rw [pow_add]
      ring
    obtain ⟨bo, hbo1, hbo2⟩ := B16.exists_val (z' c.val - z c) (-14 - (s c.val : ℤ)) hsm (by omega) (by omega)
    rw [hsumQ] at hR
    refine ⟨hR.fin, ?_⟩
    rw [hR.exact hbo1 (by rw [hout, hbo2])]
    rw [hbo2, hout]

/-- the squares outside the anchors of a row in integer form z' with the shifts s, in units of 2^-28 -/
theorem restSq_intE {r : Fin 2560 → B16} {z' : ℕ → ℤ} {s : ℕ → ℕ}
    (h : ∀ c : Fin 2560, c.val ∉ anc → (r c).val = (z' c.val : ℝ) * (2:ℝ) ^ (-14 - (s c.val : ℤ))) :
    restSq r = ((sqIE s z' : ℚ) : ℝ) * (2:ℝ) ^ (-28:ℤ) := by
  unfold restSq sqIE
  have e1 : ∀ c : Fin 2560, (if c.val ∈ anc then (0:ℝ) else (r c).val ^ 2) =
      (((if c.val ∈ anc then (0:ℚ) else (z' c.val : ℚ) ^ 2 / 4 ^ s c.val : ℚ) : ℝ)) * (2:ℝ) ^ (-28:ℤ) := by
    intro c
    by_cases hc : c.val ∈ anc
    · simp [hc]
    · rw [if_neg hc, if_neg hc, h c hc, zpow_m14]
      have h28 : (2:ℝ) ^ (-28:ℤ) = 1 / 268435456 := by norm_num
      rw [h28]
      push_cast
      rw [show (4:ℝ) ^ s c.val = (2 ^ s c.val) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
      field_simp
      ring
  rw [Finset.sum_congr rfl (fun c _ => e1 c), ← Finset.sum_mul, list_range_sum, ← Fin.sum_univ_eq_sum_range]
  push_cast
  rfl

/-- the MLP output of the integer model is 0 at an anchor: no down row has an anchor as its index -/
theorem outIE_anc {s : ℕ → ℕ} {B : BlockData} {vq : Nat} (hdok : B.dn.all (dnRowOKE s B vq) = true) (z : ℕ → ℤ)
    {c : ℕ} (hc : c ∈ anc) : outIE s B z c = 0 := by
  have hf : B.dn.find? (fun r => r.i == c) = none := by
    rw [List.find?_eq_none]
    intro rd hmem heq
    have hok := List.all_eq_true.mp hdok rd hmem
    unfold dnRowOKE at hok
    simp only [Bool.and_eq_true] at hok
    obtain ⟨⟨⟨⟨⟨⟨_, _⟩, hna⟩, _⟩, _⟩, _⟩, _⟩ := hok
    have h1 : rd.i = c := beq_iff_eq.mp heq
    rw [h1] at hna
    have hnc : anc.contains c = false := by
      cases h : anc.contains c
      · rfl
      · rw [h] at hna; exact absurd hna (by decide)
    exact absurd (List.contains_iff_mem.mpr hc) (by rw [hnc]; exact Bool.false_ne_true)
  unfold outIE
  rw [restOf_none hf]

/-- **one layer without heads at a MARK row in integer form with the shifts s**: the layer's output at the MARK row p is the
MARK row in integer form z' with the same shifts -/
theorem layer_intE (hK : K.Ok3 eps base 64 Tmax Pmax Ws Ns) (heps : eps = 1 / 1000000)
    {B : BlockData} {vq : Nat} {β : ℝ} {v : Fin 2560 → ℝ} {Kv : ℝ} {thr : Fin 2560 → B16}
    (hB : BlockOK Ws Ns (layerOf B vq 2560 32 8 64 9728) β v Kv thr)
    {s : ℕ → ℕ} (hs : ShiftOK s)
    (hdata : intLayerOKE s B vq = true) (hvanc : ∀ a ∈ anc, fld vq a % 32768 = 0) (grp : Fin 32 → Fin 8)
    {T : ℕ} (hT : T ≤ Tmax) (x : Fin T → Fin 2560 → B16)
    (hxall : ∀ j c, (x j c).fin ∧ |(x j c).val| ≤ (2:ℝ) ^ (56:ℤ))
    (p : Fin T) {z : Fin 2560 → ℤ} (hx : IntRowE (x p) z s)
    (hzv : ∀ c : Fin 2560, fld vq c.val % 32768 ≠ 0 → z c = 0)
    {z' : ℕ → ℤ} (hreg : RegimeE s B vq (zN z) z') :
    IntRowE (K.layer grp (layerOf B vq 2560 32 8 64 9728) x p) (fun c => z' c.val) s := by
  set A := layerOf B vq 2560 32 8 64 9728 with hA
  -- the data checks
  unfold intLayerOKE at hdata
  simp only [Bool.and_eq_true] at hdata
  obtain ⟨⟨⟨⟨⟨⟨hq, hk⟩, hv⟩, ho⟩, hgok⟩, hup⟩, hdok⟩ := hdata
  have hdok' : B.dn.all (dnRowOKE s B vq) = true := hdok
  have hun : B.u.all noVeto = true := List.all_eq_true.mpr fun r hr => by
    have h1 := List.all_eq_true.mp hup r hr
    unfold upOK at h1
    simp only [Bool.and_eq_true] at h1
    exact h1.1
  have hdnv : B.dn.all noVeto = true := List.all_eq_true.mpr fun r hr => by
    have h1 := List.all_eq_true.mp hdok' r hr
    unfold dnRowOKE at h1
    simp only [Bool.and_eq_true] at h1
    obtain ⟨⟨⟨⟨⟨⟨h2, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h1
    exact h2
  -- the attention part is 0, and the first residual addition keeps the row
  have hatt := attn_zero_empty (F := 9728) hK.toOk2 (by rw [heps]; norm_num) hB.dsz hB.msz hB.hsz hB.sq hB.sk hB.so grp B vq
    (List.isEmpty_iff.mp hq) (List.isEmpty_iff.mp hk) (List.isEmpty_iff.mp hv) (List.isEmpty_iff.mp ho)
    (fun f => (hB.qn f).1) (fun f => (hB.kn f).1) hT x hxall
  set y := K.res x (K.attnPart grp A x) with hy
  have hyv : ∀ c, (y p c).fin ∧ (y p c).val = (x p c).val := by
    intro c
    have hbd : |(x p c).val + (K.attnPart grp A x p c).val| ≤ (2:ℝ) ^ (120:ℤ) := by
      rw [(hatt p c).2, add_zero]
      calc |(x p c).val| ≤ (2:ℝ) ^ (56:ℤ) := (hxall p c).2
        _ ≤ (2:ℝ) ^ (120:ℤ) := by norm_num
    have hr : IsRound ((x p c).val + (K.attnPart grp A x p c).val) (y p c) :=
      hK.add_ok (fun i : Fin T × Fin 2560 => x i.1 i.2) (fun i => K.attnPart grp A x i.1 i.2) (p, c)
        (hxall p c).1 (hatt p c).1 hbd
    refine ⟨hr.fin, ?_⟩
    exact hr.exact (hxall p c).1 (by rw [(hatt p c).2, add_zero])
  have hyI : IntRowE (y p) z s := by
    refine ⟨fun c => (hyv c).1, fun c hc => by rw [(hyv c).2]; exact hx.at_anc c hc,
      fun c hc => by rw [(hyv c).2]; exact hx.at_code c hc, hx.small, ?_⟩
    have : restSq (y p) = restSq (x p) := by
      unfold restSq
      exact Finset.sum_congr rfl fun c _ => by rw [(hyv c).2]
    rw [this]; exact hx.budget
  -- the MLP part is the model's
  have hmlp := fun c => mlp_modelE hK heps hB.dsz hB.sg hB.sd hB.g hvanc hs hgok hun hup hdnv hdok' hB.dn y p hyI hzv hreg c
  -- the second residual addition
  have hout : ∀ c : Fin 2560, (K.layer grp A x p c).fin ∧
      (K.layer grp A x p c).val = (if c.val ∈ anc then 1 else (z' c.val : ℝ) * (2:ℝ) ^ (-14 - (s c.val : ℤ))) := by
    intro c
    have hsc := hs c.val
    obtain ⟨hmf, hmv⟩ := hmlp c
    have hsum : (y p c).val + (K.mlpPart A y p c).val =
        (if c.val ∈ anc then 1 else (z' c.val : ℝ) * (2:ℝ) ^ (-14 - (s c.val : ℤ))) := by
      rw [hmv]
      by_cases hc : c.val ∈ anc
      · rw [if_pos hc, outIE_anc hdok' _ hc, hyI.at_anc c hc]; simp
      · rw [if_neg hc, hyI.at_code c hc]
        have hst := hreg.step c.val c.isLt
        unfold stepIE at hst
        rw [zN_fin] at hst
        have hq : outIE s B (zN z) c.val = ((z' c.val : ℚ) - (z c : ℚ)) / 2 ^ (14 + s c.val) := by
          rw [hst]; field_simp; ring
        rw [hq, zpow_m14]; push_cast; rw [pow_add]; field_simp; ring
    have hbd : |(y p c).val + (K.mlpPart A y p c).val| ≤ (2:ℝ) ^ (120:ℤ) := by
      rw [hsum]
      split_ifs with hc
      · rw [abs_one]; norm_num
      · have hzR : |(z' c.val : ℝ)| ≤ 256 := by exact_mod_cast (hreg.small c.val c.isLt).1
        have hp : (0:ℝ) < (2:ℝ) ^ (-14 - (s c.val : ℤ)) := by positivity
        have h1 : (2:ℝ) ^ (-14 - (s c.val : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
        rw [abs_mul, abs_of_pos hp]
        calc |(z' c.val : ℝ)| * (2:ℝ) ^ (-14 - (s c.val : ℤ)) ≤ 256 * 1 := by gcongr
          _ ≤ (2:ℝ) ^ (120:ℤ) := by norm_num
    have hr : IsRound ((y p c).val + (K.mlpPart A y p c).val) (K.layer grp A x p c) :=
      hK.add_ok (fun i : Fin T × Fin 2560 => y i.1 i.2) (fun i => K.mlpPart A y i.1 i.2) (p, c) (hyI.fin c) hmf hbd
    refine ⟨hr.fin, ?_⟩
    by_cases hc : c.val ∈ anc
    · rw [if_pos hc]
      have h1 := hr.of_int 1 0 (by norm_num) (by norm_num) (by norm_num) (by rw [hsum, if_pos hc]; norm_num)
      rw [h1]; norm_num
    · rw [if_neg hc]
      exact hr.of_int (z' c.val) (-14 - (s c.val : ℤ)) (hreg.small c.val c.isLt).1 (by omega) (by omega)
        (by rw [hsum, if_neg hc])
  refine ⟨fun c => (hout c).1, fun c hc => by rw [(hout c).2, if_pos hc], fun c hc => by rw [(hout c).2, if_neg hc],
    fun c => (hreg.small c.val c.isLt).1, ?_⟩
  rw [restSq_intE (z' := z') (s := s) (fun c hc => by rw [(hout c).2, if_neg hc])]
  have hbR : ((sqIE s z' : ℚ) : ℝ) ≤ 9556302 := by exact_mod_cast hreg.budget
  calc ((sqIE s z' : ℚ) : ℝ) * (2:ℝ) ^ (-28:ℤ) ≤ 9556302 * (2:ℝ) ^ (-28:ℤ) := by gcongr
    _ ≤ 356 / 10000 := by norm_num

end TM.Look
