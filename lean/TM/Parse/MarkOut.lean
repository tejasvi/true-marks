/-
TM.Parse.MarkOut: the output of the MLP of a parse layer without heads at a MARK row in integer form is the integer model's
(`mlp_model`), and the layer leaves the MARK row in integer form z' (`layer_int`, P2 for layers 2-7).
-/
import TM.Parse.MarkHid

set_option maxRecDepth 100000

open scoped BigOperators
open B16 NetSem NetSem2

namespace TM.Parse

open Cert

variable {K : Kernel} {eps base : ℝ} {m0 Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}

/-- the hidden values of the integer model, in the regime: a whole number of size at most 256 for a unit whose up row reads an
anchor, a whole multiple of 2^-14 of size at most 2^-6 for a unit whose up row reads another column -/
theorem hidI_form {B : BlockData} {vq : Nat} {z : Fin 2560 → ℤ} (hsmall : ∀ c, |z c| ≤ 256) (hnohead : hcols B = [])
    (hup : B.u.all upOK = true)
    {fired : ℕ → Bool} {z' : ℕ → ℤ} (hreg : Regime B vq (zN z) fired z') (j : Nat) (hj : j < 9728) :
    (upNonAnc B j = false → ∃ n : ℤ, hidI B (zN z) fired j = n ∧ |n| ≤ 256) ∧
    (upNonAnc B j = true → ∃ w : ℤ, hidI B (zN z) fired j = w / 2 ^ 14 ∧ |w| ≤ 256) := by
  have hrh := readsHead_nil hnohead j
  have hzN : ∀ c, |zN z c| ≤ 256 := by
    intro c; unfold zN; split_ifs
    · exact hsmall _
    · norm_num
  unfold hidI upNonAnc upCol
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
      simp only [hrh, hnohead, List.contains_nil, Bool.false_eq_true, ite_false]
      by_cases hb : bu = 14848
      · subst hb
        simp only [valQ_14848]
        have hgr := hreg.gate j hj hrh
        refine ⟨fun hna => ?_, fun hna => ?_⟩
        · -- the up row reads an anchor: c0 ∈ anc, the hidden value G / 128
          have hca : c0 ∈ anc := by simpa using hna
          unfold xhatQ
          rw [if_pos hca]
          rcases hgr with h0 | hneg | ⟨n, hn1, hn2, hGn⟩
          · exact ⟨0, by rw [if_neg (by omega)]; simp, by norm_num⟩
          · exact ⟨0, by rw [if_neg (by omega)]; simp, by norm_num⟩
          · refine ⟨n, ?_, by rw [abs_le]; constructor <;> omega⟩
            rw [if_pos (by omega), hGn]; push_cast; ring
        · -- another column: the gate is 0, at most -128, or 128; the hidden value z_c0 2^-14
          have hca : c0 ∉ anc := by simpa using hna
          unfold xhatQ
          rw [if_neg hca]
          have hcopy := hreg.copy j hj hrh (by
            intro c0' hc0'
            unfold upCol at hc0'
            rw [hu] at hc0'
            cases hc0'
            exact hca)
          rcases hcopy with h0 | hneg | h128
          · exact ⟨0, by rw [if_neg (by omega)]; simp, by norm_num⟩
          · exact ⟨0, by rw [if_neg (by omega)]; simp, by norm_num⟩
          · refine ⟨zN z c0, ?_, hzN c0⟩
            rw [if_pos (by omega), h128]; push_cast; ring
      · exfalso
        simp only [Bool.and_eq_true, beq_iff_eq] at hok
        exact hb hok.2.1.1
    | [], hok => simp at hok
    | _ :: _ :: _, hok => simp at hok

/-- the data check of one down row in the integer model -/
def dnRowOK (B : BlockData) (vq : Nat) (r : RowSpec) : Bool :=
  r.vexp.isNone && decide (r.i < 2560) && !(anc.contains r.i) && fld vq r.i % 32768 == 0 &&
    decide ((r.rest.map (·.1)).Nodup) && r.rest.all (dnEntOK B) && decide (dnSize B r.rest ≤ 2 ^ 24)

/-- the product of a down entry with a hidden value of the model is a whole multiple of 2^-15, of size at most the entry's share
of the down row's size budget -/
theorem prod_dn {B : BlockData} {vq : Nat} {z : Fin 2560 → ℤ} (hsmall : ∀ c, |z c| ≤ 256) (hnohead : hcols B = [])
    (hup : B.u.all upOK = true) {fired : ℕ → Bool} {z' : ℕ → ℤ} (hreg : Regime B vq (zN z) fired z')
    {e : Nat × Nat} (he : dnEntOK B e = true) :
    ∃ q : ℤ, (valQ e.2 * hidI B (zN z) fired e.1 : ℚ) = q / 2 ^ 15 ∧
      (|q| : ℚ) ≤ |valQ e.2| * 2 ^ 15 * (if upNonAnc B e.1 then 1 / 64 else 256) := by
  unfold dnEntOK at he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at he
  obtain ⟨hj, hdiv⟩ := he
  have hf := hidI_form hsmall hnohead hup hreg e.1 hj
  by_cases hna : upNonAnc B e.1 = true
  · rw [if_pos hna] at hdiv
    rw [if_pos hna]
    simp only [beq_iff_eq] at hdiv
    obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hdiv
    obtain ⟨w, hw, hwb⟩ := hf.2 hna
    have hv : valQ e.2 = (q : ℚ) / 2 := by unfold valQ; rw [hq]; push_cast; ring
    refine ⟨q * w, ?_, ?_⟩
    · rw [hw, hv]; push_cast; ring
    · rw [hv]
      have hw' : (|(w : ℚ)|) ≤ 256 := by exact_mod_cast hwb
      push_cast
      rw [abs_mul, abs_div, abs_two]
      have hq0 : (0:ℚ) ≤ |(q : ℚ)| := abs_nonneg _
      nlinarith
  · have hna' : upNonAnc B e.1 = false := by simpa using hna
    rw [if_neg hna] at hdiv
    rw [if_neg hna]
    simp only [beq_iff_eq] at hdiv
    obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hdiv
    obtain ⟨n, hn, hnb⟩ := hf.1 hna'
    have hv : valQ e.2 = (q : ℚ) / 2 ^ 15 := by unfold valQ; rw [hq]; push_cast; ring
    refine ⟨q * n, ?_, ?_⟩
    · rw [hn, hv]; push_cast; ring
    · rw [hv]
      have hn' : (|(n : ℚ)|) ≤ 256 := by exact_mod_cast hnb
      push_cast
      rw [abs_mul, abs_div, abs_of_pos (by positivity : (0:ℚ) < 2 ^ 15)]
      have hq0 : (0:ℚ) ≤ |(q : ℚ)| := abs_nonneg _
      field_simp
      nlinarith

theorem valQ_cast (b : Nat) : ((valQ b : ℚ) : ℝ) = (bv b).val := by
  unfold valQ; rw [val_ivb]; push_cast
  ring

theorem valQ_zero : valQ 0 = 0 := by unfold valQ; rw [ivb_zero]; simp

/-- **the output of the MLP of a parse layer without heads is the integer model's**, in the regime -/
theorem mlp_model (hK : K.Ok3 eps base m0 Tmax Pmax Ws Ns) (heps : eps = 1 / 1000000) (hd : Sz2 Ns 2560)
    (hsg : Sh2 Ws (Fin 9728) (Fin 2560)) (hsd : Sh2 Ws (Fin 2560) (Fin 9728)) {B : BlockData} {vq : Nat}
    (hgf : ∀ (j : Fin 9728) (c : Fin 2560), ((layerOf B vq 2560 32 8 64 9728).g j c).fin)
    (hvanc : ∀ a ∈ anc, fld vq a % 32768 = 0) (hgok : B.g.all (fun r => gateRowOK vq r.rest) = true)
    (hun : B.u.all noVeto = true) (hup : B.u.all upOK = true) (hnohead : hcols B = [])
    (hdnv : B.dn.all noVeto = true) (hdok : B.dn.all (dnRowOK B vq) = true)
    (hdnf : ∀ (c : Fin 2560) (j : Fin 9728), ((layerOf B vq 2560 32 8 64 9728).dn c j).fin)
    {T : ℕ} (y : Fin T → Fin 2560 → B16) (p : Fin T) {z : Fin 2560 → ℤ} (hy : IntRow (y p) z)
    (hzv : ∀ c : Fin 2560, fld vq c.val % 32768 ≠ 0 → z c = 0)
    {fired : ℕ → Bool} {z' : ℕ → ℤ} (hreg : Regime B vq (zN z) fired z') (c : Fin 2560) :
    (K.mlpPart (layerOf B vq 2560 32 8 64 9728) y p c).fin ∧
      (K.mlpPart (layerOf B vq 2560 32 8 64 9728) y p c).val = ((outI B (zN z) fired c.val : ℚ) : ℝ) := by
  set A := layerOf B vq 2560 32 8 64 9728 with hA
  set h := K.hidden A (K.norm A.n2 y) with hhdef
  have hh : ∀ j, (h p j).fin ∧ (h p j).val = ((hidI B (zN z) fired j.val : ℚ) : ℝ) :=
    fun j => hid_model hK heps hd hsg hgf hvanc hgok hun hup hnohead y p hy hzv hreg j
  show (K.lin A.dn h p c).fin ∧ (K.lin A.dn h p c).val = _
  cases hf : B.dn.find? (fun r => r.i == c.val) with
  | none =>
    have hent : ∀ j : Fin 9728, A.dn c j = 0#16 := fun j => by
      show bentry B.dn vq c.val j.val = _; exact bentry_none hdnv hf j.val
    have h0 := lin_zero2 hK.toOk2 A.dn h p c hsd (fun j => by rw [hent j]; decide) (fun j => (hh j).1)
      (fun j => by rw [hent j, val_zero16, zero_mul])
    refine ⟨h0.1, ?_⟩
    rw [h0.2]
    unfold outI
    rw [restOf_none hf]
    simp
  | some rd =>
    have hok := List.all_eq_true.mp hdok rd (find_mem hf)
    unfold dnRowOK at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hnd⟩, hents⟩, hsz⟩ := hok
    have hent : ∀ j : Fin 9728, A.dn c j = bv (restAt rd.rest j.val) := fun j => by
      show bentry B.dn vq c.val j.val = _; exact bentry_found hdnv hf j.val
    have hlt : ∀ e ∈ rd.rest, e.1 < 9728 := by
      intro e he
      have := List.all_eq_true.mp hents e he
      unfold dnEntOK at this
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      exact this.1
    have hsmall : ∀ c, |z c| ≤ 256 := hy.small
    -- every product is a whole multiple of 2^-15
    have hq : ∀ j : Fin 9728, ∃ q : ℤ, (valQ (restAt rd.rest j.val) * hidI B (zN z) fired j.val : ℚ) = q / 2 ^ 15 ∧
        (|q| : ℚ) ≤ |valQ (restAt rd.rest j.val)| * 2 ^ 15 * (if upNonAnc B j.val then 1 / 64 else 256) := by
      intro j
      by_cases hm : ∃ e ∈ rd.rest, e.1 = j.val
      · obtain ⟨e, he, hej⟩ := hm
        have hre := restAt_eq_of_mem hnd he
        rw [← hej, hre]
        exact prod_dn hsmall hnohead hup hreg (List.all_eq_true.mp hents e he)
      · push Not at hm
        rw [restAt_eq_zero hm, valQ_zero]
        exact ⟨0, by simp, by simp⟩
    choose zd hzd using hq
    have hprod : ∀ j : Fin 9728, (A.dn c j).val * (h p j).val = (zd j : ℝ) * (2:ℝ) ^ (-15:ℤ) := by
      intro j
      rw [hent j, (hh j).2, ← valQ_cast, ← Rat.cast_mul, (hzd j).1]
      push_cast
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
        · -- a nonzero down entry: a whole multiple of 2^-15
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
          unfold dnEntOK at hde
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hde
          have hdiv : ivb e.2 % 2 ^ 118 = 0 := by
            split_ifs at hde with hna
            · simp only [beq_iff_eq] at hde
              obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hde.2
              rw [hq, show (2:ℤ) ^ 132 * q = 2 ^ 118 * (2 ^ 14 * q) by ring]
              exact Int.mul_emod_right _ _
            · simpa using hde.2
          obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hdiv
          rw [val_ivb, hq] at hd0 ⊢
          have hq0 : q ≠ 0 := by intro h'; apply hd0; rw [h']; simp
          have hq1 : (1:ℝ) ≤ |(q : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hq0
          have key : ((2 ^ 118 * q : ℤ) : ℝ) * (2:ℝ) ^ (-133:ℤ) = (q : ℝ) * (2:ℝ) ^ (-15:ℤ) := by
            have h2 : ((2 ^ 118 : ℤ) : ℝ) = (2:ℝ) ^ (118:ℤ) := by norm_num
            rw [Int.cast_mul, h2, mul_comm ((2:ℝ) ^ (118:ℤ)) _, mul_assoc, ← zpow_add₀ two_ne_zero]
            norm_num
          rw [key, abs_mul, abs_of_pos (by positivity : (0:ℝ) < (2:ℝ) ^ (-15:ℤ))]
          calc (2:ℝ) ^ (-126:ℤ) ≤ (2:ℝ) ^ (-15:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
            _ = 1 * (2:ℝ) ^ (-15:ℤ) := (one_mul _).symm
            _ ≤ |(q : ℝ)| * (2:ℝ) ^ (-15:ℤ) := mul_le_mul_of_nonneg_right hq1 (by positivity)
        · -- a nonzero hidden value: a whole number or a whole multiple of 2^-14
          rw [(hh j).2] at hh0 ⊢
          have hf := hidI_form hsmall hnohead hup hreg j.val j.isLt
          by_cases hna : upNonAnc B j.val = true
          · obtain ⟨w, hw, _⟩ := hf.2 hna
            rw [hw] at hh0 ⊢
            have hw0 : w ≠ 0 := by intro h'; apply hh0; rw [h']; simp
            have hw1 : (1:ℝ) ≤ |(w : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hw0
            push_cast
            rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 ^ 14), le_div_iff₀ (by positivity)]
            have : (2:ℝ) ^ (-126:ℤ) * 2 ^ 14 ≤ 1 := by
              rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]; exact zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
            linarith
          · obtain ⟨n, hn, _⟩ := hf.1 (by simpa using hna)
            rw [hn] at hh0 ⊢
            have hn0 : n ≠ 0 := by intro h'; apply hh0; rw [h']; simp
            have hn1 : (1:ℝ) ≤ |(n : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn0
            push_cast
            have : (2:ℝ) ^ (-126:ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
            linarith
    -- the size budget
    let Fb : ℕ → ℕ → ℚ := fun j b => |valQ b| * 2 ^ 15 * (if upNonAnc B j then 1 / 64 else 256)
    have hFb0 : ∀ j, Fb j 0 = 0 := fun j => by simp only [Fb, valQ_zero, abs_zero, zero_mul]
    have hsum_b := sum_restAt_gen (d := 9728) Fb hFb0 rd.rest hnd hlt
    have hzsum : (∑ j : Fin 9728, |zd j| : ℤ) ≤ 2 ^ 24 := by
      have h1 : ((∑ j : Fin 9728, |zd j| : ℤ) : ℚ) ≤ ∑ j : Fin 9728, Fb j.val (restAt rd.rest j.val) := by
        push_cast
        exact Finset.sum_le_sum fun j _ => (hzd j).2
      have h2 : ∑ j : Fin 9728, Fb j.val (restAt rd.rest j.val) = dnSize B rd.rest := by rw [hsum_b]; rfl
      have h3 : ((∑ j : Fin 9728, |zd j| : ℤ) : ℚ) ≤ 2 ^ 24 := by rw [h2] at h1; linarith
      exact_mod_cast h3
    have habs : ∑ j : Fin 9728, |(A.dn c j).val * (h p j).val| = ((∑ j : Fin 9728, |zd j| : ℤ) : ℝ) * (2:ℝ) ^ (-15:ℤ) := by
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hprod j, abs_mul, abs_of_pos (by positivity : (0:ℝ) < (2:ℝ) ^ (-15:ℤ))]
    have hzR : ((∑ j : Fin 9728, |zd j| : ℤ) : ℝ) ≤ 2 ^ 24 := by exact_mod_cast hzsum
    have hsize : ∑ j : Fin 9728, |(A.dn c j).val * (h p j).val| ≤ (2:ℝ) ^ (24:ℤ) * (2:ℝ) ^ (-15:ℤ) := by
      rw [habs]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [show (2:ℝ) ^ (24:ℤ) = 2 ^ 24 by norm_num]
      exact hzR
    have h120 : ∑ j : Fin 9728, |(A.dn c j).val * (h p j).val| ≤ (2:ℝ) ^ (120:ℤ) := by
      refine hsize.trans ?_
      rw [← zpow_add₀ two_ne_zero]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have hR := hK.lin_exact24 A.dn h p c hsd (fun j => hdnf c j)
      (fun j => (hh j).1) (-15) (by norm_num) hnrm (fun j => ⟨zd j, hprod j⟩) hsize h120
    -- the exact sum is the model's output
    have hsumQ : ∑ j : Fin 9728, (A.dn c j).val * (h p j).val = ((outI B (zN z) fired c.val : ℚ) : ℝ) := by
      let F : ℕ → ℕ → ℚ := fun j b => valQ b * hidI B (zN z) fired j
      have hF0 : ∀ j, F j 0 = 0 := fun j => by simp only [F, valQ_zero, zero_mul]
      have hs := sum_restAt_gen (d := 9728) F hF0 rd.rest hnd hlt
      have e1 : ∀ j : Fin 9728, (A.dn c j).val * (h p j).val = ((F j.val (restAt rd.rest j.val) : ℚ) : ℝ) := by
        intro j
        rw [hent j, (hh j).2, ← valQ_cast]
        simp only [F]
        push_cast
        ring
      rw [Finset.sum_congr rfl (fun j _ => e1 j), ← Rat.cast_sum, hs]
      unfold outI
      rw [restOf_found hf]
    -- the regime: the output is (z' - z) 2^-14, a bf16 number
    have hstep := hreg.step c.val c.isLt
    unfold stepI at hstep
    rw [zN_fin] at hstep
    have hsm := (hreg.small c.val c.isLt).2
    rw [zN_fin] at hsm
    have hout : ((outI B (zN z) fired c.val : ℚ) : ℝ) = ((z' c.val - z c : ℤ) : ℝ) * (2:ℝ) ^ (-14:ℤ) := by
      have hq : (outI B (zN z) fired c.val : ℚ) = ((z' c.val - z c : ℤ) : ℚ) / 2 ^ 14 := by
        rw [eq_div_iff (by positivity)]
        push_cast
        linarith
      rw [hq]
      push_cast
      ring
    obtain ⟨bo, hbo1, hbo2⟩ := B16.exists_val (z' c.val - z c) (-14) hsm (by norm_num) (by norm_num)
    rw [hsumQ] at hR
    refine ⟨hR.fin, ?_⟩
    rw [hR.exact hbo1 (by rw [hout, hbo2])]
    rw [hbo2, hout]

end TM.Parse
