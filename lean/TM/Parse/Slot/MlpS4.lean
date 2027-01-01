/-
TM.Parse.Slot.MlpS4: **the output of a slot layer's MLP at a MARK** (`mlp_modelT`): off the head columns the integer model's
outI (TM.Parse.MarkOut.mlp_model's argument; the down rows there use only units with the model's hidden values), on a head
column minus the copy (the single entry -1 of the column's feature erasure, whose hidden value is the copy).
-/
import TM.Parse.Slot.MlpS3

set_option maxRecDepth 100000

open scoped BigOperators
open B16 NetSem NetSem2

namespace TM.Parse.Slot

open Cert TM.Parse

variable {K : Kernel} {eps base : ℝ} {m0 Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}

theorem val_49024 : (bv 49024).val = -1 := by
  rw [M3.val_iv, show M3.iv 49024 = -(2 ^ 133) by decide]; norm_num [zpow_neg]

set_option maxHeartbeats 16000000 in
/-- **the output of a slot layer's MLP at a MARK**: outI off the head columns, minus the copy on them -/
theorem mlp_modelT (hK : K.Ok3 eps base m0 Tmax Pmax Ws Ns) (hsg : Sh2 Ws (Fin 9728) (Fin 2560))
    (hsd : Sh2 Ws (Fin 2560) (Fin 9728)) {B : BlockData} {vq : Nat} (hM : MlpData B vq) (hDn : DnData B vq)
    (hgf : ∀ (j : Fin 9728) (c : Fin 2560), ((layerOf B vq 2560 32 8 64 9728).g j c).fin)
    (hvanc : ∀ a ∈ anc, fld vq a % 32768 = 0)
    (hdnf : ∀ (c : Fin 2560) (j : Fin 9728), ((layerOf B vq 2560 32 8 64 9728).dn c j).fin)
    {T : ℕ} (b y1 : Fin T → Fin 2560 → B16) (p : Fin T) {z : Fin 2560 → ℤ} (hN : NRowS (hcols B) b y1 p z)
    (hzv : ∀ c : Fin 2560, fld vq c.val % 32768 ≠ 0 → z c = 0)
    {fired : ℕ → Bool} {z' : ℕ → ℤ} (hreg : Regime B vq (zN z) fired z')
    (hgate : ∀ j : Fin 9728, readsHead B j.val = true →
      (K.lin (layerOf B vq 2560 32 8 64 9728).g b p j).fin ∧
      ((K.lin (layerOf B vq 2560 32 8 64 9728).g b p j).val = 128 ∨
        (K.lin (layerOf B vq 2560 32 8 64 9728).g b p j).val ≤ -128) ∧
      ((K.lin (layerOf B vq 2560 32 8 64 9728).g b p j).val = 128 ↔ fired j.val = true))
    (c : Fin 2560) :
    (K.lin (layerOf B vq 2560 32 8 64 9728).dn (K.hidden (layerOf B vq 2560 32 8 64 9728) b) p c).fin ∧
    (c.val ∉ hcols B → (K.lin (layerOf B vq 2560 32 8 64 9728).dn (K.hidden (layerOf B vq 2560 32 8 64 9728) b) p c).val =
      ((outI B (zN z) fired c.val : ℚ) : ℝ)) ∧
    (c.val ∈ hcols B → (K.lin (layerOf B vq 2560 32 8 64 9728).dn (K.hidden (layerOf B vq 2560 32 8 64 9728) b) p c).val =
      -(y1 p c).val) := by
  set A := layerOf B vq 2560 32 8 64 9728 with hA
  set h := K.hidden A b with hhdef
  have hh := fun j => hid_modelT hK hsg hM hgf hvanc b y1 p hN hzv hreg hgate j
  cases hf : B.dn.find? (fun r => r.i == c.val) with
  | none =>
    have hent : ∀ j : Fin 9728, A.dn c j = 0#16 := fun j => by
      show bentry B.dn vq c.val j.val = _; exact bentry_none hDn.dnv hf j.val
    have h0 := lin_zero2 hK.toOk2 A.dn h p c hsd (fun j => by rw [hent j]; decide) (fun j => (hh j).1)
      (fun j => by rw [hent j, val_zero16, zero_mul])
    have hnc : c.val ∉ hcols B := by
      intro hc
      have := List.all_eq_true.mp hDn.all c.val hc
      rw [hf] at this; exact absurd this (by decide)
    refine ⟨h0.1, fun _ => ?_, fun hc => absurd hc hnc⟩
    rw [h0.2]
    unfold outI
    rw [restOf_none hf]
    simp
  | some rd =>
    have hrdm := find_mem hf
    have hrdi : rd.i = c.val := find_i hf
    have hent : ∀ j : Fin 9728, A.dn c j = bv (restAt rd.rest j.val) := fun j => by
      show bentry B.dn vq c.val j.val = _; exact bentry_found hDn.dnv hf j.val
    by_cases hch : c.val ∈ hcols B
    · -- a head column: the single entry -1 of the column's feature erasure
      have hcc : (hcols B).contains rd.i = true := by rw [hrdi]; exact List.contains_iff_mem.mpr hch
      obtain ⟨jc, hrr, hjc, hupc⟩ := dnOn_shape hDn hrdm hcc
      rw [hrdi] at hupc
      set jF : Fin 9728 := ⟨jc, hjc⟩ with hjF
      have hhj : (h p jF).val = (y1 p c).val := (hh jF).2.2 c hupc hch
      have hent' : ∀ j : Fin 9728, A.dn c j = bv (if jc = j.val then 49024 else 0) := by
        intro j; rw [hent j, hrr]; simp only [restAt]
      have hwf : ∀ j, (A.dn c j).fin := fun j => by rw [hent' j]; split_ifs <;> decide
      have hz : ∀ j, j ≠ jF → (A.dn c j).val * (h p j).val = 0 := by
        intro j hj
        rw [hent' j, if_neg (fun e => hj (Fin.ext e.symm)), bv_zero, val_zero16, zero_mul]
      have h1 : (A.dn c jF).val = -1 := by rw [hent' jF, if_pos rfl]; exact val_49024
      obtain ⟨hyf, hyv⟩ := hN.cpy c hch
      rcases hyv with h0 | ⟨hlo, hhi⟩
      · have hall : ∀ j, (A.dn c j).val * (h p j).val = 0 := by
          intro j
          by_cases hj : j = jF
          · rw [hj, hhj, h0, mul_zero]
          · exact hz j hj
        obtain ⟨r1, r2⟩ := lin_zero2 hK.toOk2 A.dn h p c hsd hwf (fun j => (hh j).1) hall
        exact ⟨r1, fun hn => absurd hch hn, fun _ => by rw [r2, h0, neg_zero]⟩
      · obtain ⟨w, hwfin, hwex, hwv⟩ := exists_neg (y1 p c) hyf
        have hex : 8 ≤ w.ex := by
          rw [hwex]; exact ex_ge_of (by norm_num) (le_trans (by norm_num [zpow_neg]) hlo)
        have hbig : ∑ j, |(A.dn c j).val * (h p j).val| ≤ (2:ℝ) ^ (120:ℤ) := by
          rw [Finset.sum_eq_single jF (fun j _ hj => by rw [hz j hj, abs_zero]) (fun hn => absurd (Finset.mem_univ _) hn),
            h1, hhj, neg_one_mul, abs_neg]
          exact hhi.trans (by norm_num [zpow_neg])
        have hN1 : Nrm (A.dn c jF) := by
          unfold Nrm; right; rw [h1]; norm_num [zpow_neg]
        have hN2 : Nrm (h p jF) := by
          unfold Nrm; right; rw [hhj]; exact le_trans (by norm_num [zpow_neg]) hlo
        obtain ⟨r1, r2⟩ := M3.lin_one hK.toOk2 A.dn h p c hsd hwf (fun j => (hh j).1) hbig jF hz w hwfin hex
          (by rw [h1, hhj, hwv]; ring) ⟨hN1, hN2⟩
        exact ⟨r1, fun hn => absurd hch hn, fun _ => by rw [r2, hwv]⟩
    · -- off the head columns: the integer model (TM.Parse.MarkOut.mlp_model)
      have hoff := List.all_eq_true.mp hDn.off rd hrdm
      have hcc : (hcols B).contains rd.i = false := by
        rw [hrdi]; cases h' : (hcols B).contains c.val with
        | false => rfl
        | true => exact absurd (List.contains_iff_mem.mp h') hch
      rw [hcc, Bool.false_or, Bool.and_eq_true] at hoff
      obtain ⟨hok0, hnoE⟩ := hoff
      have hhv : ∀ j : Fin 9728, restAt rd.rest j.val ≠ 0 → (h p j).val = ((hidI B (zN z) fired j.val : ℚ) : ℝ) := by
        intro j hj
        have hm : ∃ e ∈ rd.rest, e.1 = j.val := by
          by_contra hm
          push Not at hm
          exact hj (restAt_eq_zero hm)
        obtain ⟨e, he, hej⟩ := hm
        have h1 := List.all_eq_true.mp hnoE e he
        rw [hej] at h1
        exact (hh j).2.1 (by simpa using h1)
      have hok := hok0
      unfold dnRowOK at hok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hnd⟩, hents⟩, hsz⟩ := hok
      have hlt : ∀ e ∈ rd.rest, e.1 < 9728 := by
        intro e he
        have := List.all_eq_true.mp hents e he
        unfold dnEntOK at this
        simp only [Bool.and_eq_true, decide_eq_true_eq] at this
        exact this.1
      have hsmall : ∀ c, |z c| ≤ 256 := hN.small
      have hq : ∀ j : Fin 9728, ∃ q : ℤ, (valQ (restAt rd.rest j.val) * hidI B (zN z) fired j.val : ℚ) = q / 2 ^ 15 ∧
          (|q| : ℚ) ≤ |valQ (restAt rd.rest j.val)| * 2 ^ 15 * (if upNonAnc B j.val then 1 / 64 else 256) := by
        intro j
        by_cases hm : ∃ e ∈ rd.rest, e.1 = j.val
        · obtain ⟨e, he, hej⟩ := hm
          have hre := restAt_eq_of_mem hnd he
          rw [← hej, hre]
          exact prod_dnT hM hsmall hreg (List.all_eq_true.mp hents e he)
        · push Not at hm
          rw [restAt_eq_zero hm, valQ_zero]
          exact ⟨0, by simp, by simp⟩
      choose zd hzd using hq
      have hzd0 : ∀ j : Fin 9728, restAt rd.rest j.val = 0 → zd j = 0 := by
        intro j hj
        have e := (hzd j).1
        rw [hj, valQ_zero, zero_mul] at e
        have : ((zd j : ℤ) : ℚ) = 0 := by
          have h2 : ((zd j : ℤ) : ℚ) / 2 ^ 15 = 0 := e.symm
          rcases div_eq_zero_iff.mp h2 with h3 | h3
          · exact h3
          · norm_num at h3
        exact_mod_cast this
      have hprod : ∀ j : Fin 9728, (A.dn c j).val * (h p j).val = (zd j : ℝ) * (2:ℝ) ^ (-15:ℤ) := by
        intro j
        by_cases h0 : restAt rd.rest j.val = 0
        · rw [hent j, h0, bv_zero, val_zero16, zero_mul, hzd0 j h0]; simp
        · rw [hent j, hhv j h0, ← valQ_cast, ← Rat.cast_mul, (hzd j).1]
          push_cast
          ring
      have hnrm : ∀ j : Fin 9728, (A.dn c j).val * (h p j).val = 0 ∨ (Nrm (A.dn c j) ∧ Nrm (h p j)) := by
        intro j
        by_cases h0 : (A.dn c j).val * (h p j).val = 0
        · exact Or.inl h0
        · right
          have hd0 : (A.dn c j).val ≠ 0 := fun h' => h0 (by rw [h', zero_mul])
          have hh0 : (h p j).val ≠ 0 := fun h' => h0 (by rw [h', mul_zero])
          have hr0 : restAt rd.rest j.val ≠ 0 := by
            intro h'; apply hd0; rw [hent j, h', bv_zero, val_zero16]
          refine ⟨Or.inr ?_, Or.inr ?_⟩
          · rw [hent j] at hd0 ⊢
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
          · rw [hhv j hr0] at hh0 ⊢
            have hf := hidI_formT hM hsmall hreg j.val j.isLt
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
      have habs : ∑ j : Fin 9728, |(A.dn c j).val * (h p j).val| =
          ((∑ j : Fin 9728, |zd j| : ℤ) : ℝ) * (2:ℝ) ^ (-15:ℤ) := by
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
      have hsumQ : ∑ j : Fin 9728, (A.dn c j).val * (h p j).val = ((outI B (zN z) fired c.val : ℚ) : ℝ) := by
        let F : ℕ → ℕ → ℚ := fun j b => valQ b * hidI B (zN z) fired j
        have hF0 : ∀ j, F j 0 = 0 := fun j => by simp only [F, valQ_zero, zero_mul]
        have hs := sum_restAt_gen (d := 9728) F hF0 rd.rest hnd hlt
        have e1 : ∀ j : Fin 9728, (A.dn c j).val * (h p j).val = ((F j.val (restAt rd.rest j.val) : ℚ) : ℝ) := by
          intro j
          by_cases h0 : restAt rd.rest j.val = 0
          · rw [hent j, h0, bv_zero, val_zero16, zero_mul]
            simp only [F, valQ_zero, zero_mul, Rat.cast_zero]
          · rw [hent j, hhv j h0, ← valQ_cast]
            simp only [F]
            push_cast
            ring
        rw [Finset.sum_congr rfl (fun j _ => e1 j), ← Rat.cast_sum, hs]
        unfold outI
        rw [restOf_found hf]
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
      refine ⟨hR.fin, fun _ => ?_, fun hc => absurd hc hch⟩
      rw [hR.exact hbo1 (by rw [hout, hbo2])]
      rw [hbo2, hout]

end TM.Parse.Slot

#print axioms TM.Parse.Slot.mlp_modelT
