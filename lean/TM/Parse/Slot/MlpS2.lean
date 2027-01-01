/-
TM.Parse.Slot.MlpS2: **the hidden values of a slot layer's MLP at a MARK** (`hid_modelT`), from the normalised row NRowS and the
gate facts of the units that read a head (the name units):
* a name unit: 1 when it fires, 0 otherwise (its up row is 2^-11 at anchor 1, its gate 128 or at most -128);
* a feature erasure (up row 2^-11 at a head column c0, gate row 8 at anchor 1): the copy y1 at c0;
* every other unit: the integer model's value hidI (TM.Parse.MarkHid's argument, with gate_intT and up_singleT).
`MlpData` collects the data checks (kernel checks on the layer's rows).
-/
import TM.Parse.Mlp1
import TM.Parse.Slot.MlpS1
import TM.Parse.Slot.Copy

set_option maxRecDepth 100000

open scoped BigOperators
open B16 NetSem NetSem2

namespace TM.Parse.Slot

open Cert TM.Parse

variable {K : Kernel} {eps base : ℝ} {m0 Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}

/-- the unit's up row reads a head column -/
def upHc (B : BlockData) (j : Nat) : Bool :=
  match upCol B j with
  | some c0 => (hcols B).contains c0
  | none => false

/-- **the data checks of a slot layer's MLP** -/
structure MlpData (B : BlockData) (vq : Nat) : Prop where
  gok : B.g.all (fun r => r.rest.any (fun e => (hcols B).contains e.1) || gateRowOK vq r.rest) = true
  un : B.u.all noVeto = true
  up : B.u.all upOK = true
  nameUp : B.g.all (fun r => !(r.rest.any (fun e => (hcols B).contains e.1)) || restOf B.u r.i == some [(1, 14848)]) = true
  eraseG : B.u.all (fun r => match r.rest with
      | [(c0, _)] => !((hcols B).contains c0) || restOf B.g r.i == some [(1, 16640)]
      | _ => true) = true
  gnd : (B.g.map (·.i)).Nodup
  hcv : ∀ c ∈ hcols B, fld vq c % 32768 = 0
  hca : ∀ c ∈ hcols B, c ∉ anc

theorem readsHead_of {B : BlockData} {j : Nat} {r : RowSpec} (hf : B.g.find? (fun r => r.i == j) = some r) :
    readsHead B j = r.rest.any (fun e => (hcols B).contains e.1) := by
  unfold readsHead; rw [restOf_found hf]

theorem gateZ_erase (z : ℕ → ℤ) : gateZ [(1, 16640)] z = 128 := by
  unfold gateZ coefAt
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [if_pos (by decide), if_pos (by decide), show ivb 16640 = 2 ^ 136 by decide]
  norm_num

theorem gateRowOK_erase (vq : Nat) (hv : fld vq 1 % 32768 = 0) : gateRowOK vq [(1, 16640)] = true := by
  unfold gateRowOK
  have e : (fld vq 1 % 32768 == 0) = true := by simp [hv]
  simp only [List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true, e]
  decide

set_option maxHeartbeats 8000000 in
/-- **the hidden values of a slot layer's MLP at a MARK** -/
theorem hid_modelT (hK : K.Ok3 eps base m0 Tmax Pmax Ws Ns) (hsg : Sh2 Ws (Fin 9728) (Fin 2560)) {B : BlockData} {vq : Nat}
    (hM : MlpData B vq) (hgf : ∀ (j : Fin 9728) (c : Fin 2560), ((layerOf B vq 2560 32 8 64 9728).g j c).fin)
    (hvanc : ∀ a ∈ anc, fld vq a % 32768 = 0)
    {T : ℕ} (b y1 : Fin T → Fin 2560 → B16) (p : Fin T) {z : Fin 2560 → ℤ} (hN : NRowS (hcols B) b y1 p z)
    (hzv : ∀ c : Fin 2560, fld vq c.val % 32768 ≠ 0 → z c = 0)
    {fired : ℕ → Bool} {z' : ℕ → ℤ} (hreg : Regime B vq (zN z) fired z')
    (hgate : ∀ j : Fin 9728, readsHead B j.val = true →
      (K.lin (layerOf B vq 2560 32 8 64 9728).g b p j).fin ∧
      ((K.lin (layerOf B vq 2560 32 8 64 9728).g b p j).val = 128 ∨
        (K.lin (layerOf B vq 2560 32 8 64 9728).g b p j).val ≤ -128) ∧
      ((K.lin (layerOf B vq 2560 32 8 64 9728).g b p j).val = 128 ↔ fired j.val = true))
    (j : Fin 9728) :
    (K.hidden (layerOf B vq 2560 32 8 64 9728) b p j).fin ∧
    (upHc B j.val = false → (K.hidden (layerOf B vq 2560 32 8 64 9728) b p j).val = ((hidI B (zN z) fired j.val : ℚ) : ℝ)) ∧
    (∀ c0 : Fin 2560, upCol B j.val = some c0.val → c0.val ∈ hcols B →
      (K.hidden (layerOf B vq 2560 32 8 64 9728) b p j).val = (y1 p c0).val) := by
  set A := layerOf B vq 2560 32 8 64 9728 with hA
  -- the gate of a unit whose gate row avoids the head columns rounds gateI
  have hGT : ∀ j' : Fin 9728, readsHead B j'.val = false → IsRound ((gateI B (zN z) j'.val : ℤ) : ℝ) (K.lin A.g b p j') := by
    intro j' hrh
    cases hfg : B.g.find? (fun r => r.i == j'.val) with
    | none =>
      have h := gate_none (vq := vq) hK hsg b p hN.fin j' hfg
      unfold gateI; rw [restOf_none hfg]; exact h
    | some rg =>
      have hok := List.all_eq_true.mp hM.gok rg (find_mem hfg)
      rw [readsHead_of hfg] at hrh
      rw [hrh, Bool.false_or] at hok
      have havoid : ∀ e ∈ rg.rest, e.1 ∉ hcols B := by
        intro e he hce
        have : rg.rest.any (fun e => (hcols B).contains e.1) = true :=
          List.any_eq_true.mpr ⟨e, he, List.contains_iff_mem.mpr hce⟩
        rw [this] at hrh; exact absurd hrh (by decide)
      have h := gate_intT hK hsg hgf hvanc hM.hcv b y1 p hN hzv j' hfg hok havoid
      unfold gateI; rw [restOf_found hfg]; exact h
  cases hfu : B.u.find? (fun r => r.i == j.val) with
  | none =>
    have hent : ∀ c : Fin 2560, A.u j c = 0#16 := by
      intro c; show bentry B.u vq j.val c.val = _; exact bentry_none hM.un hfu c.val
    have hu := lin_zero2 hK.toOk2 A.u b p j hsg (fun c => by rw [hent c]; decide) hN.fin
      (fun c => by rw [hent c, val_zero16, zero_mul])
    have hgfin : (K.lin A.g b p j).fin := by
      by_cases hrh : readsHead B j.val = true
      · exact (hgate j hrh).1
      · exact (hGT j (by simpa using hrh)).fin
    have hs := hK.silu_bd (fun i : Fin T × Fin 9728 => K.lin A.g b i.1 i.2) (p, j) hgfin
    have hm := hK.mul_ok (K.silu (fun i : Fin T × Fin 9728 => K.lin A.g b i.1 i.2))
      (fun i : Fin T × Fin 9728 => K.lin A.u b i.1 i.2) (p, j) hs.1 hu.1 (by
        show |(K.silu (fun i : Fin T × Fin 9728 => K.lin A.g b i.1 i.2) (p, j)).val * (K.lin A.u b p j).val| ≤ _
        rw [hu.2, mul_zero, abs_zero]; positivity)
    have hm' : IsRound ((K.silu (fun i : Fin T × Fin 9728 => K.lin A.g b i.1 i.2) (p, j)).val * (K.lin A.u b p j).val)
        (K.hidden A b p j) := hm
    rw [hu.2, mul_zero] at hm'
    have hupc : upCol B j.val = none := by unfold upCol; rw [restOf_none hfu]
    refine ⟨hm'.fin, fun _ => ?_, fun c0 hc0 => by rw [hupc] at hc0; exact absurd hc0 (by simp)⟩
    rw [hm'.zero]
    have : hidI B (zN z) fired j.val = 0 := by unfold hidI; rw [restOf_none hfu]
    rw [this]; simp
  | some ru =>
    have hok := List.all_eq_true.mp hM.up ru (find_mem hfu)
    unfold upOK at hok
    simp only [Bool.and_eq_true] at hok
    obtain ⟨_, hok2⟩ := hok
    have her := List.all_eq_true.mp hM.eraseG ru (find_mem hfu)
    match hr : ru.rest, hok2, her with
    | [(c0, bu)], hok2, her =>
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true',
        List.contains_iff_mem] at hok2
      obtain ⟨⟨hbu, hc0⟩, hc01⟩ := hok2
      subst hbu
      have hru : restOf B.u j.val = some [(c0, 14848)] := by rw [restOf_found hfu, hr]
      have hupc : upCol B j.val = some c0 := by unfold upCol; rw [hru]; rfl
      by_cases hch : c0 ∈ hcols B
      · -- a feature erasure: gate 128, hidden value the copy
        have hrg : restOf B.g j.val = some [(1, 16640)] := by
          have hcc : (hcols B).contains c0 = true := List.contains_iff_mem.mpr hch
          simp only [hcc, Bool.not_true, Bool.false_or, beq_iff_eq] at her
          rw [find_i hfu] at her
          exact her
        obtain ⟨rg, hfg⟩ := restOf_isSome (by rw [hrg]; rfl)
        have hrgr : rg.rest = [(1, 16640)] := by
          have := restOf_found hfg; rw [hrg] at this; exact (Option.some.inj this).symm
        have hok' : gateRowOK vq rg.rest = true := by rw [hrgr]; exact gateRowOK_erase vq (hvanc 1 (by decide))
        have havoid : ∀ e ∈ rg.rest, e.1 ∉ hcols B := by
          rw [hrgr]; intro e he; simp only [List.mem_singleton] at he; subst he
          exact fun h1 => hM.hca 1 h1 (by decide)
        have hG := gate_intT hK hsg hgf hvanc hM.hcv b y1 p hN hzv j hfg hok' havoid
        rw [hrgr, gateZ_erase] at hG
        have hG' : IsRound ((128 * 1 : ℤ) : ℝ) (K.lin A.g b p j) := by simpa using hG
        -- the up value
        set c0f : Fin 2560 := ⟨c0, hc0⟩ with hc0f
        obtain ⟨hyf, hyv⟩ := hN.cpy c0f hch
        have hbv := hN.on c0f hch
        have hex : (b p c0f).val = 0 ∨ (19 ≤ (b p c0f).ex ∧ (b p c0f).ex ≤ 200) := by
          rcases hyv with h0 | ⟨hlo, hhi⟩
          · left; rw [hbv, h0, mul_zero]
          · right
            have hb1 : (2:ℝ) ^ (-96:ℤ) ≤ |(b p c0f).val| := by
              rw [hbv, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 16)]
              calc (2:ℝ) ^ (-96:ℤ) = 16 * (2:ℝ) ^ (-100:ℤ) := by norm_num [zpow_neg]
                _ ≤ 16 * |(y1 p c0f).val| := by gcongr
            have hb2 : |(b p c0f).val| ≤ (2:ℝ) ^ (-26:ℤ) := by
              rw [hbv, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 16)]
              calc 16 * |(y1 p c0f).val| ≤ 16 * (2:ℝ) ^ (-30:ℤ) := by gcongr
                _ = (2:ℝ) ^ (-26:ℤ) := by norm_num [zpow_neg]
            refine ⟨ex_ge_of (by norm_num) (le_trans (by norm_num [zpow_neg]) hb1), ?_⟩
            have hex1 : 1 ≤ (b p c0f).ex := ex_ge_of (by norm_num) (le_trans (by norm_num [zpow_neg]) hb1)
            exact le_trans (ex_le_of (k := 101) hex1 (le_trans hb2 (by norm_num [zpow_neg]))) (by norm_num)
        have hup := up_any (vq := vq) hK hsg hM.un b p hN.fin j hfu c0f hr hex
        have huv : (K.lin A.u b p j).val = (2:ℝ) ^ (-7:ℤ) * (y1 p c0f).val := by
          rw [hup.2, hbv, ← mul_assoc, show (16:ℝ) = (2:ℝ) ^ (4:ℤ) by norm_num, ← zpow_add₀ two_ne_zero]; norm_num
        have hys : |(y1 p c0f).val| ≤ 1 := by
          rcases hyv with h0 | ⟨-, hhi⟩
          · rw [h0, abs_zero]; norm_num
          · exact hhi.trans (by norm_num [zpow_neg])
        have h := hidden_of hK b p j (n := 1) (by norm_num) (by norm_num) hG' hup.1 huv hyf
          (by rw [show (2:ℝ) ^ (-7:ℤ) = 1 / 128 by norm_num]; ring)
          (by
            rw [show (2:ℝ) ^ (-7:ℤ) = 1 / 128 by norm_num]
            have e : (128:ℝ) * ((1:ℤ):ℝ) * (1 / 128 * (y1 p c0f).val) = (y1 p c0f).val := by push_cast; ring
            rw [e]; linarith [show (1:ℝ) ≤ 2 ^ 100 by norm_num])
        have hhc : upHc B j.val = true := by unfold upHc; rw [hupc]; exact List.contains_iff_mem.mpr hch
        refine ⟨h.1, fun hf => by rw [hhc] at hf; exact absurd hf (by decide), fun c0' hc0' _ => ?_⟩
        rw [hupc] at hc0'
        have e : c0' = c0f := Fin.ext (by simpa using hc0'.symm)
        rw [e]; exact h.2
      · have hhc : upHc B j.val = false := by
          unfold upHc; rw [hupc]; simpa using hch
        have hno : ∀ c0' : Fin 2560, upCol B j.val = some c0'.val → c0'.val ∈ hcols B → False := by
          intro c0' hc0' hch'
          rw [hupc] at hc0'
          have : c0 = c0'.val := by simpa using hc0'
          rw [this] at hch; exact hch hch'
        by_cases hrh : readsHead B j.val = true
        · -- a name unit: up 2^-7 at anchor 1, hidden value 1 or 0
          obtain ⟨rg, hfg⟩ := restOf_isSome (by
            unfold readsHead at hrh
            cases h : restOf B.g j.val with
            | none => rw [h] at hrh; simp at hrh
            | some _ => rfl)
          have hnu := List.all_eq_true.mp hM.nameUp rg (find_mem hfg)
          rw [← readsHead_of hfg, find_i hfg, hrh] at hnu
          simp only [Bool.not_true, Bool.false_or, beq_iff_eq] at hnu
          rw [hru] at hnu
          simp only [Option.some.injEq, List.cons.injEq, Prod.mk.injEq, and_true] at hnu
          subst hnu
          have h1n : (1:ℕ) ∉ hcols B := hch
          have hup := up_singleT (vq := vq) hK hsg hM.un b y1 p z hN j hfu ⟨1, by norm_num⟩ h1n hr
          have hb1 : (b p ⟨1, by norm_num⟩).val = 16 := by rw [hN.off _ h1n, if_pos (by decide)]
          have huv : (K.lin A.u b p j).val = (2:ℝ) ^ (-7:ℤ) := by
            rw [hup.2, hb1, show (16:ℝ) = (2:ℝ) ^ (4:ℤ) by norm_num, ← zpow_add₀ two_ne_zero]; norm_num
          obtain ⟨hgf', hg2, hg3⟩ := hgate j hrh
          have hhid : hidI B (zN z) fired j.val = if fired j.val then 1 else 0 := by
            unfold hidI; rw [hru]; simp only [hrh, ite_true]
          rw [hhid]
          by_cases hfd : fired j.val = true
          · have hg128 : (K.lin A.g b p j).val = 128 := hg3.mpr hfd
            have hG' : IsRound ((128 * 1 : ℤ) : ℝ) (K.lin A.g b p j) := isRound_of_eq hgf' (by rw [hg128]; norm_num)
            have h := hidden_of hK b p j (n := 1) (by norm_num) (by norm_num) hG' hup.1 huv bv_one.1
              (by rw [bv_one.2, show (2:ℝ) ^ (-7:ℤ) = 1 / 128 by norm_num]; norm_num)
              (by rw [show (2:ℝ) ^ (-7:ℤ) = 1 / 128 by norm_num]; norm_num)
            refine ⟨h.1, fun _ => ?_, fun c0' hc0' hch' => absurd (hno c0' hc0' hch') id⟩
            rw [h.2, bv_one.2, if_pos hfd]; simp
          · have hneg : (K.lin A.g b p j).val ≤ -128 := by
              rcases hg2 with h | h
              · exact absurd (hg3.mp h) hfd
              · exact h
            have hs := hK.silu_neg (fun i : Fin T × Fin 9728 => K.lin A.g b i.1 i.2) (p, j) hgf' hneg
            have hm := hK.mul_ok (K.silu (fun i : Fin T × Fin 9728 => K.lin A.g b i.1 i.2))
              (fun i : Fin T × Fin 9728 => K.lin A.u b i.1 i.2) (p, j) hs.1 hup.1 (by
                show |(K.silu (fun i : Fin T × Fin 9728 => K.lin A.g b i.1 i.2) (p, j)).val * (K.lin A.u b p j).val| ≤ _
                rw [hs.2, zero_mul, abs_zero]; positivity)
            have hm' : IsRound ((K.silu (fun i : Fin T × Fin 9728 => K.lin A.g b i.1 i.2) (p, j)).val *
                (K.lin A.u b p j).val) (K.hidden A b p j) := hm
            rw [hs.2, zero_mul] at hm'
            refine ⟨hm'.fin, fun _ => ?_, fun c0' hc0' hch' => absurd (hno c0' hc0' hch') id⟩
            rw [hm'.zero, if_neg hfd]; simp
        · -- every other unit: the integer model (TM.Parse.MarkHid)
          have hrh' : readsHead B j.val = false := by simpa using hrh
          have hG := hGT j hrh'
          set G := gateI B (zN z) j.val with hGdef
          have hhid : hidI B (zN z) fired j.val =
              if 128 ≤ G then (G : ℚ) * (valQ 14848 * xhatQ (zN z) c0) else 0 := by
            unfold hidI
            rw [hru]
            have hcc : (hcols B).contains c0 = false := by simpa using hch
            simp only [hrh', hcc, Bool.false_eq_true, ite_false]
            rfl
          have hup := up_singleT (vq := vq) hK hsg hM.un b y1 p z hN j hfu ⟨c0, hc0⟩ hch hr
          have hgr := hreg.gate j.val j.isLt hrh'
          rw [← hGdef] at hgr
          suffices hmain : (K.hidden A b p j).fin ∧ (K.hidden A b p j).val = ((hidI B (zN z) fired j.val : ℚ) : ℝ) from
            ⟨hmain.1, fun _ => hmain.2, fun c0' hc0' hch' => absurd (hno c0' hc0' hch') id⟩
          rw [hhid]
          rcases hgr with h0 | hneg | ⟨n, hn1, hn2, hGn⟩
          · have h := hidden_zero_of hK b p j hG (Or.inl h0) hup.1
            refine ⟨h.1, ?_⟩
            rw [h.2, if_neg (by omega)]; simp
          · have h := hidden_zero_of hK b p j hG (Or.inr hneg) hup.1
            refine ⟨h.1, ?_⟩
            rw [h.2, if_neg (by omega)]; simp
          · rw [if_pos (by omega), valQ_14848, hGn]
            rw [hGn] at hG
            by_cases hca : c0 ∈ anc
            · have hbc : (b p ⟨c0, hc0⟩).val = 16 := by rw [hN.off _ hch, if_pos hca]
              have huv : (K.lin A.u b p j).val = (2:ℝ) ^ (-7:ℤ) := by
                rw [hup.2, hbc, show (16:ℝ) = (2:ℝ) ^ (4:ℤ) by norm_num, ← zpow_add₀ two_ne_zero]; norm_num
              obtain ⟨hbn, hbn1, hbn2⟩ := B16.exists_val n 0 (by rw [abs_le]; constructor <;> omega) (by norm_num) (by norm_num)
              have h := hidden_of hK b p j hn1 hn2 hG hup.1 huv hbn1 (by
                rw [hbn2, show (2:ℝ) ^ (-7:ℤ) = 1 / 128 by norm_num]; push_cast; ring) (by
                rw [show (2:ℝ) ^ (-7:ℤ) = 1 / 128 by norm_num]
                have : |(n:ℝ)| ≤ 256 := by exact_mod_cast (show |n| ≤ 256 by rw [abs_le]; constructor <;> omega)
                have e : (128:ℝ) * n * (1 / 128) = n := by ring
                rw [e]; linarith [show (256:ℝ) ≤ 2 ^ 100 by norm_num])
              refine ⟨h.1, ?_⟩
              rw [h.2, hbn2]
              unfold xhatQ
              rw [if_pos hca]
              push_cast; ring
            · have hcopy := hreg.copy j.val j.isLt hrh' (by
                intro c0' hc0'
                rw [hupc] at hc0'
                cases hc0'
                exact hca)
              have hn : n = 1 := by
                rw [← hGdef, hGn] at hcopy
                rcases hcopy with h | h | h <;> omega
              subst hn
              have hbc : (b p ⟨c0, hc0⟩).val = (z ⟨c0, hc0⟩ : ℝ) * (2:ℝ) ^ (-10:ℤ) := by rw [hN.off _ hch, if_neg hca]
              have huv : (K.lin A.u b p j).val = (z ⟨c0, hc0⟩ : ℝ) * (2:ℝ) ^ (-21:ℤ) := by
                rw [hup.2, hbc, mul_comm ((2:ℝ) ^ (-11:ℤ)), mul_assoc, ← zpow_add₀ two_ne_zero]; norm_num
              obtain ⟨hbn, hbn1, hbn2⟩ := B16.exists_val (z ⟨c0, hc0⟩) (-14) (hN.small _) (by norm_num) (by norm_num)
              have h := hidden_of hK b p j le_rfl (by norm_num) hG hup.1 huv hbn1 (by
                rw [hbn2, mul_comm ((z ⟨c0, hc0⟩ : ℝ)), ← mul_assoc]
                push_cast
                rw [show (2:ℝ) ^ (-14:ℤ) = 128 * (2:ℝ) ^ (-21:ℤ) by
                  rw [show (128:ℝ) = (2:ℝ) ^ (7:ℤ) by norm_num, ← zpow_add₀ two_ne_zero]; norm_num]
                ring) (by
                have hz := hN.small ⟨c0, hc0⟩
                have hz' : |(z ⟨c0, hc0⟩ : ℝ)| ≤ 256 := by exact_mod_cast hz
                have h2 : (0:ℝ) < (2:ℝ) ^ (-21:ℤ) := by positivity
                have h3 : (2:ℝ) ^ (-21:ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
                simp only [Int.cast_one, mul_one]
                rw [abs_mul, abs_mul, abs_of_pos h2]
                norm_num
                nlinarith [abs_nonneg (z ⟨c0, hc0⟩ : ℝ)])
              refine ⟨h.1, ?_⟩
              rw [h.2, hbn2]
              unfold xhatQ
              rw [if_neg hca, zN]
              rw [dif_pos hc0]
              push_cast
              rw [show (2:ℝ) ^ (-14:ℤ) = 1 / 16384 by norm_num]
              ring
    | [], hok2, _ => simp at hok2
    | _ :: _ :: _, hok2, _ => simp at hok2

end TM.Parse.Slot

#print axioms TM.Parse.Slot.hid_modelT
