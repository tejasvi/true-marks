/-
TM.Parse.Layer1: **layer 1 at a MARK** (P3 piece (2)).  The pieces: the data checks of layer 1's MLP (`read1`, from
TM.Parse.Chk.L1M), the feature columns as a bit mask (`isOut_iff`), the normalised row after the attention (`normRow1_of`, from
TM.Parse.Attn1.y1_col and TM.Parse.Norm16), the hand-over to the class gates (`markIn1_of`, TM.Parse.GateFacts.MarkIn1), the class
units that fire (`fires1_iff`, TM.Parse.IntModel.fired1), the integer model of layer 1 (`outI1`), and the step at a MARK
(`layer1_mark`: the layer's output at the MARK is the MARK row in integer form with the chain's first row).
-/
import TM.Parse.Attn1
import TM.Parse.Mlp1
import TM.Parse.Chk.L1M
import TM.Parse.GateFacts
import TM.Parse.IntChain
import TM.Parse.MarkChain

set_option maxRecDepth 100000

open scoped BigOperators
open B16 NetSem NetSem2

namespace TM.Parse.Layer1

open Cert TM.Parse TM.Parse.Lay1 TM.Parse.Chk.L1M Models.Qwen3_4B

variable {K : Kernel} {eps : ℝ} {Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}

/-! ## The data checks of layer 1's MLP -/

theorem mem_hcols {c : Nat} (h : FM1.testBit c = true) : ∃ r ∈ Data.L01.B.o, r.i = c := by
  rw [← fm_eq, testBit_maskOf] at h
  unfold hcols at h
  obtain ⟨r, hr, hri⟩ := List.mem_map.mp h
  exact ⟨r, hr, hri⟩

theorem anc_lt18 {c : Nat} (h : c ∈ anc) : c < 18 := by
  simp only [anc, List.mem_cons, List.not_mem_nil, or_false] at h
  omega

theorem read1 : Read1OK Data.L01.B vq FM1 CM1 where
  g := h_g
  u := h_u
  ug := h_ug
  dn := h_dn
  sg := hsg
  su := hsu
  sd := hsd
  gv := h_gv
  fv := fun c hc => by
    obtain ⟨r, hr, hri⟩ := mem_hcols hc
    have h1 := List.all_eq_true.mp Rows1.chk_orows r hr
    have h2 := List.all_eq_true.mp Rows1.chk_oveto r hr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    simp only [beq_iff_eq] at h2
    rw [hri] at h1 h2
    obtain ⟨⟨⟨⟨⟨-, h18⟩, hlt⟩, -⟩, -⟩, -⟩ := h1
    exact ⟨h2, fun ha => by have := anc_lt18 ha; omega, hlt⟩
  cu := fun j hj => by
    rw [← cm_eq, testBit_maskOf] at hj
    obtain ⟨e, he, hej⟩ := List.mem_map.mp hj
    have := List.all_eq_true.mp chk_cu e he
    rw [← hej]; exact this
  cg := fun j hj => by
    rw [← cm_eq, testBit_maskOf] at hj
    obtain ⟨e, he, hej⟩ := List.mem_map.mp hj
    have := List.all_eq_true.mp chk_cg e he
    rw [← hej]; exact this
  fd := fun c hc => by
    have hc' : c ∈ hcols Data.L01.B := by rw [← fm_eq, testBit_maskOf] at hc; exact hc
    exact List.all_eq_true.mp chk_fd c hc'

/-- the output columns of layer 1's heads are the feature columns of the mask -/
theorem isOut_iff (c : Nat) : Attn1.isOut c = FM1.testBit c := by
  apply Bool.eq_iff_iff.mpr
  rw [← fm_eq, testBit_maskOf]
  unfold Attn1.isOut hcols
  rw [List.find?_isSome]
  constructor
  · rintro ⟨r, hr, hri⟩
    exact List.mem_map.mpr ⟨r, hr, by simpa using hri⟩
  · intro h
    obtain ⟨r, hr, hri⟩ := List.mem_map.mp h
    exact ⟨r, hr, by simp [hri]⟩

theorem contains_hcols (c : Nat) : (hcols Data.L01.B).contains c = FM1.testBit c := by
  apply Bool.eq_iff_iff.mpr
  rw [List.contains_iff_mem, ← fm_eq, testBit_maskOf]

/-! ## The class units that fire -/

/-- the keys of a list of triples ascend strictly -/
def sortedK : List (Nat × Nat × Nat) → Bool
  | [] => true
  | [_] => true
  | a :: b :: l => decide (a.1 < b.1) && sortedK (b :: l)

theorem sortedK_lt : ∀ {a : Nat × Nat × Nat} {l : List (Nat × Nat × Nat)}, sortedK (a :: l) = true → ∀ e ∈ l, a.1 < e.1
  | _, [], _, e, he => absurd he (by simp)
  | a, b :: l, h, e, he => by
    simp only [sortedK, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp he with h1 | h1
    · rw [h1]; exact h.1
    · exact lt_trans h.1 (sortedK_lt h.2 e h1)

theorem sortedK_find : ∀ {l : List (Nat × Nat × Nat)}, sortedK l = true → ∀ e ∈ l, l.find? (fun e' => e'.1 == e.1) = some e
  | [], _, e, he => absurd he (by simp)
  | a :: l, h, e, he => by
    rcases List.mem_cons.mp he with h1 | h1
    · subst h1; simp
    · have hlt := sortedK_lt h e h1
      have hne : (a.1 == e.1) = false := by rw [beq_eq_false_iff_ne]; omega
      rw [List.find?_cons, hne]
      have ht : sortedK l = true := by
        cases l with
        | nil => rfl
        | cons b l => simp only [sortedK, Bool.and_eq_true] at h; exact h.2
      exact sortedK_find ht e h1

theorem chk_featK : sortedK featL1 = true := by decide +kernel
theorem chk_featP : featL1.all (fun e => decide (1 ≤ e.2.1) && decide (e.2.1 ≤ 32) && decide (e.2.2 ≠ 151669)) = true := by
  decide +kernel

/-- **the class units that fire**: the model's fired1 over the window of the MARK p is the gate facts' fires1 -/
theorem fires1_iff {T : ℕ} (ts : Fin T → Fin Vq) (p : Fin T) (hp : 32 ≤ p.val) (j : Nat) :
    fired1 (winAt ts p.val) j = true ↔ fires1 (fun js => ts js ≠ q4.MARK) ts p j := by
  have hmk : (q4.MARK : Fin Vq).val = 151669 := rfl
  unfold fired1 fires1
  constructor
  · intro h
    cases hf : featL1.find? (fun e => e.1 == j) with
    | none => rw [hf] at h; exact absurd h (by simp)
    | some e =>
      rw [hf] at h
      obtain ⟨j', pl, t⟩ := e
      have hmem := List.mem_of_find?_eq_some hf
      have hj : j' = j := by simpa using List.find?_some hf
      have hp3 := List.all_eq_true.mp chk_featP _ hmem
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hp3
      obtain ⟨⟨hpl1, hpl32⟩, ht⟩ := hp3
      simp only [beq_iff_eq] at h
      unfold winAt at h
      have hle : pl ≤ p.val ∧ p.val - pl < T := ⟨by omega, by have := p.isLt; omega⟩
      rw [dif_pos hle] at h
      refine ⟨pl, t, by rw [← hj]; exact hmem, ⟨p.val - pl, hle.2⟩, by simp; omega, ?_, h⟩
      intro hm
      rw [hm, hmk] at h
      exact ht h.symm
  · rintro ⟨pl, t, hmem, js, hjs, hord, htok⟩
    have hf := sortedK_find chk_featK _ hmem
    simp only at hf
    rw [hf]
    simp only [beq_iff_eq]
    have hp3 := List.all_eq_true.mp chk_featP _ hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp3
    unfold winAt
    have hle : pl ≤ p.val ∧ p.val - pl < T := ⟨by omega, by have := p.isLt; omega⟩
    rw [dif_pos hle]
    have hjs' : (⟨p.val - pl, hle.2⟩ : Fin T) = js := Fin.ext (by simp; omega)
    rw [hjs']
    exact htok

/-! ## The integer model of layer 1 -/

theorem sum_map_div' {α : Type} : ∀ (l : List α) (f g : α → ℚ) (c : ℚ), (∀ e ∈ l, f e = g e / c) →
    (l.map f).sum = (l.map g).sum / c
  | [], _, _, _, _ => by simp
  | a :: l, f, g, c, h => by
    simp only [List.map_cons, List.sum_cons]
    rw [h a (List.mem_cons_self ..), sum_map_div' l f g c (fun e he => h e (List.mem_cons_of_mem _ he))]
    ring

theorem readsHead_iff (j : Nat) {rg : RowSpec} (hfg : Data.L01.B.g.find? (fun r => r.i == j) = some rg) :
    readsHead Data.L01.B j = CM1.testBit j := by
  unfold readsHead
  rw [restOf_found hfg]
  simp only
  have hrg := List.all_eq_true.mp read1.g rg (find_mem hfg)
  unfold gRow1 at hrg
  rw [find_i hfg] at hrg
  simp only [Bool.and_eq_true, beq_iff_eq] at hrg
  rw [← hrg.1]
  congr 1
  funext e
  exact contains_hcols e.1

/-- the model's hidden value of a class unit: 1 when it fires -/
theorem hidI_class (z : ℕ → ℤ) (fired : ℕ → Bool) (j : Nat) (hj : CM1.testBit j = true) :
    hidI Data.L01.B z fired j = if fired j then 1 else 0 := by
  obtain ⟨ru, hfu⟩ := restOf_isSome (read1.cu j hj)
  obtain ⟨rg, hfg⟩ := restOf_isSome (read1.cg j hj)
  have hru := List.all_eq_true.mp read1.u ru (find_mem hfu)
  unfold uRow1 at hru
  rw [find_i hfu, if_pos hj] at hru
  simp only [Bool.and_eq_true, beq_iff_eq] at hru
  unfold hidI
  rw [restOf_found hfu, hru.2]
  simp only
  rw [readsHead_iff j hfg, hj]
  rfl

/-- the model's hidden value of an erasure whose up row reads a feature column: 0 -/
theorem hidI_erase (z : ℕ → ℤ) (fired : ℕ → Bool) (j c : Nat) (hj : CM1.testBit j = false) (hc : FM1.testBit c = true)
    (hu : restOf Data.L01.B.u j = some [(c, 14848)]) : hidI Data.L01.B z fired j = 0 := by
  obtain ⟨ru, hfu⟩ := restOf_isSome (show (restOf Data.L01.B.u j).isSome = true by rw [hu]; rfl)
  have hrh : readsHead Data.L01.B j = false := by
    cases hfg : Data.L01.B.g.find? (fun r => r.i == j) with
    | none => unfold readsHead; rw [restOf_none hfg]
    | some rg => rw [readsHead_iff j hfg, hj]
  unfold hidI
  rw [hu]
  simp only
  rw [hrh, contains_hcols c, hc]
  rfl

/-- **the output of layer 1's MLP in the integer model**: 0 at a feature column; 2^-14 times the number of fired class units of
the column's down row elsewhere -/
theorem outI1 (z : ℕ → ℤ) (fired : ℕ → Bool) (c : Nat) :
    outI Data.L01.B z fired c = if FM1.testBit c then 0 else
      (match restOf Data.L01.B.dn c with
        | some rest => (firedCount fired rest : ℚ) / 2 ^ 14
        | none => 0) := by
  unfold outI
  cases hfd : Data.L01.B.dn.find? (fun r => r.i == c) with
  | none =>
    rw [restOf_none hfd]
    split_ifs <;> rfl
  | some rd =>
    rw [restOf_found hfd]
    simp only
    have hrd := List.all_eq_true.mp read1.dn rd (find_mem hfd)
    unfold dnRow1 at hrd
    rw [find_i hfd] at hrd
    simp only [Bool.and_eq_true] at hrd
    obtain ⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, hif⟩ := hrd
    by_cases hF : FM1.testBit c = true
    · rw [if_pos hF] at hif
      rw [if_pos hF]
      match hr : rd.rest, hif with
      | [(j0, w)], hif =>
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq] at hif
        obtain ⟨⟨⟨hw, hj0⟩, -⟩, hu0⟩ := hif
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        rw [hidI_erase z fired j0 c hj0 hF hu0]
        ring
      | [], hif => simp at hif
      | _ :: _ :: _, hif => simp at hif
    · have hF' : FM1.testBit c = false := by simpa using hF
      rw [if_neg hF] at hif
      rw [if_neg hF]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hif
      obtain ⟨hall, -⟩ := hif
      rw [List.all_eq_true] at hall
      unfold firedCount
      rw [Int.cast_list_sum, List.map_map]
      apply sum_map_div'
      intro e he
      simp only [Function.comp_apply]
      have he2 := hall e he
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at he2
      obtain ⟨⟨hcm, hw⟩, -⟩ := he2
      rw [hidI_class z fired e.1 hcm, hw]
      have hv : valQ 14464 = 1 / 2 ^ 14 := by
        unfold valQ; rw [show ivb 14464 = 2 ^ 119 by decide]; norm_num
      rw [hv]
      split_ifs <;> simp

/-! ## The row after the attention at a MARK -/

theorem ancF_iff (c : Fin 2560) : c ∈ KeyInst1.ancF ↔ c.val ∈ anc := by
  constructor
  · intro h
    simp only [KeyInst1.ancF, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at h
    simp only [anc, List.mem_cons, List.not_mem_nil, or_false]
    simpa using h
  · intro h
    simp only [anc, List.mem_cons, List.not_mem_nil, or_false] at h
    simp only [KeyInst1.ancF, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    simpa using h

/-- 16 times a bf16 number of size at most 2^100 is a bf16 number -/
theorem exists_scale16 (a : B16) (hsmall : |a.val| ≤ (2:ℝ) ^ (100:ℤ)) : ∃ b : B16, b.fin ∧ b.val = 16 * a.val := by
  obtain ⟨m, k, hmk, hm, hmk2⟩ := mag_shape a
  have hiv : a.ival = (if a.neg then -(m:ℤ) else (m:ℤ)) * 2 ^ k := by
    unfold B16.ival; rw [hmk]; split_ifs <;> push_cast <;> ring
  have hval : a.val = ((if a.neg then -(m:ℤ) else (m:ℤ) : ℤ) : ℝ) * (2:ℝ) ^ ((k:ℤ) - 133) := val_int hiv
  have hk : k ≤ 248 := by
    rcases hmk2 with h128 | hk0
    · by_contra hk
      push Not at hk
      have habs : |a.val| = (m : ℝ) * (2:ℝ) ^ ((k:ℤ) - 133) := by
        rw [hval, abs_mul, abs_of_pos (by positivity : (0:ℝ) < (2:ℝ) ^ ((k:ℤ) - 133))]
        split_ifs <;> simp
      have h1 : (2:ℝ) ^ (116:ℤ) ≤ (2:ℝ) ^ ((k:ℤ) - 133) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have h2 : (128:ℝ) ≤ (m : ℝ) := by exact_mod_cast h128
      have h3 : (2:ℝ) ^ (100:ℤ) < 128 * (2:ℝ) ^ (116:ℤ) := by norm_num
      have h4 : 128 * (2:ℝ) ^ (116:ℤ) ≤ (m : ℝ) * (2:ℝ) ^ ((k:ℤ) - 133) :=
        mul_le_mul h2 h1 (by positivity) (by positivity)
      linarith
    · omega
  have hz : |(if a.neg then -(m:ℤ) else (m:ℤ))| ≤ 256 := by
    split_ifs <;> simp <;> omega
  obtain ⟨b, hb, hbv⟩ := exists_val (if a.neg then -(m:ℤ) else (m:ℤ)) ((k:ℤ) - 129) hz (by omega) (by omega)
  refine ⟨b, hb, ?_⟩
  rw [hbv, hval]
  have e : (2:ℝ) ^ ((k:ℤ) - 129) = 16 * (2:ℝ) ^ ((k:ℤ) - 133) := by
    rw [show (k:ℤ) - 129 = 4 + ((k:ℤ) - 133) by ring, zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
    norm_num
  rw [e]
  ring

/-- **the row after the attention of layer 1 at a MARK**, in the mask's terms -/
structure Y1Facts {T : ℕ} (y1 : Fin T → Fin 2560 → B16) (p : Fin T) : Prop where
  atAnc : ∀ c : Fin 2560, c.val ∈ anc → y1 p c = bv 16256
  off : ∀ c : Fin 2560, FM1.testBit c.val = false → c.val ∉ anc → y1 p c = 0#16
  feat : ∀ c : Fin 2560, FM1.testBit c.val = true → (y1 p c).fin ∧
    ((y1 p c).val = 0 ∨ ((2:ℝ) ^ (-100:ℤ) ≤ |(y1 p c).val| ∧ |(y1 p c).val| ≤ (2:ℝ) ^ (-32:ℤ)))

/-- **the normalised row after the attention of layer 1 at a MARK**: 16 at the anchors, 16 y1 at the feature columns, 0
elsewhere -/
theorem normRow1_of (hK : K.Ok3 eps 1000000 64 Tmax Pmax Ws Ns) (heps : eps = 1 / 1000000) (hd : Sz2 Ns 2560)
    {T : ℕ} {y1 : Fin T → Fin 2560 → B16} {p : Fin T} (hY : Y1Facts y1 p) :
    NormRow1 FM1 (K.norm (fun _ => bv 16256) y1) y1 p := by
  have hfin : ∀ c, (y1 p c).fin := by
    intro c
    by_cases hca : c.val ∈ anc
    · rw [hY.atAnc c hca]; exact bv_one.1
    · cases hF : FM1.testBit c.val with
      | false => rw [hY.off c hF hca]; decide
      | true => exact (hY.feat c hF).1
  have hanc : ∀ c : Fin 2560, c.val ∈ anc → (y1 p c).val = 1 := fun c hc => by rw [hY.atAnc c hc]; exact bv_one.2
  have hsq : ∀ c : Fin 2560, (if c.val ∈ anc then (0:ℝ) else (y1 p c).val ^ 2) ≤ (2:ℝ) ^ (-64:ℤ) := by
    intro c
    split_ifs with hca
    · positivity
    · cases hF : FM1.testBit c.val with
      | false => rw [hY.off c hF hca, val_zero16]; norm_num
      | true =>
        have h1 : |(y1 p c).val| ≤ (2:ℝ) ^ (-32:ℤ) := by
          rcases (hY.feat c hF).2 with h0 | ⟨-, hhi⟩
          · rw [h0, abs_zero]; positivity
          · exact hhi
        have h2 : (y1 p c).val ^ 2 ≤ ((2:ℝ) ^ (-32:ℤ)) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        calc (y1 p c).val ^ 2 ≤ ((2:ℝ) ^ (-32:ℤ)) ^ 2 := h2
          _ = (2:ℝ) ^ (-64:ℤ) := by norm_num
  have hS : restSq (y1 p) ≤ 356 / 10000 := by
    unfold restSq
    calc ∑ c : Fin 2560, (if c.val ∈ anc then (0:ℝ) else (y1 p c).val ^ 2) ≤ ∑ _c : Fin 2560, (2:ℝ) ^ (-64:ℤ) :=
          Finset.sum_le_sum fun c _ => hsq c
      _ ≤ 356 / 10000 := by simp; norm_num
  have hw : ∀ c : Fin 2560, ((fun _ => bv 16256) c : B16).fin ∧ ((fun _ => bv 16256) c : B16).val = 1 := fun _ => bv_one
  have hn := fun c => norm16 hK heps hd hw y1 p hfin hanc hS c
  obtain ⟨b16, hb16f, hb16ex, hb16v⟩ := exists_16
  refine ⟨fun c => (hn c).1, fun c hc => ?_, fun c hF => ?_, fun c hca hF => ?_⟩
  · have h16 := (hn c).2.2 b16 hb16f hb16ex (by rw [hanc c hc, hb16v]; norm_num)
    rw [h16, hb16v]
  · obtain ⟨hf, hb⟩ := hY.feat c hF
    have hb' : (y1 p c).val = 0 ∨ ((2:ℝ) ^ (-100:ℤ) ≤ |(y1 p c).val| ∧ |(y1 p c).val| ≤ (2:ℝ) ^ (-30:ℤ)) := by
      rcases hb with h0 | ⟨hlo, hhi⟩
      · exact Or.inl h0
      · exact Or.inr ⟨hlo, hhi.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))⟩
    refine ⟨?_, hf, hb'⟩
    rcases hb with h0 | ⟨hlo, hhi⟩
    · rw [(hn c).2.1 h0, h0, mul_zero]
    · obtain ⟨b, hbf, hbv⟩ := exists_scale16 (y1 p c) (hhi.trans (by norm_num))
      have hbex : 2 ≤ b.ex := ex_ge_two (by
        rw [hbv, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 16)]
        calc (2:ℝ) ^ (-125:ℤ) ≤ 16 * (2:ℝ) ^ (-100:ℤ) := by norm_num
          _ ≤ 16 * |(y1 p c).val| := by gcongr)
      rw [(hn c).2.2 b hbf hbex (by rw [hbv]; ring), hbv]
  · exact (hn c).2.1 (by rw [hY.off c hF hca, val_zero16])

/-! ## The head features of layer 1 -/

theorem pexp_val (w : Nat) (hw : w = 9984 ∨ w = 10112 ∨ w = 10240) : (bv w).val = (2:ℝ) ^ pexp w := by
  rcases hw with h | h | h <;> subst h
  · rw [M3.val_iv, show M3.iv 9984 = 2 ^ 84 by decide, show pexp 9984 = -49 by decide]; norm_num [zpow_neg]
  · rw [M3.val_iv, show M3.iv 10112 = 2 ^ 85 by decide, show pexp 10112 = -48 by decide]; norm_num [zpow_neg]
  · rw [M3.val_iv, show M3.iv 10240 = 2 ^ 86 by decide, show pexp 10240 = -47 by decide]; norm_num [zpow_neg]

/-- a head feature of layer 1 is an output column of its heads, with the head, source column and weight of the data -/
theorem feat_o {f : FeatC} (hf : f ∈ featsOf Data.L01.B) :
    Attn1.isOut f.col = true ∧ Attn1.oHead f.col = f.head ∧ ∃ hs : f.src < 2560, Attn1.oSrc f.col = ⟨f.src, hs⟩ ∧
      (bv (Attn1.oW f.col)).val = (2:ℝ) ^ f.oe := by
  unfold featsOf at hf
  obtain ⟨r, hr, hrf⟩ := List.mem_filterMap.mp hf
  have hfo := find_self hso r hr
  have hor := List.all_eq_true.mp Rows1.chk_orows r hr
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hor
  obtain ⟨⟨⟨⟨⟨-, -⟩, -⟩, hrest⟩, -⟩, hw⟩ := hor
  match hrr : r.rest, hrf with
  | [(i, b)], hrf =>
    simp only at hrf
    cases hv : restOf Data.L01.B.v ((i / 128 / 4) * 128 + i % 128) with
    | none => rw [hv] at hrf; simp at hrf
    | some vr =>
      rw [hv] at hrf
      match hvr : vr, hrf with
      | [(src, b')], hrf =>
        simp only [Option.some.injEq] at hrf
        subst hrf
        have hoJ : Attn1.oJ r.i = i := by unfold Attn1.oJ; rw [hfo]; simp [hrr]
        have hoW : Attn1.oW r.i = b := by unfold Attn1.oW; rw [hfo]; simp [hrr]
        obtain ⟨rv, hfv⟩ := restOf_isSome (show (restOf Data.L01.B.v ((i / 128 / 4) * 128 + i % 128)).isSome = true by
          rw [hv]; rfl)
        have hrv : rv.rest = [(src, b')] := by
          have h1 := restOf_found hfv
          rw [hv] at h1
          exact (Option.some.inj h1).symm
        have hvr' := List.all_eq_true.mp Rows1.chk_vrows rv (find_mem hfv)
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hvr'
        obtain ⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, hslt⟩, -⟩ := hvr'
        rw [hrv] at hslt
        simp only [List.headD_cons] at hslt
        have hvs : Attn1.vsrc ((i / 128 / 4) * 128 + i % 128) = src := by
          unfold Attn1.vsrc; rw [hfv]; simp [hrv]
        refine ⟨?_, ?_, hslt, ?_, ?_⟩
        · unfold Attn1.isOut; rw [hfo]; rfl
        · show Attn1.oJ r.i / 128 = i / 128; rw [hoJ]
        · apply Fin.ext
          show Attn1.vsrc (Attn1.oJ r.i / 128 / 4 * 128 + Attn1.oJ r.i % 128) % 2560 = src
          rw [hoJ, hvs]; exact Nat.mod_eq_of_lt hslt
        · show (bv (Attn1.oW r.i)).val = (2:ℝ) ^ pexp b
          rw [hoW]
          rw [hrr] at hw
          simp only [List.headD_cons] at hw
          rcases hw with (h | h) | h
          · exact pexp_val b (Or.inl h)
          · exact pexp_val b (Or.inr (Or.inl h))
          · exact pexp_val b (Or.inr (Or.inr h))
      | [], hrf => simp at hrf
      | _ :: _ :: _, hrf => simp at hrf
  | [], hrf => simp at hrf
  | _ :: _ :: _, hrf => simp at hrf

/-- every output column of layer 1's heads is the column of a head feature -/
theorem feat_of_out {c : Nat} (hc : Attn1.isOut c = true) : ∃ f ∈ featsOf Data.L01.B, f.col = c := by
  unfold Attn1.isOut at hc
  obtain ⟨r, hfo⟩ := Option.isSome_iff_exists.mp hc
  have hr := find_mem hfo
  have hri := find_i hfo
  have hor := List.all_eq_true.mp Rows1.chk_orows r hr
  have hov := List.all_eq_true.mp Rows1.chk_ov r hr
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hor
  obtain ⟨⟨⟨⟨⟨-, -⟩, -⟩, hrest⟩, -⟩, -⟩ := hor
  beta_reduce at hov
  generalize hq : r.rest.headD (0, 0) = q at hrest hov
  obtain ⟨i, w⟩ := q
  simp only at hov
  obtain ⟨rv, hfv⟩ := Option.isSome_iff_exists.mp hov
  have hvr := List.all_eq_true.mp Rows1.chk_vrows rv (find_mem hfv)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hvr
  obtain ⟨⟨⟨⟨⟨-, -⟩, hvrest⟩, -⟩, -⟩, -⟩ := hvr
  generalize hs : (rv.rest.headD (0, 0)).1 = s at hvrest
  refine ⟨⟨r.i, s, pexp w, i / 128⟩, ?_, hri⟩
  unfold featsOf
  apply List.mem_filterMap.mpr
  refine ⟨r, hr, ?_⟩
  rw [hrest]
  simp only
  rw [restOf_found hfv, hvrest]

/-! ## The attention of layer 1 at a MARK -/

set_option maxHeartbeats 4000000 in
/-- **the row after the attention of layer 1 at a MARK**: the mask form (`Y1Facts`) and the hand-over to the class gates
(`MarkIn1`) -/
theorem attn1_at (hK : K.Ok3 eps 1000000 64 Tmax Pmax Ws Ns) (heps : eps = ((1:ℕ):ℝ) / ((1000000:ℕ):ℝ))
    (hE : K.EqRowsW Ws Tmax) (hd : Sz2 Ns 2560) (hm : Sz2 Ns 128) (hsq : Sh2 Ws (Fin 32 × HD 64) (Fin 2560))
    (hsk : Sh2 Ws (Fin 8 × HD 64) (Fin 2560)) (hso : Sh2 Ws (Fin 2560) (Fin 32 × HD 64))
    {β Kv0 : ℝ} {thr0 : Fin 2560 → B16} (hB : BlockOK Ws Ns A β (vecV vq 2560) Kv0 thr0) (hβ : β ≤ 2 ^ 20)
    (hN : HInst1.NumsAll) (grp : Fin 32 → Fin 8) (hgrp : ∀ h : Fin 32, (grp h).val = h.val / 4)
    {T : ℕ} (hT4 : T ≤ 4096) (hTm : T ≤ Tmax) (hPm : 4096 ≤ Pmax)
    (x : Fin T → Fin 2560 → B16) (p : Fin T) (hp32 : 32 ≤ p.val)
    (hxb : ∀ j c, (x j c).fin ∧ |(x j c).val| ≤ 2 ^ 20)
    {Kv : ℝ} (hKv : 456 ≤ Kv) (hrow : ∀ j : Fin T, j ≤ p → Attn1.RowAt Kv eps x j)
    (hxp : ∀ c, x p c = if c ∈ KeyInst1.ancF then bv 16256 else 0#16)
    (ordAt : Fin T → Prop) (hord : ∀ js, js ≤ p → ordAt js → Attn1.OrdRow (x js))
    (hmk : ∀ js, js ≤ p → ¬ ordAt js → ∀ c, x js c = if c ∈ KeyInst1.ancF then bv 16256 else 0#16) :
    Y1Facts (K.res x (K.attnPart grp A x)) p ∧ MarkIn1 K x (K.res x (K.attnPart grp A x)) p (featsOf Data.L01.B) ordAt := by
  have hy := fun c => Attn1.y1_col hK heps hE hd hm hsq hsk hso hB hβ hN grp (fun h _ => hgrp h) hT4 hTm hPm x p hxb hKv
    hrow hxp c
  have hjs : ∀ c : Fin 2560, Attn1.isOut c.val = true → ∃ js : Fin T, js.val + (Attn1.oHead c.val + 1) = p.val := by
    intro c hc
    have h1 := (Attn1.o_out c.val hc).2.2.1
    have h2 : Attn1.oHead c.val < 32 := by unfold Attn1.oHead; omega
    exact ⟨⟨p.val - (Attn1.oHead c.val + 1), by have := p.isLt; omega⟩, by simp; omega⟩
  refine ⟨⟨fun c hc => (hy c).1 ((ancF_iff c).mpr hc), fun c hF hca => (hy c).2.1 (by rw [isOut_iff]; exact hF)
    (fun h => hca ((ancF_iff c).mp h)), fun c hF => ?_⟩, ⟨fun c hc => (hy c).1 ((ancF_iff c).mpr hc), ?_, ?_⟩⟩
  · have hc : Attn1.isOut c.val = true := by rw [isOut_iff]; exact hF
    obtain ⟨js, hjs'⟩ := hjs c hc
    have hle : js ≤ p := by rw [Fin.le_iff_val_le_val]; omega
    by_cases ho : ordAt js
    · obtain ⟨h1, -, -, h4, h5⟩ := ((hy c).2.2 hc js hjs').1 (hord js hle ho)
      exact ⟨h1, Or.inr ⟨h4, h5⟩⟩
    · have h0 := ((hy c).2.2 hc js hjs').2 (hmk js hle ho)
      rw [h0]
      exact ⟨by decide, Or.inl val_zero16⟩
  · intro f hf c hcf js hjsf
    obtain ⟨hout, hhead, hs, hsrc, hw⟩ := feat_o hf
    have hc : Attn1.isOut c.val = true := by rw [hcf]; exact hout
    have hjs' : js.val + (Attn1.oHead c.val + 1) = p.val := by rw [hcf, hhead]; omega
    have hle : js ≤ p := by rw [Fin.le_iff_val_le_val]; omega
    refine ⟨fun ho => ⟨hs, ?_⟩, fun hno => ((hy c).2.2 hc js hjs').2 (hmk js hle hno)⟩
    obtain ⟨h1, h2, -, h4, -⟩ := ((hy c).2.2 hc js hjs').1 (hord js hle ho)
    refine ⟨h1, ?_, (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans h4⟩
    rw [h2, hcf, hw, hsrc]
    rfl
  · intro c hca hnf
    have hc : Attn1.isOut c.val = false := by
      cases h : Attn1.isOut c.val with
      | false => rfl
      | true =>
        obtain ⟨f, hf, hfc⟩ := feat_of_out h
        exact absurd hfc (hnf f hf)
    exact (hy c).2.1 hc (fun h => hca ((ancF_iff c).mp h))

/-! ## Layer 1 at a MARK -/

/-- the integer row of layer 1's output at a MARK: the number of fired class units of each code column's down row -/
def z1Of (fired : ℕ → Bool) (c : Nat) : ℤ :=
  if FM1.testBit c then 0 else
    (match restOf Data.L01.B.dn c with
      | some rest => firedCount fired rest
      | none => 0)

theorem dn_not_anc {c : Nat} {rd : RowSpec} (hfd : Data.L01.B.dn.find? (fun r => r.i == c) = some rd) : c ∉ anc := by
  have hrd := List.all_eq_true.mp read1.dn rd (find_mem hfd)
  unfold dnRow1 at hrd
  rw [find_i hfd] at hrd
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hrd
  obtain ⟨⟨⟨⟨⟨-, -⟩, hna⟩, -⟩, -⟩, -⟩ := hrd
  intro hc
  have : anc.contains c = true := List.contains_iff_mem.mpr hc
  rw [this] at hna; exact Bool.false_ne_true hna.symm

theorem z1Of_bound (fired : ℕ → Bool) (c : Nat) : 0 ≤ z1Of fired c ∧ z1Of fired c ≤ 22 := by
  unfold z1Of
  split_ifs with hF
  · norm_num
  · cases hfd : Data.L01.B.dn.find? (fun r => r.i == c) with
    | none => rw [restOf_none hfd]; norm_num
    | some rd =>
      rw [restOf_found hfd]
      simp only
      have hrd := List.all_eq_true.mp read1.dn rd (find_mem hfd)
      unfold dnRow1 at hrd
      rw [find_i hfd, if_neg hF] at hrd
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hrd
      obtain ⟨-, -, hlen⟩ := hrd
      have h := firedCount_le fired rd.rest
      have : (rd.rest.length : ℤ) ≤ 22 := by exact_mod_cast hlen
      exact ⟨h.1, h.2.trans this⟩

theorem z1Of_veto (fired : ℕ → Bool) (c : Nat) (hv : fld vq c % 32768 ≠ 0) : z1Of fired c = 0 := by
  unfold z1Of
  split_ifs with hF
  · rfl
  · cases hfd : Data.L01.B.dn.find? (fun r => r.i == c) with
    | none => rw [restOf_none hfd]
    | some rd =>
      exfalso
      have hrd := List.all_eq_true.mp read1.dn rd (find_mem hfd)
      unfold dnRow1 at hrd
      rw [find_i hfd] at hrd
      simp only [Bool.and_eq_true, beq_iff_eq] at hrd
      exact hv hrd.1.1.2

set_option maxHeartbeats 4000000 in
/-- **layer 1 at a MARK**: from the gate facts of the class units (128 when the unit fires, at most -128 otherwise), the layer's
output at the MARK is the MARK row in integer form `z1Of fired` -/
theorem layer1_mark (hK : K.Ok3 eps 1000000 64 Tmax Pmax Ws Ns) (heps : eps = ((1:ℕ):ℝ) / ((1000000:ℕ):ℝ))
    (hE : K.EqRowsW Ws Tmax) (hd : Sz2 Ns 2560) (hm : Sz2 Ns 128) (hsq : Sh2 Ws (Fin 32 × HD 64) (Fin 2560))
    (hsk : Sh2 Ws (Fin 8 × HD 64) (Fin 2560)) (hso : Sh2 Ws (Fin 2560) (Fin 32 × HD 64))
    (hsg : Sh2 Ws (Fin 9728) (Fin 2560)) (hsd : Sh2 Ws (Fin 2560) (Fin 9728))
    {β Kv0 : ℝ} {thr0 : Fin 2560 → B16} (hB : BlockOK Ws Ns A β (vecV vq 2560) Kv0 thr0) (hβ : β ≤ 2 ^ 20)
    (hN : HInst1.NumsAll) (grp : Fin 32 → Fin 8) (hgrp : ∀ h : Fin 32, (grp h).val = h.val / 4)
    {T : ℕ} (hT4 : T ≤ 4096) (hTm : T ≤ Tmax) (hPm : 4096 ≤ Pmax)
    (x : Fin T → Fin 2560 → B16) (p : Fin T) (hp32 : 32 ≤ p.val)
    (hxb : ∀ j c, (x j c).fin ∧ |(x j c).val| ≤ 2 ^ 20)
    {Kv : ℝ} (hKv : 456 ≤ Kv) (hrow : ∀ j : Fin T, j ≤ p → Attn1.RowAt Kv eps x j)
    (hxp : ∀ c, x p c = if c ∈ KeyInst1.ancF then bv 16256 else 0#16)
    (ordAt : Fin T → Prop) (hord : ∀ js, js ≤ p → ordAt js → Attn1.OrdRow (x js))
    (hmk : ∀ js, js ≤ p → ¬ ordAt js → ∀ c, x js c = if c ∈ KeyInst1.ancF then bv 16256 else 0#16)
    {fired : ℕ → Bool}
    (hg : ∀ j : Fin 9728, CM1.testBit j.val = true →
      (K.lin A.g (K.norm A.n2 (K.res x (K.attnPart grp A x))) p j).fin ∧
      ((K.lin A.g (K.norm A.n2 (K.res x (K.attnPart grp A x))) p j).val = 128 ∧ fired j.val = true ∨
       (K.lin A.g (K.norm A.n2 (K.res x (K.attnPart grp A x))) p j).val ≤ -128 ∧ fired j.val = false)) :
    IntRow (K.layer grp A x p) (fun c => z1Of fired c.val) := by
  have heps' : eps = 1 / 1000000 := by rw [heps]; norm_num
  obtain ⟨hY, -⟩ := attn1_at hK heps hE hd hm hsq hsk hso hB hβ hN grp hgrp hT4 hTm hPm x p hp32 hxb hKv hrow hxp ordAt
    hord hmk
  set y1 := K.res x (K.attnPart grp A x) with hy1
  have hN1 := normRow1_of hK heps' hd hY
  have hmlp := fun c => mlp1 hK hsg hsd read1 vq_anc hB.g hB.dn (K.norm A.n2 y1) y1 p hN1 hg c
  -- the output, column by column
  have hout : ∀ c : Fin 2560, (K.layer grp A x p c).fin ∧
      (K.layer grp A x p c).val = if c.val ∈ anc then 1 else (z1Of fired c.val : ℝ) * (2:ℝ) ^ (-14:ℤ) := by
    intro c
    obtain ⟨hmf, hmv⟩ := hmlp c
    have hlay : K.layer grp A x p c = K.res y1 (K.mlpPart A y1) p c := rfl
    have hmv' : (K.mlpPart A y1 p c).val = _ := hmv
    rw [hlay]
    by_cases hca : c.val ∈ anc
    · -- an anchor: 1 + 0
      have hF : FM1.testBit c.val = false := by
        cases h : FM1.testBit c.val with
        | false => rfl
        | true => exact absurd hca (read1.fv c.val h).2.1
      have hdn0 : restOf Data.L01.B.dn c.val = none := by
        cases hfd : Data.L01.B.dn.find? (fun r => r.i == c.val) with
        | none => exact restOf_none hfd
        | some rd => exact absurd hca (dn_not_anc hfd)
      rw [hF, hdn0] at hmv'
      simp only [Bool.false_eq_true, ite_false] at hmv'
      have hres := M3.res_exact hK.toOk2 y1 (K.mlpPart A y1) p c (by rw [hY.atAnc c hca]; exact bv_one.1) hmf
        (b := bv 16256) bv_one.1 (by rw [hY.atAnc c hca, hmv', bv_one.2]; ring) (by rw [bv_one.2]; norm_num)
      refine ⟨hres.1, ?_⟩
      rw [hres.2, bv_one.2, if_pos hca]
    · rw [if_neg hca]
      by_cases hF : FM1.testBit c.val = true
      · -- a feature column: y1 + (-y1) = 0
        rw [if_pos hF] at hmv'
        have hz : z1Of fired c.val = 0 := by unfold z1Of; rw [if_pos hF]
        have hres := M3.res_exact hK.toOk2 y1 (K.mlpPart A y1) p c (hN1.feat c hF).2.1 hmf (b := 0#16) (by decide)
          (by rw [hmv', val_zero16]; ring) (by rw [val_zero16, abs_zero]; positivity)
        refine ⟨hres.1, ?_⟩
        rw [hres.2, val_zero16, hz]; simp
      · -- a code column: 0 + z 2^-14
        have hF' : FM1.testBit c.val = false := by simpa using hF
        have hy0 : y1 p c = 0#16 := hY.off c hF' hca
        have hmv2 : (K.mlpPart A y1 p c).val = (z1Of fired c.val : ℝ) * (2:ℝ) ^ (-14:ℤ) := by
          rw [hmv', if_neg hF]
          unfold z1Of
          rw [if_neg hF]
          cases restOf Data.L01.B.dn c.val with
          | none => simp
          | some rest => rfl
        obtain ⟨hzb0, hzb1⟩ := z1Of_bound fired c.val
        obtain ⟨b, hb1, hb2⟩ := B16.exists_val (z1Of fired c.val) (-14) (by rw [abs_le]; constructor <;> omega)
          (by norm_num) (by norm_num)
        have hres := M3.res_exact hK.toOk2 y1 (K.mlpPart A y1) p c (by rw [hy0]; decide) hmf (b := b) hb1
          (by rw [hy0, val_zero16, zero_add, hmv2, hb2]) (by
            rw [hb2, abs_mul, abs_of_pos (by positivity : (0:ℝ) < (2:ℝ) ^ (-14:ℤ))]
            have hzR : |(z1Of fired c.val : ℝ)| ≤ 22 := by
              rw [← Int.cast_abs]; exact_mod_cast (abs_le.mpr ⟨by omega, hzb1⟩)
            calc |(z1Of fired c.val : ℝ)| * (2:ℝ) ^ (-14:ℤ) ≤ 22 * (2:ℝ) ^ (-14:ℤ) := by gcongr
              _ ≤ (2:ℝ) ^ (120:ℤ) := by norm_num)
        exact ⟨hres.1, by rw [hres.2, hb2]⟩
  refine ⟨fun c => (hout c).1, fun c hc => by rw [(hout c).2, if_pos hc], fun c hc => by rw [(hout c).2, if_neg hc],
    fun c => ?_, ?_⟩
  · obtain ⟨h0, h1⟩ := z1Of_bound fired c.val
    rw [abs_le]; constructor <;> omega
  · unfold restSq
    have hsq : ∀ c : Fin 2560, (if c.val ∈ anc then (0:ℝ) else (K.layer grp A x p c).val ^ 2) ≤ 22 ^ 2 * (2:ℝ) ^ (-28:ℤ) := by
      intro c
      split_ifs with hca
      · positivity
      · rw [(hout c).2, if_neg hca, mul_pow]
        have h28 : ((2:ℝ) ^ (-14:ℤ)) ^ 2 = (2:ℝ) ^ (-28:ℤ) := by norm_num
        rw [h28]
        obtain ⟨h0, h1⟩ := z1Of_bound fired c.val
        have hz : (z1Of fired c.val : ℝ) ^ 2 ≤ 22 ^ 2 := by
          have : (0:ℝ) ≤ (z1Of fired c.val : ℝ) := by exact_mod_cast h0
          have : (z1Of fired c.val : ℝ) ≤ 22 := by exact_mod_cast h1
          nlinarith
        gcongr
    calc ∑ c : Fin 2560, (if c.val ∈ anc then (0:ℝ) else (K.layer grp A x p c).val ^ 2)
        ≤ ∑ _c : Fin 2560, (22:ℝ) ^ 2 * (2:ℝ) ^ (-28:ℤ) := Finset.sum_le_sum fun c _ => hsq c
      _ ≤ 356 / 10000 := by simp; norm_num

end TM.Parse.Layer1
