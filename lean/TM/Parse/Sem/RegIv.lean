/-
TM.Parse.Sem.RegIv: the sizes of the model's values (lemma P, part P5: the regime of the integer model, RegimeAll).

Every column of the model row after a layer (TM.Parse.Sem.Target.Mrow) holds a value of one of six classes (`inIv`):
0: the value 0; 1: [0, 1]; 2: [-1, 1]; 3: [0, 29]; 4: [0, 58]; 5: 0 or 256.
`rCls` gives the class of a role: the counts of the scratch columns 3..17 (the sum cnt 8 + cnt 9 in class 4), the slot codes
[-1, 1], the payload columns DF, DB and DV (256 times a bit) class 5, every other role [0, 1].  `rCls_ok`: the value of a role
lies in its class, from the model lemmas (TM.Parse.Sem.L13, L3b, L47, L67) and the definitions.
The classes of the columns after a layer are bit masks (`Cls`, one mask per class 1..5, class 0 elsewhere); `clsChk` checks them
against the role table, and `mrow_in` gives then the class of every column of the model row.
`ubT` / `dvT`: a bound of a coefficient times a value of a class, and its divisibility by 128.
-/
import TM.Parse.Sem.L67
import TM.Parse.Sem.DataMatch

set_option maxRecDepth 100000

namespace TM.Parse.Sem

open TM.Parse Cert Finset

/-! ## The classes -/

/-- the value x lies in class k -/
def inIv : ℕ → ℤ → Prop
  | 0, x => x = 0
  | 1, x => 0 ≤ x ∧ x ≤ 1
  | 2, x => -1 ≤ x ∧ x ≤ 1
  | 3, x => 0 ≤ x ∧ x ≤ 29
  | 4, x => 0 ≤ x ∧ x ≤ 58
  | _, x => x = 0 ∨ x = 256

theorem inIv_zero (k : ℕ) : inIv k 0 := by
  rcases k with _ | _ | _ | _ | _ | k <;> simp [inIv]

/-- the class of a role -/
def rCls : Role → ℕ
  | .scr k => if k = 4 then 4 else if 3 ≤ k ∧ k ≤ 17 then 3 else 1
  | .sc _ _ => 2
  | .df => 5
  | .db _ => 5
  | .dv _ => 5
  | _ => 1

/-- the index conditions of the model lemmas, for the roles of the role table -/
def wi : Role → Bool
  | .vend e => decide (1 ≤ e)
  | .dist f p => decide (1 ≤ f ∧ f ≤ 13 ∧ 1 ≤ p)
  | .number s => decide (1 ≤ s ∧ s ≤ 13)
  | .minus s => decide (2 ≤ s ∧ s ≤ 13)
  | .value s _ => decide (1 ≤ s ∧ s ≤ 13)
  | .has s => decide (1 ≤ s ∧ s ≤ 13)
  | _ => true

theorem wi_table : roleTable.all (fun e => wi e.2) = true := by decide +kernel

/-! ## The classes of the model's values -/

section vals

variable (w : ℕ → Sym)

theorem in1_bI (P : Prop) [Decidable P] : inIv 1 (bI P) := ⟨bI_nonneg P, bI_le_one P⟩

theorem in1_of {x : ℤ} {P : Prop} [Decidable P] (h : x = bI P) : inIv 1 x := h ▸ in1_bI P

theorem in5_bI (P : Prop) [Decidable P] : inIv 5 (256 * bI P) := by
  show 256 * bI P = 0 ∨ 256 * bI P = 256
  unfold bI; split_ifs <;> simp

theorem card_filter_Icc_le (a b : ℕ) (p : ℕ → Prop) {inst : DecidablePred p} :
    ((((Icc a b).filter p).card : ℕ) : ℤ) ≤ ((b + 1 - a : ℕ) : ℤ) := by
  have h := Finset.card_filter_le (Icc a b) p
  rw [Nat.card_Icc] at h
  exact_mod_cast h

theorem cnt_in (i : ℕ) (hi : i < 16) : 0 ≤ cnt w i ∧ cnt w i ≤ 29 := by
  rw [cnt_eq w i hi]
  exact ⟨by positivity, card_filter_Icc_le 1 29 _⟩

theorem scr_in (k : ℕ) : inIv (rCls (.scr k)) (scrVal w k) := by
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
    _ | _ | _ | k
  · exact in1_of (s0eq_eq w)
  · exact in1_of (e1_eq w)
  · exact in1_of (e2_eq w)
  · exact cnt_in w 1 (by norm_num)
  · have h8 := cnt_in w 8 (by norm_num)
    have h9 := cnt_in w 9 (by norm_num)
    show 0 ≤ cnt w 8 + cnt w 9 ∧ cnt w 8 + cnt w 9 ≤ 58
    constructor <;> linarith [h8.1, h8.2, h9.1, h9.2]
  · exact cnt_in w 10 (by norm_num)
  · exact cnt_in w 4 (by norm_num)
  · exact cnt_in w 5 (by norm_num)
  · exact cnt_in w 6 (by norm_num)
  · exact cnt_in w 7 (by norm_num)
  · show 0 ≤ bp1 w ∧ bp1 w ≤ 29
    rw [bp1_eq]; exact ⟨by positivity, card_filter_Icc_le 1 29 _⟩
  · show 0 ≤ bp2 w ∧ bp2 w ≤ 29
    rw [bp2_eq]; exact ⟨by positivity, card_filter_Icc_le 1 29 _⟩
  · show 0 ≤ bp3 w ∧ bp3 w ≤ 29
    rw [bp3_eq]; exact ⟨by positivity, card_filter_Icc_le 1 29 _⟩
  · show 0 ≤ bp4 w ∧ bp4 w ≤ 29
    rw [bp4_eq]; exact ⟨by positivity, card_filter_Icc_le 1 29 _⟩
  · show 0 ≤ bp5 w ∧ bp5 w ≤ 29
    rw [bp5_eq]; exact ⟨by positivity, card_filter_Icc_le 1 29 _⟩
  · show 0 ≤ bp6 w ∧ bp6 w ≤ 29
    rw [bp6_eq]; exact ⟨by positivity, card_filter_Icc_le 1 29 _⟩
  · show 0 ≤ bp7 w ∧ bp7 w ≤ 29
    rw [bp7_eq]
    exact ⟨by positivity, (card_filter_Icc_le 2 29 _).trans (by norm_num)⟩
  · show 0 ≤ bp8 w ∧ bp8 w ≤ 29
    rw [bp8_eq]
    exact ⟨by positivity, (card_filter_Icc_le 1 21 _).trans (by norm_num)⟩
  · exact in1_of (tEQB1_eq w)
  · exact in1_of (tEQB2_eq w)
  · exact in1_of (tLTGT1_eq w)
  · exact in1_of (tCM1_eq w)
  · exact in1_of (tCM2_eq w)
  · exact in1_of (tTI1_eq w)
  · exact in1_of (tDV1_eq w)
  · exact in1_of (tFD1_eq w)
  · exact in1_of (tMO1_eq w)
  · exact in1_of (tOTH1_eq w)
  · exact in1_of (tOP1_eq w)
  · exact in1_of (tOP2_eq w)
  · exact in1_of (tBP_eq w (k + 1))

theorem scM_in (s b : ℕ) : -1 ≤ scM w s b ∧ scM w s b ≤ 1 := by
  unfold scM
  split
  · split_ifs <;> norm_num
  · norm_num

theorem form_in (k : ℕ) : inIv 1 (formVal w k) := by
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k
  · exact in1_of (fGiven_eq w)
  · exact in1_of (fProduct_eq w)
  · exact in1_of (fExact_eq w)
  · exact in1_of (fQuot_eq w)
  · exact in1_of (fRem_eq w)
  · exact in1_of (fSum_eq w)
  · exact in1_of (fLt_eq w)
  · exact in1_of (fGt_eq w)
  · exact in1_of (fEq_eq w)

theorem cls_in (p i : ℕ) : inIv 1 (clsVal w p i) := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> exact in1_bI _

/-- **the value of a role of the role table lies in its class** -/
theorem rCls_ok (l : ℕ) (r : Role) (hw : wi r = true) : inIv (rCls r) (roleVal w l r) := by
  cases r with
  | cls p i => exact cls_in w p i
  | br p => exact in1_bI _
  | op p => exact in1_bI _
  | sp p => exact in1_bI _
  | sg p => exact in1_bI _
  | bk k => exact in1_of (bk_eq w k)
  | run r => exact in1_of (run_eq w r)
  | divr c => exact in1_of (divr_eq w c)
  | opm q => exact in1_of (opm_eq w q)
  | d0 => exact in1_of (d0def_eq w)
  | scr k => exact scr_in w k
  | vend e =>
    simp only [wi, decide_eq_true_eq] at hw
    exact in1_of (vend_eq w e hw)
  | t p c => exact in1_of (tT_eq w p c)
  | dist f p =>
    simp only [wi, decide_eq_true_eq] at hw
    show inIv 1 (if p ≤ 31 then (if l ≤ 5 then dist5 w f p else dist6 w f p) else dist7def w f)
    split_ifs with h1 h2
    · exact in1_of (dist5_eq w f p hw.1 hw.2.1 hw.2.2)
    · exact in1_of (dist6_eq w f p hw.1 hw.2.1 hw.2.2 h1)
    · exact in1_of (dist7def_eq w f hw.1 hw.2.1)
  | form k => exact form_in w k
  | wf => exact in1_of (ws_eq w)
  | name s => exact in1_bI _
  | number s =>
    simp only [wi, decide_eq_true_eq] at hw
    exact in1_of (numberF_eq w s hw.1 hw.2)
  | minus s =>
    simp only [wi, decide_eq_true_eq] at hw
    exact in1_of (minusS_eq w s hw.1 hw.2)
  | value s i =>
    simp only [wi, decide_eq_true_eq] at hw
    exact in1_of (valF_eq w s (i / 4) (i % 4) hw.1 hw.2)
  | v1 i =>
    show inIv 1 (if l ≤ 3 then v1L3 w (i / 4) (i % 4) else v1L4 w (i / 4) (i % 4))
    split_ifs
    · exact in1_of (v1L3_eq w _ _)
    · exact in1_of (v1L4_eq w _ _)
  | v2 i =>
    show inIv 1 (if l ≤ 5 then v2a w (i / 4) (i % 4) else v2L6 w (i / 4) (i % 4))
    split_ifs
    · exact in1_of (v2a_eq w _ _)
    · exact in1_of (v2L6_eq w _ _)
  | sc s b => exact scM_in w s b
  | df =>
    show inIv 5 (256 * df w)
    rw [df_eq]; exact in5_bI _
  | db b =>
    show inIv 5 (256 * dbM w b)
    have hs := (scM_in w 0 b).2
    have hd : df w ≤ 1 := by rw [df_eq]; exact bI_le_one _
    unfold dbM
    rw [andOut_bI (by linarith : scM w 0 b + df w ≤ 2)]
    exact in5_bI _
  | dv i =>
    show inIv 5 (256 * dvL4 w (i / 4) (i % 4))
    rw [dvL4_eq]; exact in5_bI _
  | has s =>
    simp only [wi, decide_eq_true_eq] at hw
    exact in1_of (hasF_eq w s hw.1 hw.2)

end vals

/-! ## The classes of the columns after a layer -/

/-- the class masks of the columns after a layer: bit c of `mk` set when column c has class k (k = 1..5) -/
structure Cls where
  m1 : ℕ
  m2 : ℕ
  m3 : ℕ
  m4 : ℕ
  m5 : ℕ

/-- the class of column c by the masks (0 when no mask has bit c) -/
def cCls (M : Cls) (c : ℕ) : ℕ :=
  if M.m1.testBit c then 1 else if M.m2.testBit c then 2 else if M.m3.testBit c then 3 else if M.m4.testBit c then 4
  else if M.m5.testBit c then 5 else 0

/-- the check of the masks after layer l against the role table: every role alive after layer l has its class at its column -/
def clsChk (M : Cls) (l : ℕ) : Bool := roleTable.all fun e => !(e.2.alive l) || cCls M e.1 == rCls e.2

/-- **every column of the model row after layer l lies in its class**, by masks that pass `clsChk` -/
theorem mrow_in (w : ℕ → Sym) {M : Cls} {l : ℕ} (h : clsChk M l = true) (c : ℕ) : inIv (cCls M c) (Mrow w l c) := by
  unfold Mrow
  cases hr : role l c with
  | none => exact inIv_zero _
  | some r =>
    unfold role at hr
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp hr
    have hmem := List.mem_of_find?_eq_some he
    have hp := List.find?_some he
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    have h1 := List.all_eq_true.mp h e hmem
    rw [hp.2] at h1
    simp only [Bool.not_true, Bool.false_or, beq_iff_eq] at h1
    rw [← hp.1, h1]
    exact rCls_ok w l e.2 (List.all_eq_true.mp wi_table e hmem)

/-! ## Bounds of products -/

/-- a bound of k x for x of class cl -/
def ubT (k : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => max k 0
  | 2 => |k|
  | 3 => max (29 * k) 0
  | 4 => max (58 * k) 0
  | _ => max (256 * k) 0

theorem ubT_ok (k : ℤ) (cl : ℕ) (x : ℤ) (h : inIv cl x) : k * x ≤ ubT k cl := by
  rcases cl with _ | _ | _ | _ | _ | cl
  · simp only [inIv] at h; simp [ubT, h]
  · obtain ⟨h0, h1⟩ := h
    show k * x ≤ max k 0
    rcases le_total 0 k with hk | hk
    · have := le_max_left k 0; nlinarith
    · have := le_max_right k 0; nlinarith
  · obtain ⟨h0, h1⟩ := h
    show k * x ≤ |k|
    have h2 : |x| ≤ 1 := abs_le.mpr ⟨h0, h1⟩
    calc k * x ≤ |k * x| := le_abs_self _
      _ = |k| * |x| := abs_mul _ _
      _ ≤ |k| * 1 := by gcongr
      _ = |k| := mul_one _
  · obtain ⟨h0, h1⟩ := h
    show k * x ≤ max (29 * k) 0
    rcases le_total 0 k with hk | hk
    · have := le_max_left (29 * k) 0; nlinarith
    · have := le_max_right (29 * k) 0; nlinarith
  · obtain ⟨h0, h1⟩ := h
    show k * x ≤ max (58 * k) 0
    rcases le_total 0 k with hk | hk
    · have := le_max_left (58 * k) 0; nlinarith
    · have := le_max_right (58 * k) 0; nlinarith
  · show k * x ≤ max (256 * k) 0
    rcases h with h | h <;> subst h
    · simp
    · rw [mul_comm]; exact le_max_left _ _

/-- k x is a whole multiple of 128 for every x of class cl -/
def dvT (k : ℤ) (cl : ℕ) : Bool := cl == 0 || cl == 5 || k % 128 == 0

theorem dvT_ok {k : ℤ} {cl : ℕ} {x : ℤ} (hd : dvT k cl = true) (h : inIv cl x) : (128 : ℤ) ∣ k * x := by
  unfold dvT at hd
  simp only [Bool.or_eq_true, beq_iff_eq] at hd
  rcases hd with (h0 | h5) | hk
  · subst h0; simp only [inIv] at h; simp [h]
  · subst h5
    rcases h with h | h <;> subst h
    · simp
    · exact ⟨2 * k, by ring⟩
  · exact Dvd.dvd.mul_right (Int.dvd_of_emod_eq_zero hk) x

end TM.Parse.Sem
