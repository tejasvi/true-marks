/-
TM.Parse.Sem.RegChk: the kernel checks of the regime of one parse layer, and their soundness (lemma P, part P5: RegimeAll).

Gates and copies (`rowReg`, `gate_copy_of_chk`): with the classes of the columns before the layer (TM.Parse.Sem.RegIv), the
gate of a unit is bounded by `ubRow` and, when `dvRow` holds, a whole multiple of 128.  A unit whose up row is the single entry
2^-11 at an anchor (an AND unit; bit mask `ancMask` of the up rows) needs a gate of at most 32768, every other unit one of at
most 128 (`limOf`).  A gate row that reads a head output column (mask H, a part of `hcols`) is a FEAT unit and needs nothing.
A few gate rows need more than the classes (layer 4): they are listed with a bound (`X`), proved for the row before the layer
separately (hypothesis hX).
The new row (`small_of_chk`, `budget_of_chk`, `veto_of_chk`): with the classes after the layer, every entry is at most 256 in
size, every change too, the squares stay within the budget, and the roles' columns lie off the veto's support.
-/
import TM.Parse.Sem.RegIv
import TM.Parse.BlockFast

set_option maxRecDepth 100000

namespace TM.Parse.Sem

open TM.Parse Cert

/-! ## Gate rows -/

/-- a bound of the gate of a rest, for rows of the classes M -/
def ubRow (M : Cls) (rest : List (ℕ × ℕ)) : ℤ :=
  (rest.map fun e => if e.1 ∈ anc then coefAt e.1 e.2 else ubT (coefAt e.1 e.2) (cCls M e.1)).sum

/-- every term of the gate of a rest is a whole multiple of 128, for rows of the classes M -/
def dvRow (M : Cls) (rest : List (ℕ × ℕ)) : Bool :=
  rest.all fun e => if e.1 ∈ anc then coefAt e.1 e.2 % 128 == 0 else dvT (coefAt e.1 e.2) (cCls M e.1)

theorem gateZ_le {M : Cls} {z : ℕ → ℤ} (hz : ∀ c, c < 2560 → inIv (cCls M c) (z c)) :
    ∀ rest : List (ℕ × ℕ), rest.all (fun e => decide (e.1 < 2560)) = true → gateZ rest z ≤ ubRow M rest
  | [], _ => by simp [gateZ, ubRow]
  | e :: rest, h => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := gateZ_le hz rest h.2
    unfold gateZ ubRow at *
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    apply add_le_add _ ih
    by_cases ha : e.1 ∈ anc
    · rw [if_pos ha, if_pos ha, mul_one]
    · rw [if_neg ha, if_neg ha]
      exact ubT_ok _ _ _ (hz e.1 h.1)

theorem gateZ_dvd {M : Cls} {z : ℕ → ℤ} (hz : ∀ c, c < 2560 → inIv (cCls M c) (z c)) :
    ∀ rest : List (ℕ × ℕ), rest.all (fun e => decide (e.1 < 2560)) = true → dvRow M rest = true →
      (128 : ℤ) ∣ gateZ rest z
  | [], _, _ => by simp [gateZ]
  | e :: rest, h, hd => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    unfold dvRow at hd
    simp only [List.all_cons, Bool.and_eq_true] at hd
    have ih := gateZ_dvd hz rest h.2 hd.2
    unfold gateZ at *
    rw [List.map_cons, List.sum_cons]
    apply dvd_add _ ih
    have h1 := hd.1
    by_cases ha : e.1 ∈ anc
    · rw [if_pos ha] at h1 ⊢
      rw [mul_one]
      exact Int.dvd_of_emod_eq_zero (by simpa using h1)
    · rw [if_neg ha] at h1 ⊢
      exact dvT_ok h1 (hz e.1 h.1)

/-- the limit of the gate of unit j: 32768 for an AND unit (bit j of A), else 128 -/
def limOf (A j : ℕ) : ℤ := if A.testBit j then 32768 else 128

/-- the bound check of a rest -/
def restOK (M : Cls) (lim : ℤ) (rest : List (ℕ × ℕ)) : Bool :=
  rest.all (fun e => decide (e.1 < 2560)) && dvRow M rest && decide (ubRow M rest ≤ lim)

/-- **the check of one gate row**: it reads a head output column (in H), or passes the bound check, or is one of the listed
rows with a bound within its limit -/
def rowReg (M : Cls) (A H : ℕ) (X : List (List (ℕ × ℕ) × ℤ)) (r : RowSpec) : Bool :=
  r.rest.any (fun e => H.testBit e.1) || restOK M (limOf A r.i) r.rest ||
    X.any fun t => decide (r.rest = t.1) && decide (t.2 ≤ limOf A r.i)

theorem rowReg_sound {M : Cls} {A H : ℕ} {X : List (List (ℕ × ℕ) × ℤ)} {z : ℕ → ℤ}
    (hz : ∀ c, c < 2560 → inIv (cCls M c) (z c)) (hX : ∀ t ∈ X, (128 : ℤ) ∣ gateZ t.1 z ∧ gateZ t.1 z ≤ t.2)
    {r : RowSpec} (h : rowReg M A H X r = true) (hH : r.rest.any (fun e => H.testBit e.1) = false) :
    (128 : ℤ) ∣ gateZ r.rest z ∧ gateZ r.rest z ≤ limOf A r.i := by
  unfold rowReg at h
  rw [hH, Bool.false_or, Bool.or_eq_true] at h
  rcases h with h | h
  · unfold restOK at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨gateZ_dvd hz r.rest h.1.1 h.1.2, (gateZ_le hz r.rest h.1.1).trans h.2⟩
  · obtain ⟨t, ht, h1⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    rw [h1.1]
    exact ⟨(hX t ht).1, (hX t ht).2.trans h1.2⟩

/-! ## The AND units -/

/-- the up row is the single entry 2^-11 at an anchor -/
def upAncRow (r : RowSpec) : Bool :=
  match r.rest with
  | [(c, 14848)] => anc.contains c
  | _ => false

/-- the bit mask of the units whose up row is the single entry 2^-11 at an anchor -/
def ancMask : List RowSpec → ℕ
  | [] => 0
  | r :: l => if upAncRow r then ancMask l ||| (1 <<< r.i) else ancMask l

theorem testBit_ancMask : ∀ (l : List RowSpec) (j : ℕ),
    (ancMask l).testBit j = true → ∃ r ∈ l, r.i = j ∧ upAncRow r = true
  | [], j, h => by simp [ancMask] at h
  | r :: l, j, h => by
    unfold ancMask at h
    by_cases hr : upAncRow r = true
    · rw [if_pos hr, Nat.testBit_or, Bool.or_eq_true, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow] at h
      rcases h with h | h
      · obtain ⟨r', hr', h1, h2⟩ := testBit_ancMask l j h
        exact ⟨r', List.mem_cons_of_mem _ hr', h1, h2⟩
      · exact ⟨r, List.mem_cons_self .., decide_eq_true_iff.mp h, hr⟩
    · rw [if_neg hr] at h
      obtain ⟨r', hr', h1, h2⟩ := testBit_ancMask l j h
      exact ⟨r', List.mem_cons_of_mem _ hr', h1, h2⟩

/-- with sorted up rows, a unit of the mask has the up row 2^-11 at an anchor -/
theorem upCol_of_ancMask {B : BlockData} (hs : sortedI B.u = true) {j : ℕ} (h : (ancMask B.u).testBit j = true) :
    ∃ c0, upCol B j = some c0 ∧ c0 ∈ anc := by
  obtain ⟨r, hr, hi, hu⟩ := testBit_ancMask B.u j h
  have hf := find_self hs r hr
  rw [hi] at hf
  unfold upAncRow at hu
  split at hu
  · rename_i c hrest
    refine ⟨c, ?_, List.elem_iff.mp hu⟩
    unfold upCol restOf
    rw [hf]
    simp only [Option.map_some]
    rw [hrest]
    rfl
  · exact absurd hu (by simp)

/-! ## The head output columns -/

/-- the bit mask of a list of columns -/
def colMask : List ℕ → ℕ
  | [] => 0
  | c :: l => colMask l ||| (1 <<< c)

theorem testBit_colMask : ∀ (l : List ℕ) (c : ℕ), (colMask l).testBit c = true → c ∈ l
  | [], c, h => by simp [colMask] at h
  | a :: l, c, h => by
    unfold colMask at h
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow] at h
    rcases h with h | h
    · exact List.mem_cons_of_mem _ (testBit_colMask l c h)
    · rw [decide_eq_true_iff.mp h]; exact List.mem_cons_self ..

/-! ## The gates and copies of a layer -/

/-- the data facts of the regime check of a layer B, with the classes M before it -/
structure RegData (B : BlockData) (M : Cls) (A H : ℕ) (X : List (List (ℕ × ℕ) × ℤ)) : Prop where
  chk : B.g.all (rowReg M A H X) = true
  su : sortedI B.u = true
  anc : ancMask B.u = A
  head : ∀ c, H.testBit c = true → c ∈ hcols B

/-- **the gate and copy conditions of the regime** of a layer that passes the checks, at a row z of the classes M -/
theorem gate_copy_of_chk {B : BlockData} {M : Cls} {A H : ℕ} {X : List (List (ℕ × ℕ) × ℤ)} (hD : RegData B M A H X)
    {z : ℕ → ℤ} (hz : ∀ c, c < 2560 → inIv (cCls M c) (z c))
    (hX : ∀ t ∈ X, (128 : ℤ) ∣ gateZ t.1 z ∧ gateZ t.1 z ≤ t.2) (j : ℕ) (hj : readsHead B j = false) :
    (gateI B z j = 0 ∨ gateI B z j ≤ -128 ∨ ∃ n : ℤ, 1 ≤ n ∧ n ≤ 256 ∧ gateI B z j = 128 * n) ∧
    ((∀ c0, upCol B j = some c0 → c0 ∉ anc) → gateI B z j = 0 ∨ gateI B z j ≤ -128 ∨ gateI B z j = 128) := by
  unfold gateI
  cases hg : restOf B.g j with
  | none => exact ⟨Or.inl rfl, fun _ => Or.inl rfl⟩
  | some rest =>
    simp only
    unfold restOf at hg
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hg
    have hmem := List.mem_of_find?_eq_some hr
    have hi : r.i = j := by simpa using List.find?_some hr
    have hnh : r.rest.any (fun e => H.testBit e.1) = false := by
      unfold readsHead restOf at hj
      rw [hr] at hj
      simp only [Option.map_some] at hj
      rw [Bool.eq_false_iff]
      intro ha
      obtain ⟨e, he, hb⟩ := List.any_eq_true.mp ha
      have hc := hD.head e.1 hb
      have : r.rest.any (fun e => (hcols B).contains e.1) = true :=
        List.any_eq_true.mpr ⟨e, he, List.elem_iff.mpr hc⟩
      rw [this] at hj
      exact Bool.noConfusion hj
    obtain ⟨hdv, hle⟩ := rowReg_sound hz hX (List.all_eq_true.mp hD.chk r hmem) hnh
    rw [hi] at hle
    obtain ⟨k, hk⟩ := hdv
    rw [hk] at hle ⊢
    constructor
    · unfold limOf at hle
      rcases lt_trichotomy k 0 with h | h | h
      · right; left; omega
      · left; subst h; ring
      · right; right
        refine ⟨k, by omega, ?_, rfl⟩
        split_ifs at hle <;> omega
    · intro hc
      have hA : A.testBit j = false := by
        rw [Bool.eq_false_iff]
        intro hb
        rw [← hD.anc] at hb
        obtain ⟨c0, h1, h2⟩ := upCol_of_ancMask hD.su hb
        exact hc c0 h1 h2
      unfold limOf at hle
      rw [hA] at hle
      simp only [Bool.false_eq_true, if_false] at hle
      rcases lt_trichotomy k 0 with h | h | h
      · right; left; omega
      · left; subst h; ring
      · right; right; omega

/-! ## The new row -/

/-- the bounds of a class -/
def loB : ℕ → ℤ
  | 2 => -1
  | _ => 0

def hiB : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 29
  | 4 => 58
  | _ => 256

theorem inIv_bounds {k : ℕ} {x : ℤ} (h : inIv k x) : loB k ≤ x ∧ x ≤ hiB k := by
  rcases k with _ | _ | _ | _ | _ | k
  · simp only [inIv] at h; subst h; simp [loB, hiB]
  · exact h
  · exact h
  · exact h
  · exact h
  · show 0 ≤ x ∧ x ≤ 256
    rcases h with h | h <;> subst h <;> norm_num

/-- the square bound of a class -/
def sqB : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 841
  | 4 => 3364
  | _ => 65536

theorem sq_le_sqB {k : ℕ} {x : ℤ} (h : inIv k x) : x ^ 2 ≤ sqB k := by
  rcases k with _ | _ | _ | _ | _ | k
  · simp only [inIv] at h; subst h; simp [sqB]
  · obtain ⟨h0, h1⟩ := h; show x ^ 2 ≤ 1; nlinarith
  · obtain ⟨h0, h1⟩ := h; show x ^ 2 ≤ 1; nlinarith
  · obtain ⟨h0, h1⟩ := h; show x ^ 2 ≤ 841; nlinarith
  · obtain ⟨h0, h1⟩ := h; show x ^ 2 ≤ 3364; nlinarith
  · show x ^ 2 ≤ 65536
    rcases h with h | h <;> subst h <;> norm_num

/-- the size check of the new row: classes M before and M' after the layer -/
def smallChk (M M' : Cls) : Bool :=
  (List.range 2560).all fun c =>
    decide (hiB (cCls M' c) ≤ 256 ∧ -256 ≤ loB (cCls M' c) ∧ hiB (cCls M' c) - loB (cCls M c) ≤ 256 ∧
      hiB (cCls M c) - loB (cCls M' c) ≤ 256)

theorem small_of_chk {M M' : Cls} (h : smallChk M M' = true) {z z' : ℕ → ℤ}
    (hz : ∀ c, c < 2560 → inIv (cCls M c) (z c)) (hz' : ∀ c, c < 2560 → inIv (cCls M' c) (z' c)) (c : ℕ) (hc : c < 2560) :
    |z' c| ≤ 256 ∧ |z' c - z c| ≤ 256 := by
  have h1 := List.all_eq_true.mp h c (List.mem_range.mpr hc)
  simp only [decide_eq_true_eq] at h1
  have b := inIv_bounds (hz c hc)
  have b' := inIv_bounds (hz' c hc)
  constructor
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith

/-- the budget check of the new row: the square bounds of the classes M' -/
def budgetChk (M' : Cls) : Bool :=
  decide (((List.range 2560).map fun c => if c ∈ anc then 0 else sqB (cCls M' c)).sum ≤ 9556302)

theorem sum_map_le {l : List ℕ} {f g : ℕ → ℤ} (h : ∀ c ∈ l, f c ≤ g c) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    exact add_le_add (h a (List.mem_cons_self ..)) (ih fun c hc => h c (List.mem_cons_of_mem _ hc))

theorem budget_of_chk {M' : Cls} (h : budgetChk M' = true) {z' : ℕ → ℤ}
    (hz' : ∀ c, c < 2560 → inIv (cCls M' c) (z' c)) : sqI z' ≤ 9556302 := by
  unfold budgetChk at h
  rw [decide_eq_true_eq] at h
  refine le_trans ?_ h
  unfold sqI
  apply sum_map_le
  intro c hc
  have hc' := List.mem_range.mp hc
  split_ifs
  · exact le_rfl
  · exact sq_le_sqB (hz' c hc')

/-- the veto check: every column of the role table lies off the veto's support -/
def vetoChk (vq : ℕ) : Bool := roleTable.all fun e => fld vq e.1 % 32768 == 0

theorem mrow_veto {vq : ℕ} (h : vetoChk vq = true) (w : ℕ → Sym) (l c : ℕ) (hv : fld vq c % 32768 ≠ 0) :
    Mrow w l c = 0 := by
  unfold Mrow
  cases hr : role l c with
  | none => rfl
  | some r =>
    exfalso
    unfold role at hr
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp hr
    have hmem := List.mem_of_find?_eq_some he
    have hp := List.find?_some he
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    have h1 := List.all_eq_true.mp h e hmem
    rw [hp.1] at h1
    simp only [beq_iff_eq] at h1
    exact hv h1

end TM.Parse.Sem
