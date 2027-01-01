/-
TM.Parse.Sem.L13: the units of layers 1-3 at a MARK as 0/1 predicates of the window (lemma P, part P5).  No AND unit of these
layers ever has a sum above its threshold, so each writes 1 exactly when its terms all hold; the counts are counts of places.
-/
import TM.Parse.Sem.Sums

namespace TM.Parse.Sem

open Finset

variable (w : ℕ → Sym)

/-! ## The patterns of layer 1 -/

/-- the five pattern columns of a symbol -/
def patSym (s : Sym) (i : ℕ) : ℤ :=
  bI (s.isN = true) + (if i.testBit 3 then bI (s.bitOf 3 = true) else bI (s.nbitOf 3 = true)) +
    (if i.testBit 2 then bI (s.bitOf 2 = true) else bI (s.nbitOf 2 = true)) +
    (if i.testBit 1 then bI (s.bitOf 1 = true) else bI (s.nbitOf 1 = true)) +
    (if i.testBit 0 then bI (s.bitOf 0 = true) else bI (s.nbitOf 0 = true))

theorem patS_eq (p i : ℕ) : patS w p i = patSym (w p) i := rfl

theorem patSym_le (s : Sym) (i : ℕ) : patSym s i ≤ 5 := by
  unfold patSym
  have h0 := bI_le_one (s.isN = true)
  have h3 := ite_bI_le (i.testBit 3 = true) (s.bitOf 3 = true) (s.nbitOf 3 = true)
  have h2 := ite_bI_le (i.testBit 2 = true) (s.bitOf 2 = true) (s.nbitOf 2 = true)
  have h1 := ite_bI_le (i.testBit 1 = true) (s.bitOf 1 = true) (s.nbitOf 1 = true)
  have h4 := ite_bI_le (i.testBit 0 = true) (s.bitOf 0 = true) (s.nbitOf 0 = true)
  omega

theorem patSym_nonneg (s : Sym) (i : ℕ) : 0 ≤ patSym s i := by
  unfold patSym
  have h0 := bI_nonneg (s.isN = true)
  have h3 := ite_bI_nonneg (i.testBit 3 = true) (s.bitOf 3 = true) (s.nbitOf 3 = true)
  have h2 := ite_bI_nonneg (i.testBit 2 = true) (s.bitOf 2 = true) (s.nbitOf 2 = true)
  have h1 := ite_bI_nonneg (i.testBit 1 = true) (s.bitOf 1 = true) (s.nbitOf 1 = true)
  have h4 := ite_bI_nonneg (i.testBit 0 = true) (s.bitOf 0 = true) (s.nbitOf 0 = true)
  omega

theorem patSym_dig_le (d : Fin 10) (i : ℕ) : patSym (.dig d) i ≤ 4 := by
  unfold patSym
  have h0 : bI ((Sym.dig d).isN = true) = 0 := bI_neg (by simp [Sym.isN, Sym.code])
  have h3 := ite_bI_le (i.testBit 3 = true) ((Sym.dig d).bitOf 3 = true) ((Sym.dig d).nbitOf 3 = true)
  have h2 := ite_bI_le (i.testBit 2 = true) ((Sym.dig d).bitOf 2 = true) ((Sym.dig d).nbitOf 2 = true)
  have h1 := ite_bI_le (i.testBit 1 = true) ((Sym.dig d).bitOf 1 = true) ((Sym.dig d).nbitOf 1 = true)
  have h4 := ite_bI_le (i.testBit 0 = true) ((Sym.dig d).bitOf 0 = true) ((Sym.dig d).nbitOf 0 = true)
  omega

/-- the pattern of the non-digit class i holds exactly at a symbol of that class -/
theorem patSym_five (s : Sym) (i : ℕ) (hi : i < 16) : patSym s i = 5 ↔ s.ndId = some i := by
  cases s with
  | dig d =>
    have h := patSym_dig_le d i
    constructor
    · intro h5; omega
    · intro h5; simp [Sym.ndId, Sym.code] at h5
  | pn n => simp [patSym, Sym.isN, Sym.code, Sym.bitOf, Sym.nbitOf, Sym.ndId, bI]
  | sn n => simp [patSym, Sym.isN, Sym.code, Sym.bitOf, Sym.nbitOf, Sym.ndId, bI]
  | oth => simp [patSym, Sym.isN, Sym.code, Sym.bitOf, Sym.nbitOf, Sym.ndId, bI]
  | sp => interval_cases i <;> decide
  | eq => interval_cases i <;> decide
  | pl => interval_cases i <;> decide
  | mi => interval_cases i <;> decide
  | ti => interval_cases i <;> decide
  | dv => interval_cases i <;> decide
  | fd => interval_cases i <;> decide
  | mo => interval_cases i <;> decide
  | lt => interval_cases i <;> decide
  | gt => interval_cases i <;> decide
  | cm => interval_cases i <;> decide
  | br => interval_cases i <;> decide

theorem ndId_sp (s : Sym) : s.ndId = some 0 ↔ s = .sp := by cases s <;> simp [Sym.ndId, Sym.code]
theorem ndId_eq (s : Sym) : s.ndId = some 1 ↔ s = .eq := by cases s <;> simp [Sym.ndId, Sym.code]
theorem ndId_mi (s : Sym) : s.ndId = some 3 ↔ s = .mi := by cases s <;> simp [Sym.ndId, Sym.code]
theorem ndId_ti (s : Sym) : s.ndId = some 4 ↔ s = .ti := by cases s <;> simp [Sym.ndId, Sym.code]
theorem ndId_dv (s : Sym) : s.ndId = some 5 ↔ s = .dv := by cases s <;> simp [Sym.ndId, Sym.code]
theorem ndId_fd (s : Sym) : s.ndId = some 6 ↔ s = .fd := by cases s <;> simp [Sym.ndId, Sym.code]
theorem ndId_mo (s : Sym) : s.ndId = some 7 ↔ s = .mo := by cases s <;> simp [Sym.ndId, Sym.code]
theorem ndId_lt (s : Sym) : s.ndId = some 8 ↔ s = .lt := by cases s <;> simp [Sym.ndId, Sym.code]
theorem ndId_gt (s : Sym) : s.ndId = some 9 ↔ s = .gt := by cases s <;> simp [Sym.ndId, Sym.code]
theorem ndId_cm (s : Sym) : s.ndId = some 10 ↔ s = .cm := by cases s <;> simp [Sym.ndId, Sym.code]

/-- the pattern at place p as the symbol there -/
theorem patS_five_iff (p i : ℕ) (hi : i < 16) : patS w p i = 5 ↔ (w p).ndId = some i :=
  patSym_five (w p) i hi

/-- N + D at a place: a skeleton symbol -/
theorem vN_add_vD (p : ℕ) : vN w p + vD w p = bI ((w p).isSk = true) := by
  unfold vN vD
  cases w p <;> simp [bI, Sym.isN, Sym.isDig, Sym.isSk, Sym.code]

/-- the digit 0: D and the four clear bits -/
theorem zero_pat (p : ℕ) : vD w p + vNB w p 3 + vNB w p 2 + vNB w p 1 + vNB w p 0 ≤ 5 ∧
    (vD w p + vNB w p 3 + vNB w p 2 + vNB w p 1 + vNB w p 0 = 5 ↔ w p = .dig 0) := by
  unfold vD vNB
  cases h : w p with
  | dig d =>
    fin_cases d <;> simp [bI, Sym.isDig, Sym.nbitOf, Sym.code] <;> decide
  | _ => simp [bI, Sym.isDig, Sym.nbitOf, Sym.code] <;> decide

/-! ## Layer 2 -/

/-- the line starts at place k: a break at k + 1 and none at 1..k -/
def isStart (k : ℕ) : Prop := w (k + 1) = .br ∧ ∀ q ∈ Icc 1 k, w q ≠ .br

instance (k : ℕ) : Decidable (isStart w k) := by unfold isStart; infer_instance

theorem isStart_unique {k k' : ℕ} (h : isStart w k) (h' : isStart w k') : k = k' := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact h'.2 (k + 1) (mem_Icc.2 ⟨by omega, by omega⟩) h.1
  · exact h.2 (k' + 1) (mem_Icc.2 ⟨by omega, by omega⟩) h'.1

theorem bk_eq (k : ℕ) : bk w k = bI (isStart w k) := by
  unfold bk
  have h1 : vBR w (k + 1) ≤ 1 := bI_le_one _
  have h2 : 0 ≤ sumP (vBR w) 1 k := sumP_bI_nonneg (fun q => w q = .br) 1 k
  rw [andOut_bI (by omega)]
  apply bI_congr
  have hz := sumP_bI_zero (fun q => w q = .br) 1 k
  constructor
  · intro h
    have hb : vBR w (k + 1) = 1 := by omega
    have hs : sumP (vBR w) 1 k = 0 := by omega
    exact ⟨bI_eq_one.1 hb, hz.1 hs⟩
  · rintro ⟨hb, hs⟩
    have e1 : vBR w (k + 1) = 1 := bI_pos hb
    have e2 : sumP (vBR w) 1 k = 0 := hz.2 hs
    omega

/-- the line starts at k' >= p + 2 (place p lies in the line's body: after the first sign) -/
def inBody (p : ℕ) : Prop := ∃ k ∈ Icc (p + 2) 31, isStart w k

instance (p : ℕ) : Decidable (inBody w p) := by unfold inBody; infer_instance

theorem body_eq (p : ℕ) : body w p = bI (inBody w p) :=
  (sumP_unique_of _ (isStart w) _ _ (fun k _ => bk_eq w k) (fun _ _ _ _ h h' => isStart_unique w h h')).trans
    (bI_congr Iff.rfl)

/-- the digits at places a..b -/
def digs (a b : ℕ) : Prop := ∀ q ∈ Icc a b, (w q).isDig = true

instance (a b : ℕ) : Decidable (digs w a b) := by unfold digs; infer_instance

theorem sumD_le (a b : ℕ) : sumP (vD w) a b ≤ ((b + 1 - a : ℕ) : ℤ) := sumP_bI_le (fun q => (w q).isDig = true) a b

theorem sumD_nonneg (a b : ℕ) : 0 ≤ sumP (vD w) a b := sumP_bI_nonneg (fun q => (w q).isDig = true) a b

theorem sumD_all (a b : ℕ) : sumP (vD w) a b = ((b + 1 - a : ℕ) : ℤ) ↔ digs w a b :=
  sumP_bI_all (fun q => (w q).isDig = true) a b

/-- digits at a..b, in the form with the count b + 1 - a written out -/
theorem sumD_le' (a b n : ℕ) (hn : b + 1 - a = n) : sumP (vD w) a b ≤ (n : ℤ) := by
  have := sumD_le w a b; rw [hn] at this; exact this

theorem sumD_all' (a b n : ℕ) (hn : b + 1 - a = n) : sumP (vD w) a b = (n : ℤ) ↔ digs w a b := by
  have := sumD_all w a b; rw [hn] at this; exact this

theorem run_eq (r : ℕ) : run w r = bI (digs w 1 r) := by
  unfold run
  rw [andOut_bI (sumD_le' w 1 r r (by omega))]
  exact bI_congr (sumD_all' w 1 r r (by omega))

/-- DIVR[c]: digits at 1..c-2, the space at c-1, the comma at c -/
def divrP (c : ℕ) : Prop := digs w 1 (c - 2) ∧ w (c - 1) = .sp ∧ w c = .cm

instance (c : ℕ) : Decidable (divrP w c) := by unfold divrP; infer_instance

theorem divr_eq (c : ℕ) : divr w c = bI (divrP w c) := by
  unfold divr
  have hle := sumD_le' w 1 (c - 2) (c - 2) (by omega)
  have p1 := patSym_le (w (c - 1)) 0
  have p2 := patSym_le (w c) 10
  rw [patS_eq, patS_eq, andOut_bI (by omega)]
  apply bI_congr
  have hall := sumD_all' w 1 (c - 2) (c - 2) (by omega)
  have f1 := patSym_five (w (c - 1)) 0 (by norm_num)
  have f2 := patSym_five (w c) 10 (by norm_num)
  rw [ndId_sp] at f1
  rw [ndId_cm] at f2
  constructor
  · intro h
    exact ⟨hall.1 (by omega), f1.1 (by omega), f2.1 (by omega)⟩
  · rintro ⟨h1, h2, h3⟩
    have := hall.2 h1
    have := f1.2 h2
    have := f2.2 h3
    omega

theorem divrP_unique {c c' : ℕ} (hc : 3 ≤ c) (hc' : 3 ≤ c') (h : divrP w c) (h' : divrP w c') : c = c' := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · by_cases hle : c ≤ c' - 2
    · have := h'.1 c (mem_Icc.2 ⟨by omega, hle⟩)
      rw [h.2.2] at this
      simp [Sym.isDig] at this
    · have e : c = c' - 1 := by omega
      have := h'.2.1
      rw [← e, h.2.2] at this
      simp at this
  · by_cases hle : c' ≤ c - 2
    · have := h.1 c' (mem_Icc.2 ⟨by omega, hle⟩)
      rw [h'.2.2] at this
      simp [Sym.isDig] at this
    · have e : c' = c - 1 := by omega
      have := h.2.1
      rw [← e, h'.2.2] at this
      simp at this

/-- some DIVR holds -/
def divrEx : Prop := ∃ c ∈ Icc 3 11, divrP w c

instance : Decidable (divrEx w) := by unfold divrEx; infer_instance

theorem divrAll_eq : divrAll w = bI (divrEx w) :=
  (sumP_unique_of _ (divrP w) _ _ (fun c _ => divr_eq w c)
    (fun c hc c' hc' h h' => divrP_unique w (mem_Icc.1 hc).1 (mem_Icc.1 hc').1 h h')).trans (bI_congr Iff.rfl)

/-! ## Layer 3 -/

/-- OPm[q]: an operator at q inside the body -/
def opmP (q : ℕ) : Prop := (w q).isOp = true ∧ inBody w q

instance (q : ℕ) : Decidable (opmP w q) := by unfold opmP; infer_instance

theorem opm_eq (q : ℕ) : opm w q = bI (opmP w q) := by
  unfold opm
  rw [body_eq]
  have h1 := bI_le_one ((w q).isOp = true)
  have h2 := bI_le_one (inBody w q)
  rw [andOut_bI (by unfold vOP; omega)]
  apply bI_congr
  have a1 := bI_nonneg ((w q).isOp = true)
  have a2 := bI_nonneg (inBody w q)
  constructor
  · intro h
    exact ⟨bI_eq_one.1 (by unfold vOP at h; omega), bI_eq_one.1 (by unfold vOP at h; omega)⟩
  · rintro ⟨h1, h2⟩
    unfold vOP
    rw [bI_pos h1, bI_pos h2]
    norm_num

/-- an AND unit over Bk[k] and the pattern of class i at k - 1 -/
theorem bkPat_eq (k i : ℕ) (hi : i < 16) :
    andOut (bk w k + patS w (k - 1) i) 6 = bI (isStart w k ∧ (w (k - 1)).ndId = some i) := by
  rw [bk_eq, patS_eq]
  have h1 := bI_le_one (isStart w k)
  have h0 := bI_nonneg (isStart w k)
  have p1 := patSym_le (w (k - 1)) i
  rw [andOut_bI (by omega)]
  apply bI_congr
  have f := patSym_five (w (k - 1)) i hi
  constructor
  · intro h
    exact ⟨bI_eq_one.1 (by omega), f.1 (by omega)⟩
  · rintro ⟨ha, hb⟩
    rw [bI_pos ha, f.2 hb]
    norm_num

/-- DF: the first sign is ␣= and the line has at least four tokens -/
def dfP : Prop := ∃ k ∈ Icc 4 31, isStart w k ∧ w (k - 1) = .eq

instance : Decidable (dfP w) := by unfold dfP; infer_instance

/-- S0EQ: the first sign is ␣= -/
def s0eqP : Prop := ∃ k ∈ Icc 3 31, isStart w k ∧ w (k - 1) = .eq

instance : Decidable (s0eqP w) := by unfold s0eqP; infer_instance

theorem df_eq : df w = bI (dfP w) := by
  unfold df
  refine (sumP_unique_of _ (fun k => isStart w k ∧ w (k - 1) = .eq) _ _ (fun k _ => ?_)
    (fun _ _ _ _ h h' => isStart_unique w h.1 h'.1)).trans (bI_congr Iff.rfl)
  rw [bkPat_eq w k 1 (by norm_num)]
  exact bI_congr (by rw [ndId_eq])

theorem s0eq_eq : s0eq w = bI (s0eqP w) := by
  unfold s0eq
  refine (sumP_unique_of _ (fun k => isStart w k ∧ w (k - 1) = .eq) _ _ (fun k _ => ?_)
    (fun _ _ _ _ h h' => isStart_unique w h.1 h'.1)).trans (bI_congr Iff.rfl)
  rw [bkPat_eq w k 1 (by norm_num)]
  exact bI_congr (by rw [ndId_eq])

/-- a line start exists -/
def startEx : Prop := ∃ k ∈ Icc 1 31, isStart w k

instance : Decidable (startEx w) := by unfold startEx; infer_instance

theorem d0def_eq : d0def w = bI (¬ startEx w) := by
  unfold d0def
  have hs : sumP (bk w) 1 31 = bI (startEx w) :=
    (sumP_unique_of _ (isStart w) _ _ (fun k _ => bk_eq w k) (fun _ _ _ _ h h' => isStart_unique w h h')).trans
      (bI_congr Iff.rfl)
  rw [hs]
  have h0 := bI_nonneg (startEx w)
  rw [andOut_bI (by omega), bI_not]
  have h1 := bI_le_one (startEx w)
  by_cases h : startEx w
  · rw [bI_pos h, bI_neg (by norm_num)]; norm_num
  · rw [bI_neg h, bI_pos (by norm_num)]; norm_num

theorem v1a_eq (j b : ℕ) :
    v1a w j b = bI (digs w 1 (j + 1) ∧ (w (j + 1)).bitOf b = true ∧ ¬ divrEx w) := by
  unfold v1a
  rw [run_eq, divrAll_eq]
  have h1 := bI_le_one (digs w 1 (j + 1))
  have h2 := bI_le_one ((w (j + 1)).bitOf b = true)
  have h3 := bI_nonneg (divrEx w)
  rw [andOut_bI (by unfold vB; omega)]
  apply bI_congr
  have a1 := bI_nonneg (digs w 1 (j + 1))
  have a2 := bI_nonneg ((w (j + 1)).bitOf b = true)
  have a3 := bI_le_one (divrEx w)
  constructor
  · intro h
    unfold vB at h
    exact ⟨bI_eq_one.1 (by omega), bI_eq_one.1 (by omega), bI_eq_zero.1 (by omega)⟩
  · rintro ⟨x, y, z⟩
    unfold vB
    rw [bI_pos x, bI_pos y, bI_neg z]
    norm_num

theorem v2a_eq (j b : ℕ) :
    v2a w j b = bI (digs w 1 (j + 1) ∧ (w (j + 1)).bitOf b = true ∧ divrEx w) := by
  unfold v2a
  rw [run_eq, divrAll_eq]
  have h1 := bI_le_one (digs w 1 (j + 1))
  have h2 := bI_le_one ((w (j + 1)).bitOf b = true)
  have h3 := bI_le_one (divrEx w)
  rw [andOut_bI (by unfold vB; omega)]
  apply bI_congr
  have a1 := bI_nonneg (digs w 1 (j + 1))
  have a2 := bI_nonneg ((w (j + 1)).bitOf b = true)
  have a3 := bI_nonneg (divrEx w)
  constructor
  · intro h
    unfold vB at h
    exact ⟨bI_eq_one.1 (by omega), bI_eq_one.1 (by omega), bI_eq_one.1 (by omega)⟩
  · rintro ⟨x, y, z⟩
    unfold vB
    rw [bI_pos x, bI_pos y, bI_pos z]
    norm_num

theorem v1b_eq (j b c : ℕ) :
    v1b w j b c = bI (divrP w c ∧ (w (c + 1 + j)).bitOf b = true ∧ digs w (c + 1) (c + 1 + j)) := by
  unfold v1b
  rw [divr_eq]
  have h1 := bI_le_one (divrP w c)
  have h2 := bI_le_one ((w (c + 1 + j)).bitOf b = true)
  have h3 := sumD_le' w (c + 1) (c + 1 + j) (j + 1) (by omega)
  rw [andOut_bI (by unfold vB; push_cast at h3 ⊢; omega)]
  apply bI_congr
  have a1 := bI_nonneg (divrP w c)
  have a2 := bI_nonneg ((w (c + 1 + j)).bitOf b = true)
  have hall := sumD_all' w (c + 1) (c + 1 + j) (j + 1) (by omega)
  constructor
  · intro h
    unfold vB at h
    push_cast at h h3 hall
    exact ⟨bI_eq_one.1 (by omega), bI_eq_one.1 (by omega), hall.1 (by omega)⟩
  · rintro ⟨x, y, z⟩
    unfold vB
    rw [bI_pos x, bI_pos y, hall.2 z]
    push_cast
    ring

/-- some V1 unit of the value in front of the comma -/
def v1bEx (j b : ℕ) : Prop :=
  ∃ c ∈ Icc 3 11, c + 1 + j ≤ 32 ∧ divrP w c ∧ (w (c + 1 + j)).bitOf b = true ∧ digs w (c + 1) (c + 1 + j)

instance (j b : ℕ) : Decidable (v1bEx w j b) := by unfold v1bEx; infer_instance

/-- the V1 bit of layer 3 -/
def v1L3P (j b : ℕ) : Prop := (digs w 1 (j + 1) ∧ (w (j + 1)).bitOf b = true ∧ ¬ divrEx w) ∨ v1bEx w j b

instance (j b : ℕ) : Decidable (v1L3P w j b) := by unfold v1L3P; infer_instance

theorem v1L3_eq (j b : ℕ) : v1L3 w j b = bI (v1L3P w j b) := by
  unfold v1L3 v1L3P
  have hs : (∑ c ∈ Icc 3 11, (if c + 1 + j ≤ 32 then v1b w j b c else 0)) = bI (v1bEx w j b) := by
    refine (sumP_unique_of _ (fun c => c + 1 + j ≤ 32 ∧ divrP w c ∧ (w (c + 1 + j)).bitOf b = true ∧
      digs w (c + 1) (c + 1 + j)) _ _ (fun c _ => ?_) (fun c hc c' hc' h h' =>
        divrP_unique w (mem_Icc.1 hc).1 (mem_Icc.1 hc').1 h.2.1 h'.2.1)).trans (bI_congr Iff.rfl)
    by_cases hc : c + 1 + j ≤ 32
    · rw [if_pos hc, v1b_eq]
      exact bI_congr ⟨fun h => ⟨hc, h⟩, fun h => h.2⟩
    · rw [if_neg hc, bI_neg (fun h => hc h.1)]
  rw [hs, v1a_eq]
  symm
  apply bI_or
  rintro ⟨⟨_, _, hn⟩, c, hc, _, hd, _⟩
  exact hn ⟨c, hc, hd⟩

/-- E1: digits at 1..n, the space at n + 1, ␣= at n + 2 -/
def e1P (n : ℕ) : Prop := digs w 1 n ∧ w (n + 1) = .sp ∧ w (n + 2) = .eq

instance (n : ℕ) : Decidable (e1P w n) := by unfold e1P; infer_instance

/-- E1 for some n -/
def e1Ex : Prop := ∃ n ∈ Icc 1 9, e1P w n

instance : Decidable (e1Ex w) := by unfold e1Ex; infer_instance

theorem e1P_unique {n n' : ℕ} (h : e1P w n) (h' : e1P w n') : n = n' := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have := h'.1 (n + 1) (mem_Icc.2 ⟨by omega, by omega⟩)
    rw [h.2.1] at this
    simp [Sym.isDig] at this
  · have := h.1 (n' + 1) (mem_Icc.2 ⟨by omega, by omega⟩)
    rw [h'.2.1] at this
    simp [Sym.isDig] at this

/-- an AND unit over the digits a..b, the space at sp' and the pattern of class i at pt -/
theorem digSpPat_eq (a b sp' pt i : ℕ) (hi : i < 16) (m : ℕ) (hm : b + 1 - a = m) (N : ℕ) (hN : N = m + 6) :
    andOut (sumP (vD w) a b + vSP w sp' + patS w pt i) (N : ℤ) =
      bI (digs w a b ∧ w sp' = .sp ∧ (w pt).ndId = some i) := by
  have h1 := sumD_le' w a b m hm
  have h2 := bI_le_one (w sp' = .sp)
  have h3 := patSym_le (w pt) i
  rw [patS_eq, hN, andOut_bI (by unfold vSP; push_cast; omega)]
  apply bI_congr
  have hall := sumD_all' w a b m hm
  have f := patSym_five (w pt) i hi
  have a2 := bI_nonneg (w sp' = .sp)
  constructor
  · intro h
    unfold vSP at h
    push_cast at h
    exact ⟨hall.1 (by omega), bI_eq_one.1 (by omega), f.1 (by omega)⟩
  · rintro ⟨x, y, z⟩
    unfold vSP
    rw [hall.2 x, bI_pos y, f.2 z]
    push_cast
    ring

theorem e1_eq : e1 w = bI (e1Ex w) := by
  unfold e1
  refine (sumP_unique_of _ (e1P w) _ _ (fun n _ => ?_) (fun _ _ _ _ h h' => e1P_unique w h h')).trans
    (bI_congr Iff.rfl)
  rw [digSpPat_eq w 1 n (n + 1) (n + 2) 1 (by norm_num) n (by omega) (n + 6) rfl]
  exact bI_congr (by unfold e1P; rw [ndId_eq])

/-- E2 with the comma at c and a digits in front of it -/
def e2P (c a : ℕ) : Prop := divrP w c ∧ digs w (c + 1) (c + a) ∧ w (c + a + 1) = .sp ∧ w (c + a + 2) = .eq

instance (c a : ℕ) : Decidable (e2P w c a) := by unfold e2P; infer_instance

theorem e2u_eq (c a : ℕ) : e2u w c a = bI (e2P w c a) := by
  unfold e2u
  rw [divr_eq]
  have h0 := bI_le_one (divrP w c)
  have h1 := sumD_le' w (c + 1) (c + a) a (by omega)
  have h2 := bI_le_one (w (c + a + 1) = .sp)
  have h3 := patSym_le (w (c + a + 2)) 1
  rw [patS_eq, andOut_bI (by unfold vSP; push_cast; omega)]
  apply bI_congr
  have hall := sumD_all' w (c + 1) (c + a) a (by omega)
  have f := patSym_five (w (c + a + 2)) 1 (by norm_num)
  rw [ndId_eq] at f
  have a0 := bI_nonneg (divrP w c)
  have a2 := bI_nonneg (w (c + a + 1) = .sp)
  constructor
  · intro h
    unfold vSP at h
    push_cast at h
    exact ⟨bI_eq_one.1 (by omega), hall.1 (by omega), bI_eq_one.1 (by omega), f.1 (by omega)⟩
  · rintro ⟨x, y, z, u⟩
    unfold vSP
    rw [bI_pos x, hall.2 y, bI_pos z, f.2 u]
    push_cast
    ring

theorem e2P_unique {c a c' a' : ℕ} (hc : 3 ≤ c) (hc' : 3 ≤ c') (h : e2P w c a) (h' : e2P w c' a') : c = c' ∧ a = a' := by
  have e := divrP_unique w hc hc' h.1 h'.1
  subst e
  refine ⟨rfl, ?_⟩
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have := h'.2.1 (c + a + 1) (mem_Icc.2 ⟨by omega, by omega⟩)
    rw [h.2.2.1] at this
    simp [Sym.isDig] at this
  · have := h.2.1 (c + a' + 1) (mem_Icc.2 ⟨by omega, by omega⟩)
    rw [h'.2.2.1] at this
    simp [Sym.isDig] at this

/-- E2 at the comma c, for some digit count -/
def e2c (c : ℕ) : Prop := ∃ a ∈ Icc 1 9, c + a + 2 ≤ 31 ∧ e2P w c a

instance (c : ℕ) : Decidable (e2c w c) := by unfold e2c; infer_instance

/-- E2 holds for some comma place and digit count -/
def e2Ex : Prop := ∃ c ∈ Icc 3 11, e2c w c

instance : Decidable (e2Ex w) := by unfold e2Ex; infer_instance

theorem e2_eq : e2 w = bI (e2Ex w) := by
  unfold e2
  have hin : ∀ c ∈ Icc 3 11, (∑ a ∈ Icc 1 9, (if c + a + 2 ≤ 31 then e2u w c a else 0)) = bI (e2c w c) := by
    intro c hc
    refine (sumP_unique_of _ (fun a => c + a + 2 ≤ 31 ∧ e2P w c a) _ _ (fun a _ => ?_)
      (fun a _ a' _ h h' => (e2P_unique w (mem_Icc.1 hc).1 (mem_Icc.1 hc).1 h.2 h'.2).2)).trans (bI_congr Iff.rfl)
    by_cases ha : c + a + 2 ≤ 31
    · rw [if_pos ha, e2u_eq]
      exact bI_congr ⟨fun h => ⟨ha, h⟩, fun h => h.2⟩
    · rw [if_neg ha, bI_neg (fun h => ha h.1)]
  refine (sumP_unique_of _ (e2c w) _ _ hin ?_).trans (bI_congr Iff.rfl)
  rintro c hc c' hc' ⟨a, _, _, h⟩ ⟨a', _, _, h'⟩
  exact (e2P_unique w (mem_Icc.1 hc).1 (mem_Icc.1 hc').1 h h').1

/-- the n-digit form NAME sid ␣ d^n -/
def formNP (sid n : ℕ) : Prop := isStart w (n + 3) ∧ digs w 1 n ∧ w (n + 1) = .sp ∧ (w (n + 2)).ndId = some sid

instance (sid n : ℕ) : Decidable (formNP w sid n) := by unfold formNP; infer_instance

theorem formN_eq (sid n : ℕ) (hs : sid < 16) : formN w sid n = bI (formNP w sid n) := by
  unfold formN
  rw [bk_eq]
  have h0 := bI_le_one (isStart w (n + 3))
  have h1 := sumD_le' w 1 n n (by omega)
  have h2 := bI_le_one (w (n + 1) = .sp)
  have h3 := patSym_le (w (n + 2)) sid
  rw [patS_eq, andOut_bI (by unfold vSP; push_cast; omega)]
  apply bI_congr
  have hall := sumD_all' w 1 n n (by omega)
  have f := patSym_five (w (n + 2)) sid hs
  have a0 := bI_nonneg (isStart w (n + 3))
  have a2 := bI_nonneg (w (n + 1) = .sp)
  constructor
  · intro h
    unfold vSP at h
    push_cast at h
    exact ⟨bI_eq_one.1 (by omega), hall.1 (by omega), bI_eq_one.1 (by omega), f.1 (by omega)⟩
  · rintro ⟨x, y, z, u⟩
    unfold vSP
    rw [bI_pos x, hall.2 y, bI_pos z, f.2 u]
    push_cast
    ring

/-- the three-token form NAME sid X, X no skeleton token -/
def form3P (sid : ℕ) : Prop := isStart w 3 ∧ (w 2).ndId = some sid ∧ (w 1).isSk = false

instance (sid : ℕ) : Decidable (form3P w sid) := by unfold form3P; infer_instance

/-- 1 - N - D: no skeleton symbol -/
theorem noSk_eq (p : ℕ) : 1 - vN w p - vD w p = bI ((w p).isSk = false) := by
  have h := vN_add_vD w p
  have e : bI ((w p).isSk = false) = 1 - bI ((w p).isSk = true) := by
    rw [← bI_not]; exact bI_congr (by simp)
  rw [e, ← h]; ring

theorem form3_eq (sid : ℕ) (hs : sid < 16) : form3 w sid = bI (form3P w sid) := by
  unfold form3
  rw [bk_eq, noSk_eq, patS_eq]
  have h0 := bI_le_one (isStart w 3)
  have h3 := patSym_le (w 2) sid
  have h4 := bI_le_one ((w 1).isSk = false)
  rw [andOut_bI (by omega)]
  apply bI_congr
  have f := patSym_five (w 2) sid hs
  have a0 := bI_nonneg (isStart w 3)
  have a4 := bI_nonneg ((w 1).isSk = false)
  constructor
  · intro h
    exact ⟨bI_eq_one.1 (by omega), f.1 (by omega), bI_eq_one.1 (by omega)⟩
  · rintro ⟨x, y, z⟩
    rw [bI_pos x, f.2 y, bI_pos z]
    norm_num

theorem formNP_unique {sid sid' n n' : ℕ} (h : formNP w sid n) (h' : formNP w sid' n') : n = n' := by
  have := isStart_unique w h.1 h'.1
  omega

/-- the n-digit form with class sid for some n -/
def formNEx (sid : ℕ) : Prop := ∃ n ∈ Icc 1 9, formNP w sid n

instance (sid : ℕ) : Decidable (formNEx w sid) := by unfold formNEx; infer_instance

theorem sumFormN_eq (sid : ℕ) (hs : sid < 16) : sumP (formN w sid) 1 9 = bI (formNEx w sid) :=
  (sumP_unique_of _ (formNP w sid) _ _ (fun n _ => formN_eq w sid n hs)
    (fun _ _ _ _ h h' => formNP_unique w h h')).trans (bI_congr Iff.rfl)

theorem fGiven_eq : fGiven w = bI (formNEx w 1) := sumFormN_eq w 1 (by norm_num)

theorem formNEx_form3P {sid sid' : ℕ} (h : formNEx w sid) (h' : form3P w sid') : False := by
  obtain ⟨n, hn, hf⟩ := h
  have := isStart_unique w hf.1 h'.1
  have := (mem_Icc.1 hn).1
  omega

/-- form < after layer 3 -/
def fLtP : Prop := formNEx w 8 ∨ form3P w 8

instance : Decidable (fLtP w) := by unfold fLtP; infer_instance

/-- form > after layer 3 -/
def fGtP : Prop := formNEx w 9 ∨ form3P w 9

instance : Decidable (fGtP w) := by unfold fGtP; infer_instance

theorem fLt_eq : fLt w = bI (fLtP w) := by
  unfold fLt fLtP
  rw [form3_eq w 8 (by norm_num), sumFormN_eq w 8 (by norm_num)]
  symm
  exact bI_or (fun ⟨h, h'⟩ => formNEx_form3P w h h')

theorem fGt_eq : fGt w = bI (fGtP w) := by
  unfold fGt fGtP
  rw [form3_eq w 9 (by norm_num), sumFormN_eq w 9 (by norm_num)]
  symm
  exact bI_or (fun ⟨h, h'⟩ => formNEx_form3P w h h')

theorem fEq_eq : fEq w = bI (form3P w 1) := form3_eq w 1 (by norm_num)

end TM.Parse.Sem
