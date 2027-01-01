/-
TM.Parse.Sem.L3b: the counts of layer 3 (signs of the body, bad neighbours) and VEND, as predicates of the window (lemma P,
part P5).
-/
import TM.Parse.Sem.L13

namespace TM.Parse.Sem

open Finset

variable (w : ℕ → Sym)

/-! ## One-place facts -/

theorem nd_sub_sp (p : ℕ) : vN w p + vD w p - vSP w p = bI ((w p).isSk = true ∧ w p ≠ .sp) := by
  unfold vN vD vSP
  cases w p <;> simp [bI, Sym.isN, Sym.isDig, Sym.isSk, Sym.code]

theorem one_sub_d (p : ℕ) : 1 - vD w p = bI ((w p).isDig = false) := by
  unfold vD
  cases w p <;> simp [bI, Sym.isDig]

theorem bp3_term (p : ℕ) : 1 + vSP w p - vN w p - vD w p = bI (w p = .sp ∨ (w p).isSk = false) := by
  unfold vN vD vSP
  cases w p <;> simp [bI, Sym.isN, Sym.isDig, Sym.isSk, Sym.code]

theorem bp4_term (p : ℕ) : 1 + vSP w p - vN w p = bI (w p = .sp ∨ (w p).isN = false) := by
  unfold vN vSP
  cases w p <;> simp [bI, Sym.isN, Sym.code]

theorem one_sub_sp (p : ℕ) : 1 - vSP w p = bI (w p ≠ .sp) := by
  unfold vSP
  by_cases h : w p = .sp <;> simp [bI, h]

/-! ## A general AND unit over four 0/1 terms and a pattern -/

theorem and3_eq {a b c : ℤ} {A B C : Prop} [Decidable A] [Decidable B] [Decidable C]
    (ha : a = bI A) (hb : b = bI B) (hc : c = bI C) : andOut (a + b + c) 3 = bI (A ∧ B ∧ C) := by
  subst ha hb hc
  have h1 := bI_le_one A
  have h2 := bI_le_one B
  have h3 := bI_le_one C
  have g1 := bI_nonneg A
  have g2 := bI_nonneg B
  have g3 := bI_nonneg C
  rw [andOut_bI (by omega)]
  apply bI_congr
  constructor
  · intro h
    exact ⟨bI_eq_one.1 (by omega), bI_eq_one.1 (by omega), bI_eq_one.1 (by omega)⟩
  · rintro ⟨x, y, z⟩
    rw [bI_pos x, bI_pos y, bI_pos z]; norm_num

/-- an AND unit over a 0/1 term, a pattern (5 columns) and a 0/1 term -/
theorem and1p1_eq {a c : ℤ} {A C : Prop} [Decidable A] [Decidable C] (s : Sym) (i : ℕ) (hi : i < 16)
    (ha : a = bI A) (hc : c = bI C) : andOut (a + patSym s i + c) 7 = bI (A ∧ s.ndId = some i ∧ C) := by
  subst ha hc
  have h1 := bI_le_one A
  have h3 := bI_le_one C
  have g1 := bI_nonneg A
  have g3 := bI_nonneg C
  have p := patSym_le s i
  have f := patSym_five s i hi
  rw [andOut_bI (by omega)]
  apply bI_congr
  constructor
  · intro h
    exact ⟨bI_eq_one.1 (by omega), f.1 (by omega), bI_eq_one.1 (by omega)⟩
  · rintro ⟨x, y, z⟩
    rw [bI_pos x, f.2 y, bI_pos z]; norm_num

/-! ## The counts of the body's signs -/

/-- place p is in the body and holds the non-digit class i -/
def cntP (i p : ℕ) : Prop := inBody w p ∧ (w p).ndId = some i

instance (i p : ℕ) : Decidable (cntP w i p) := by unfold cntP; infer_instance

theorem cnt_eq (i : ℕ) (hi : i < 16) : cnt w i = (((Icc 1 29).filter (cntP w i)).card : ℤ) := by
  unfold cnt
  refine sumP_count_of _ (cntP w i) _ _ (fun p _ => ?_)
  rw [body_eq, patS_eq]
  have h1 := bI_le_one (inBody w p)
  have g1 := bI_nonneg (inBody w p)
  have p1 := patSym_le (w p) i
  have f := patSym_five (w p) i hi
  rw [andOut_bI (by omega)]
  apply bI_congr
  constructor
  · intro h
    exact ⟨bI_eq_one.1 (by omega), f.1 (by omega)⟩
  · rintro ⟨x, y⟩
    rw [bI_pos x, f.2 y]; norm_num

theorem cnt_nonneg (i : ℕ) (hi : i < 16) : 0 ≤ cnt w i := by rw [cnt_eq w i hi]; positivity

/-! ## The bad neighbours -/

/-- BP1 at p: a sign at p + 1 followed by a skeleton symbol that is not the space -/
def bp1P (p : ℕ) : Prop := inBody w p ∧ (w (p + 1)).isSg = true ∧ ((w p).isSk = true ∧ w p ≠ .sp)
/-- BP2 at p: the space at p + 1 followed by a non-digit -/
def bp2P (p : ℕ) : Prop := inBody w p ∧ w (p + 1) = .sp ∧ (w p).isDig = false
/-- BP3 at p: a digit at p + 1 followed by the space or a non-skeleton symbol -/
def bp3P (p : ℕ) : Prop := inBody w p ∧ (w (p + 1)).isDig = true ∧ (w p = .sp ∨ (w p).isSk = false)
/-- BP4 at p: a non-skeleton symbol at p + 1 followed by a digit, the space or a non-skeleton symbol -/
def bp4P (p : ℕ) : Prop := inBody w p ∧ (w (p + 1)).isSk = false ∧ (w p = .sp ∨ (w p).isN = false)
/-- BP5 at p: the comma at p + 1 followed by a symbol that is not the space -/
def bp5P (p : ℕ) : Prop := inBody w p ∧ w (p + 1) = .cm ∧ w p ≠ .sp
/-- BP6 at p: the comma at p behind a non-digit at p + 1 -/
def bp6P (p : ℕ) : Prop := inBody w p ∧ w p = .cm ∧ (w (p + 1)).isDig = false
/-- BP7 at p: the space at p + 1, the digit 0 at p, a digit at p - 1 -/
def bp7P (p : ℕ) : Prop := inBody w p ∧ w (p + 1) = .sp ∧ w p = .dig 0 ∧ (w (p - 1)).isDig = true
/-- BP8 at p: ten digits at p..p+9 inside the line (the line starts at p + 10 or later) -/
def bp8P (p : ℕ) : Prop := inBody w (p + 8) ∧ digs w p (p + 9)

instance (p : ℕ) : Decidable (bp1P w p) := by unfold bp1P; infer_instance
instance (p : ℕ) : Decidable (bp2P w p) := by unfold bp2P; infer_instance
instance (p : ℕ) : Decidable (bp3P w p) := by unfold bp3P; infer_instance
instance (p : ℕ) : Decidable (bp4P w p) := by unfold bp4P; infer_instance
instance (p : ℕ) : Decidable (bp5P w p) := by unfold bp5P; infer_instance
instance (p : ℕ) : Decidable (bp6P w p) := by unfold bp6P; infer_instance
instance (p : ℕ) : Decidable (bp7P w p) := by unfold bp7P; infer_instance
instance (p : ℕ) : Decidable (bp8P w p) := by unfold bp8P; infer_instance

theorem bp1_eq : bp1 w = (((Icc 1 29).filter (bp1P w)).card : ℤ) := by
  unfold bp1
  refine sumP_count_of _ (bp1P w) _ _ (fun p _ => ?_)
  exact and3_eq (body_eq w p) rfl (nd_sub_sp w p)

theorem bp2_eq : bp2 w = (((Icc 1 29).filter (bp2P w)).card : ℤ) := by
  unfold bp2
  refine sumP_count_of _ (bp2P w) _ _ (fun p _ => ?_)
  exact and3_eq (body_eq w p) rfl (one_sub_d w p)

theorem bp3_eq : bp3 w = (((Icc 1 29).filter (bp3P w)).card : ℤ) := by
  unfold bp3
  refine sumP_count_of _ (bp3P w) _ _ (fun p _ => ?_)
  exact and3_eq (body_eq w p) rfl (bp3_term w p)

theorem bp4_eq : bp4 w = (((Icc 1 29).filter (bp4P w)).card : ℤ) := by
  unfold bp4
  refine sumP_count_of _ (bp4P w) _ _ (fun p _ => ?_)
  have e : 1 - vN w (p + 1) - vD w (p + 1) = bI ((w (p + 1)).isSk = false) := noSk_eq w (p + 1)
  exact and3_eq (body_eq w p) e (bp4_term w p)

theorem bp5_eq : bp5 w = (((Icc 1 29).filter (bp5P w)).card : ℤ) := by
  unfold bp5
  refine sumP_count_of _ (bp5P w) _ _ (fun p _ => ?_)
  rw [patS_eq]
  have := and1p1_eq (w (p + 1)) 10 (by norm_num) (body_eq w p) (one_sub_sp w p)
  rw [this]
  exact bI_congr (by rw [ndId_cm]; rfl)

theorem bp6_eq : bp6 w = (((Icc 1 29).filter (bp6P w)).card : ℤ) := by
  unfold bp6
  refine sumP_count_of _ (bp6P w) _ _ (fun p _ => ?_)
  rw [patS_eq]
  have := and1p1_eq (w p) 10 (by norm_num) (body_eq w p) (one_sub_d w (p + 1))
  rw [this]
  exact bI_congr (by rw [ndId_cm]; rfl)

theorem bp7_eq : bp7 w = (((Icc 2 29).filter (bp7P w)).card : ℤ) := by
  unfold bp7
  refine sumP_count_of _ (bp7P w) _ _ (fun p _ => ?_)
  rw [body_eq]
  obtain ⟨zl, zi⟩ := zero_pat w p
  have h1 : bI (inBody w p) ≤ 1 := bI_le_one _
  have h2 : vSP w (p + 1) ≤ 1 := bI_le_one _
  have h4 : vD w (p - 1) ≤ 1 := bI_le_one _
  have g1 : 0 ≤ bI (inBody w p) := bI_nonneg _
  have g2 : 0 ≤ vSP w (p + 1) := bI_nonneg _
  have g4 : 0 ≤ vD w (p - 1) := bI_nonneg _
  rw [andOut_bI (by omega)]
  apply bI_congr
  constructor
  · intro h
    have hd : vD w (p - 1) = 1 := by omega
    have hs : vSP w (p + 1) = 1 := by omega
    exact ⟨bI_eq_one.1 (by omega), bI_eq_one.1 hs, zi.1 (by omega), bI_eq_one.1 hd⟩
  · rintro ⟨x, y, z, u⟩
    have e1 : vSP w (p + 1) = 1 := bI_pos y
    have e2 : vD w (p - 1) = 1 := bI_pos u
    rw [bI_pos x, e1, e2, zi.2 z]
    norm_num

theorem bp8_eq : bp8 w = (((Icc 1 21).filter (bp8P w)).card : ℤ) := by
  unfold bp8
  refine sumP_count_of _ (bp8P w) _ _ (fun p _ => ?_)
  have hs : sumP (bk w) (p + 10) 31 = bI (inBody w (p + 8)) := by
    rw [← body_eq, show p + 10 = p + 8 + 2 by omega]
    rfl
  rw [hs]
  have h1 := bI_le_one (inBody w (p + 8))
  have g1 := bI_nonneg (inBody w (p + 8))
  have h2 := sumD_le' w p (p + 9) 10 (by omega)
  rw [andOut_bI (by push_cast at h2; omega)]
  apply bI_congr
  have hall := sumD_all' w p (p + 9) 10 (by omega)
  constructor
  · intro h
    push_cast at h h2 hall
    exact ⟨bI_eq_one.1 (by omega), hall.1 (by omega)⟩
  · rintro ⟨x, y⟩
    rw [bI_pos x, hall.2 y]; norm_num

/-! ## VEND -/

/-- the digits e..e+n-1 and the space at e+n -/
def vbaseP (e n : ℕ) : Prop := digs w e (e + n - 1) ∧ w (e + n) = .sp
/-- e is the units digit: e = 1 or no digit at e - 1 -/
def lastP (e : ℕ) : Prop := e = 1 ∨ (w (e - 1)).isDig = false
/-- VEND case 1: an operator in the body in front of the value -/
def vend1P (e n : ℕ) : Prop := e + n + 3 ≤ 31 ∧ vbaseP w e n ∧ opmP w (e + n + 1) ∧ lastP w e
/-- VEND case 2: the line's first sign of class sid in front of the value -/
def vend2P (e n sid : ℕ) : Prop :=
  e + n + 2 ≤ 31 ∧ vbaseP w e n ∧ isStart w (e + n + 2) ∧ (w (e + n + 1)).ndId = some sid ∧ lastP w e
/-- VEND case 3: the line's first sign ␣= in front of the value, an operator after it -/
def vend3P (e n : ℕ) : Prop :=
  e + n + 2 ≤ 31 ∧ 2 ≤ e ∧ vbaseP w e n ∧ isStart w (e + n + 2) ∧ w (e + n + 1) = .eq ∧ (w (e - 1)).isOp = true
/-- the VEND units of (e, n) -/
def vendU (e n : ℕ) : Prop := e + n + 1 ≤ 31 ∧ (vend1P w e n ∨ vend2P w e n 8 ∨ vend2P w e n 9 ∨ vend3P w e n)
/-- VEND[e]: a VALUE operand ends at e -/
def vendP (e : ℕ) : Prop := ∃ n ∈ Icc 1 9, vendU w e n

instance (e n : ℕ) : Decidable (vbaseP w e n) := by unfold vbaseP; infer_instance
instance (e : ℕ) : Decidable (lastP w e) := by unfold lastP; infer_instance
instance (e n : ℕ) : Decidable (vend1P w e n) := by unfold vend1P; infer_instance
instance (e n sid : ℕ) : Decidable (vend2P w e n sid) := by unfold vend2P; infer_instance
instance (e n : ℕ) : Decidable (vend3P w e n) := by unfold vend3P; infer_instance
instance (e n : ℕ) : Decidable (vendU w e n) := by unfold vendU; infer_instance
instance (e : ℕ) : Decidable (vendP w e) := by unfold vendP; infer_instance

theorem vbase_le (e n : ℕ) (hn : 1 ≤ n) : vbase w e n ≤ (n : ℤ) + 1 := by
  unfold vbase
  have := sumD_le' w e (e + n - 1) n (by omega)
  have := bI_le_one (w (e + n) = .sp)
  unfold vSP; omega

theorem vbase_nonneg (e n : ℕ) : 0 ≤ vbase w e n := by
  unfold vbase
  have := sumD_nonneg w e (e + n - 1)
  have := bI_nonneg (w (e + n) = .sp)
  unfold vSP; omega

theorem vbase_full (e n : ℕ) (hn : 1 ≤ n) : vbase w e n = (n : ℤ) + 1 ↔ vbaseP w e n := by
  unfold vbase vbaseP
  have hl := sumD_le' w e (e + n - 1) n (by omega)
  have ha := sumD_all' w e (e + n - 1) n (by omega)
  have h2 := bI_le_one (w (e + n) = .sp)
  have g2 := bI_nonneg (w (e + n) = .sp)
  unfold vSP
  constructor
  · intro h
    exact ⟨ha.1 (by omega), bI_eq_one.1 (by omega)⟩
  · rintro ⟨x, y⟩
    rw [ha.2 x, bI_pos y]

theorem last_term (e : ℕ) (he : 2 ≤ e) : 1 - vD w (e - 1) = bI (lastP w e) := by
  rw [one_sub_d]
  exact bI_congr ⟨fun h => Or.inr h, fun h => h.resolve_left (by omega)⟩

theorem vend1_eq (e n : ℕ) (he1 : 1 ≤ e) (hn : 1 ≤ n) : vend1 w e n = bI (vend1P w e n) := by
  unfold vend1 vend1P
  by_cases h3 : e + n + 3 ≤ 31
  · rw [if_pos h3]
    have hbody : sumP (bk w) (e + n + 3) 31 = bI (inBody w (e + n + 1)) := by
      rw [← body_eq, show e + n + 3 = e + n + 1 + 2 by omega]
      rfl
    have vl := vbase_le w e n hn
    have vg := vbase_nonneg w e n
    have vf := vbase_full w e n hn
    have o1 := bI_le_one ((w (e + n + 1)).isOp = true)
    have o0 := bI_nonneg ((w (e + n + 1)).isOp = true)
    have i1 := bI_le_one (inBody w (e + n + 1))
    have i0 := bI_nonneg (inBody w (e + n + 1))
    rw [hbody]
    by_cases he : e = 1
    · rw [if_pos he, andOut_bI (by unfold vOP; push_cast; omega)]
      apply bI_congr
      constructor
      · intro h
        unfold vOP at h
        push_cast at h
        exact ⟨h3, vf.1 (by omega), ⟨bI_eq_one.1 (by omega), bI_eq_one.1 (by omega)⟩, Or.inl he⟩
      · rintro ⟨_, x, ⟨y, z⟩, _⟩
        unfold vOP
        rw [vf.2 x, bI_pos y, bI_pos z]; push_cast; ring
    · rw [if_neg he]
      have hlt := last_term w e (by omega)
      have l1 := bI_le_one (lastP w e)
      have l0 := bI_nonneg (lastP w e)
      rw [hlt, andOut_bI (by unfold vOP; push_cast; omega)]
      apply bI_congr
      constructor
      · intro h
        unfold vOP at h
        push_cast at h
        exact ⟨h3, vf.1 (by omega), ⟨bI_eq_one.1 (by omega), bI_eq_one.1 (by omega)⟩, bI_eq_one.1 (by omega)⟩
      · rintro ⟨_, x, ⟨y, z⟩, u⟩
        unfold vOP
        rw [vf.2 x, bI_pos y, bI_pos z, bI_pos u]; push_cast; ring
  · rw [if_neg h3, bI_neg (fun h => h3 h.1)]

theorem vend2_eq (e n sid : ℕ) (he1 : 1 ≤ e) (hn : 1 ≤ n) (hs : sid < 16) : vend2 w e n sid = bI (vend2P w e n sid) := by
  unfold vend2 vend2P
  by_cases h2 : e + n + 2 ≤ 31
  · rw [if_pos h2, bk_eq, patS_eq]
    have vl := vbase_le w e n hn
    have vg := vbase_nonneg w e n
    have vf := vbase_full w e n hn
    have s1 := bI_le_one (isStart w (e + n + 2))
    have s0 := bI_nonneg (isStart w (e + n + 2))
    have p1 := patSym_le (w (e + n + 1)) sid
    have f := patSym_five (w (e + n + 1)) sid hs
    by_cases he : e = 1
    · rw [if_pos he, andOut_bI (by push_cast; omega)]
      apply bI_congr
      constructor
      · intro h
        push_cast at h
        exact ⟨h2, vf.1 (by omega), bI_eq_one.1 (by omega), f.1 (by omega), Or.inl he⟩
      · rintro ⟨_, x, y, z, _⟩
        rw [vf.2 x, bI_pos y, f.2 z]; push_cast; ring
    · rw [if_neg he]
      have hlt := last_term w e (by omega)
      have l1 := bI_le_one (lastP w e)
      have l0 := bI_nonneg (lastP w e)
      rw [hlt, andOut_bI (by push_cast; omega)]
      apply bI_congr
      constructor
      · intro h
        push_cast at h
        exact ⟨h2, vf.1 (by omega), bI_eq_one.1 (by omega), f.1 (by omega), bI_eq_one.1 (by omega)⟩
      · rintro ⟨_, x, y, z, u⟩
        rw [vf.2 x, bI_pos y, f.2 z, bI_pos u]; push_cast; ring
  · rw [if_neg h2, bI_neg (fun h => h2 h.1)]

theorem vend3_eq (e n : ℕ) (hn : 1 ≤ n) : vend3 w e n = bI (vend3P w e n) := by
  unfold vend3 vend3P
  by_cases hc : e + n + 2 ≤ 31 ∧ 2 ≤ e
  · rw [if_pos hc, bk_eq, patS_eq]
    have vl := vbase_le w e n hn
    have vg := vbase_nonneg w e n
    have vf := vbase_full w e n hn
    have s1 := bI_le_one (isStart w (e + n + 2))
    have s0 := bI_nonneg (isStart w (e + n + 2))
    have p1 := patSym_le (w (e + n + 1)) 1
    have f := patSym_five (w (e + n + 1)) 1 (by norm_num)
    rw [ndId_eq] at f
    have o1 := bI_le_one ((w (e - 1)).isOp = true)
    have o0 := bI_nonneg ((w (e - 1)).isOp = true)
    rw [andOut_bI (by unfold vOP; push_cast; omega)]
    apply bI_congr
    constructor
    · intro h
      unfold vOP at h
      push_cast at h
      exact ⟨hc.1, hc.2, vf.1 (by omega), bI_eq_one.1 (by omega), f.1 (by omega), bI_eq_one.1 (by omega)⟩
    · rintro ⟨_, _, x, y, z, u⟩
      unfold vOP
      rw [vf.2 x, bI_pos y, f.2 z, bI_pos u]; push_cast; ring
  · rw [if_neg hc, bI_neg (fun h => hc ⟨h.1, h.2.1⟩)]

theorem vbaseP_unique {e n n' : ℕ} (hn : 1 ≤ n) (hn' : 1 ≤ n') (h : vbaseP w e n) (h' : vbaseP w e n') : n = n' := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have := h'.1 (e + n) (mem_Icc.2 ⟨by omega, by omega⟩)
    rw [h.2] at this
    simp [Sym.isDig] at this
  · have := h.1 (e + n') (mem_Icc.2 ⟨by omega, by omega⟩)
    rw [h'.2] at this
    simp [Sym.isDig] at this

/-- four pairwise exclusive 0/1 terms -/
theorem bI_or4 {P Q R S : Prop} [Decidable P] [Decidable Q] [Decidable R] [Decidable S]
    (h1 : ¬ (P ∧ Q)) (h2 : ¬ (P ∧ R)) (h3 : ¬ (P ∧ S)) (h4 : ¬ (Q ∧ R)) (h5 : ¬ (Q ∧ S)) (h6 : ¬ (R ∧ S)) :
    bI P + bI Q + bI R + bI S = bI (P ∨ Q ∨ R ∨ S) := by
  unfold bI
  by_cases hp : P <;> by_cases hq : Q <;> by_cases hr : R <;> by_cases hs : S <;> simp_all

theorem vendU_sum (e n : ℕ) (he1 : 1 ≤ e) (hn : 1 ≤ n) :
    vend1 w e n + vend2 w e n 8 + vend2 w e n 9 + vend3 w e n =
      bI (vend1P w e n ∨ vend2P w e n 8 ∨ vend2P w e n 9 ∨ vend3P w e n) := by
  rw [vend1_eq w e n he1 hn, vend2_eq w e n 8 he1 hn (by norm_num), vend2_eq w e n 9 he1 hn (by norm_num),
    vend3_eq w e n hn]
  apply bI_or4
  · rintro ⟨⟨_, _, ⟨_, k, hk, hs⟩, _⟩, ⟨_, _, hs', _⟩⟩
    have := isStart_unique w hs hs'
    have := (mem_Icc.1 hk).1
    omega
  · rintro ⟨⟨_, _, ⟨_, k, hk, hs⟩, _⟩, ⟨_, _, hs', _⟩⟩
    have := isStart_unique w hs hs'
    have := (mem_Icc.1 hk).1
    omega
  · rintro ⟨⟨_, _, ⟨_, k, hk, hs⟩, _⟩, ⟨_, _, _, hs', _⟩⟩
    have := isStart_unique w hs hs'
    have := (mem_Icc.1 hk).1
    omega
  · rintro ⟨⟨_, _, _, h8, _⟩, ⟨_, _, _, h9, _⟩⟩
    rw [h8] at h9; simp at h9
  · rintro ⟨⟨_, _, _, h8, _⟩, ⟨_, _, _, _, he, _⟩⟩
    rw [he] at h8; simp [Sym.ndId, Sym.code] at h8
  · rintro ⟨⟨_, _, _, h9, _⟩, ⟨_, _, _, _, he, _⟩⟩
    rw [he] at h9; simp [Sym.ndId, Sym.code] at h9

theorem vendU_base {e n : ℕ} (h : vendU w e n) : vbaseP w e n := by
  rcases h.2 with h | h | h | h
  · exact h.2.1
  · exact h.2.1
  · exact h.2.1
  · exact h.2.2.1

theorem vend_eq (e : ℕ) (he1 : 1 ≤ e) : vend w e = bI (vendP w e) := by
  unfold vend vendP
  refine (sumP_unique_of _ (vendU w e) _ _ (fun n hn => ?_) (fun n hn n' hn' h h' =>
    vbaseP_unique w (mem_Icc.1 hn).1 (mem_Icc.1 hn').1 (vendU_base w h) (vendU_base w h'))).trans (bI_congr Iff.rfl)
  have hn1 := (mem_Icc.1 hn).1
  unfold vendU
  by_cases h1 : e + n + 1 ≤ 31
  · rw [if_pos h1, vendU_sum w e n he1 hn1]
    exact bI_congr ⟨fun h => ⟨h1, h⟩, fun h => h.2⟩
  · rw [if_neg h1, bI_neg (fun h => h1 h.1)]

/-- VEND at e: a digit at e -/
theorem vendP_dig {e : ℕ} (h : vendP w e) : (w e).isDig = true := by
  obtain ⟨n, hn, hu⟩ := h
  have hb := vendU_base w hu
  exact hb.1 e (mem_Icc.2 ⟨le_refl _, by have := (mem_Icc.1 hn).1; omega⟩)

end TM.Parse.Sem
