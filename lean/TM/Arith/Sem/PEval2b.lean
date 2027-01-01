/-
TM.Arith.Sem.PEval2b: the order flags, cuts and zero flag of layer 14 (TM.Arith.Spec) at a held line, and layer 14 at a line
not held (part of lemma G's semantic chain).
Held line: `p2_LT` (LT = [U < W] for each pair), `p2_GT` (GT = [slot 1 < slot 0]), `p2_EQ`, `p2_cut`, `p2_zB`.
Line not held (wf = 0): `q2_tp` (1), `q2_ts` (1), `q2_LT` (0), `q2_GT` (1), `q2_EQ` (0), `q2_cut` (0), `q2_zB` (0).
-/
import TM.Arith.Sem.PEval2

open TM.System1

namespace TM.Arith.Sem

open TM TM.Arith TM.Arith.Data

/-! ### The groups above g -/

/-- the groups above g -/
abbrev above (g : ℕ) : List ℕ := (List.range 5).filter (g < ·)

theorem above_length : ∀ g < 5, (above g).length = 4 - g := by decide

theorem mem_above {g g' : ℕ} : g' ∈ above g ↔ g' < 5 ∧ g < g' := by
  simp [above, List.mem_filter, List.mem_range]

theorem list_range_sum (f : ℕ → ℤ) : ∀ n, ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, list_range_sum f n]
    simp

theorem ite01_le' (p : Prop) [Decidable p] : (if p then (1 : ℤ) else 0) ≤ 1 := by split_ifs <;> norm_num

theorem ite01_nonneg (p : Prop) [Decidable p] : (0 : ℤ) ≤ if p then 1 else 0 := by split_ifs <;> norm_num

theorem ite01_one (p : Prop) [Decidable p] : (if p then (1 : ℤ) else 0) = 1 ↔ p := by
  split_ifs with h <;> simp [h]

theorem ite01_zero (p : Prop) [Decidable p] : (if p then (1 : ℤ) else 0) = 0 ↔ ¬ p := by
  split_ifs with h <;> simp [h]

/-- the AND over the groups above g of flags p g' -/
theorem above_and (g : ℕ) (hg : g < 5) (p : ℕ → Prop) [DecidablePred p] :
    ((above g).map fun g' => if p g' then (1 : ℤ) else 0).sum ≤ 4 - g ∧
    (((above g).map fun g' => if p g' then (1 : ℤ) else 0).sum = 4 - g ↔ ∀ g' < 5, g < g' → p g') := by
  have h1 : ∀ x ∈ (above g).map (fun g' => if p g' then (1 : ℤ) else 0), x ≤ 1 := by
    intro x hx
    obtain ⟨g', _, rfl⟩ := List.mem_map.mp hx
    exact ite01_le' _
  have hle := sum_le_length _ h1
  have hiff := and_sum _ h1
  rw [List.length_map, above_length g hg] at hle hiff
  have hc : ((4 - g : ℕ) : ℤ) = 4 - g := by omega
  rw [hc] at hle hiff
  refine ⟨hle, ⟨fun he => ?_, fun ha => ?_⟩⟩
  · intro g' hg' hgg
    have := hiff.mp (le_of_eq he.symm) _ (List.mem_map.mpr ⟨g', mem_above.mpr ⟨hg', hgg⟩, rfl⟩)
    exact (ite01_one _).mp this
  · have := hiff.mpr (fun x hx => by
      obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hx
      obtain ⟨h5, hgg⟩ := mem_above.mp hg'
      exact (ite01_one _).mpr (ha g' h5 hgg))
    linarith

/-! ### Held line -/

section held
variable {L : Line Nm} {lk : Fin 14 → Option ℕ} {z : ℕ → ℤ}

/-- one group of the LT sum: lt_g and every eq above -/
theorem lt_term (X Y : ℕ) {g : ℕ} (hg5 : g < 5) :
    ((if grp (dig X) g < grp (dig Y) g then (1 : ℤ) else 0) +
      ((above g).map fun g' => if grp (dig X) g' = grp (dig Y) g' then (1 : ℤ) else 0).sum ≥ 1 + ((4 - g : ℕ) : ℤ)) ↔
    ltAt X Y g := by
  obtain ⟨hle, hiff⟩ := above_and g hg5 (fun g' => grp (dig X) g' = grp (dig Y) g')
  have hcast : ((4 - g : ℕ) : ℤ) = 4 - g := by omega
  rw [hcast]
  have hl1 := ite01_le' (grp (dig X) g < grp (dig Y) g)
  unfold ltAt
  constructor
  · intro h
    have hl : (if grp (dig X) g < grp (dig Y) g then (1 : ℤ) else 0) = 1 := by linarith
    exact ⟨(ite01_one _).mp hl, hiff.mp (by linarith)⟩
  · rintro ⟨h1, h2⟩
    rw [ite_eq_left h1, hiff.mpr h2]

/-- one group of the GT sum: neither lt_g nor eq_g, every eq above -/
theorem gt_term (X Y : ℕ) {g : ℕ} (hg5 : g < 5) :
    (-(if grp (dig X) g < grp (dig Y) g then (1 : ℤ) else 0) - (if grp (dig X) g = grp (dig Y) g then (1 : ℤ) else 0) +
      ((above g).map fun g' => if grp (dig X) g' = grp (dig Y) g' then (1 : ℤ) else 0).sum ≥ ((4 - g : ℕ) : ℤ)) ↔
    ltAt Y X g := by
  obtain ⟨hle, hiff⟩ := above_and g hg5 (fun g' => grp (dig X) g' = grp (dig Y) g')
  have hcast : ((4 - g : ℕ) : ℤ) = 4 - g := by omega
  rw [hcast]
  have ha0 := ite01_nonneg (grp (dig X) g < grp (dig Y) g)
  have hb0 := ite01_nonneg (grp (dig X) g = grp (dig Y) g)
  unfold ltAt
  constructor
  · intro h
    have hlt' : ¬ grp (dig X) g < grp (dig Y) g := by
      intro h'; rw [ite_eq_left h'] at h; linarith
    have heq' : ¬ grp (dig X) g = grp (dig Y) g := by
      intro h'; rw [ite_eq_left h'] at h; linarith
    rw [ite_eq_right hlt', ite_eq_right heq'] at h
    exact ⟨by omega, fun g' hg' hgg => (hiff.mp (by linarith) g' hg' hgg).symm⟩
  · rintro ⟨h1, h2⟩
    rw [ite_eq_right (by omega), ite_eq_right (by omega), hiff.mpr (fun g' hg' hgg => (h2 g' hg' hgg).symm)]
    linarith

theorem p2_LT (hz : ZHeld L lk z) (har : ∀ c ∈ Q4.colArith, z c = 0) (hok : lineOk L = true)
    (hsm : ∀ s v, lk s = some v → v < 10 ^ 9) {P : Fld × Fld × List (ℕ × ℕ)} (hP : P ∈ cmpPairs) :
    a2LT (z1 z) P.2.2 = if fldVal L lk P.1 < fldVal L lk P.2.1 then 1 else 0 := by
  unfold a2LT
  rw [list_range_sum, ← lt_sum (fldVal_lt hok hsm P.1) (fldVal_lt hok hsm P.2.1)]
  apply Finset.sum_congr rfl
  intro g hg
  have hg5 : g < 5 := Finset.mem_range.mp hg
  congr 1
  apply propext
  rw [foldl_add, zero_add, p1_lt hz har hok hsm hP hg5]
  rw [List.map_congr_left (fun g' hg' => p1_eq hz har hok hsm hP (mem_above.mp hg').1)]
  exact lt_term _ _ hg5

theorem p2_GT (hz : ZHeld L lk z) (har : ∀ c ∈ Q4.colArith, z c = 0) (hok : lineOk L = true)
    (hsm : ∀ s v, lk s = some v → v < 10 ^ 9) :
    a2GT (z1 z) colCmps0s1 = if fldVal L lk (.slot 1) < fldVal L lk (.slot 0) then 1 else 0 := by
  have hP : ((Fld.slot 0, Fld.slot 1, colCmps0s1) : Fld × Fld × List (ℕ × ℕ)) ∈ cmpPairs := by simp [cmpPairs]
  unfold a2GT
  rw [list_range_sum, ← lt_sum (fldVal_lt hok hsm (.slot 1)) (fldVal_lt hok hsm (.slot 0))]
  apply Finset.sum_congr rfl
  intro g hg
  have hg5 : g < 5 := Finset.mem_range.mp hg
  congr 1
  apply propext
  have hlt := p1_lt hz har hok hsm hP hg5
  have heq := p1_eq hz har hok hsm hP hg5
  simp only at hlt heq
  rw [foldl_add, zero_add, hlt, heq]
  rw [List.map_congr_left (fun g' hg' => by
    have := p1_eq hz har hok hsm hP (mem_above.mp hg').1
    simp only at this
    exact this)]
  exact gt_term _ _ hg5

theorem p2_EQ (hz : ZHeld L lk z) (har : ∀ c ∈ Q4.colArith, z c = 0) (hok : lineOk L = true)
    (hsm : ∀ s v, lk s = some v → v < 10 ^ 9) :
    a2EQ (z1 z) colCmps0s1 = if fldVal L lk (.slot 0) = fldVal L lk (.slot 1) then 1 else 0 := by
  have hP : ((Fld.slot 0, Fld.slot 1, colCmps0s1) : Fld × Fld × List (ℕ × ℕ)) ∈ cmpPairs := by simp [cmpPairs]
  unfold a2EQ
  rw [foldl_add, zero_add]
  rw [List.map_congr_left (fun g hg => by
    have := p1_eq hz har hok hsm hP (List.mem_range.mp hg)
    simp only at this
    exact this)]
  have h1 : ∀ x ∈ (List.range 5).map (fun g => if grp (dig (fldVal L lk (.slot 0))) g =
      grp (dig (fldVal L lk (.slot 1))) g then (1 : ℤ) else 0), x ≤ 1 := by
    intro x hx
    obtain ⟨g, _, rfl⟩ := List.mem_map.mp hx
    exact ite01_le' _
  have hiff := and_sum _ h1
  simp only [List.length_map, List.length_range, Nat.cast_ofNat] at hiff
  have he := eq_groups (fldVal_lt hok hsm (.slot 0)) (fldVal_lt hok hsm (.slot 1))
  by_cases h : fldVal L lk (.slot 0) = fldVal L lk (.slot 1)
  · rw [ite_eq_left h]
    apply ite_eq_left
    apply hiff.mpr
    intro x hx
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
    exact (ite01_one _).mpr (he.mp h g (List.mem_range.mp hg))
  · rw [ite_eq_right h]
    apply ite_eq_right
    intro hs
    apply h
    apply he.mpr
    intro g hg
    exact (ite01_one _).mp (hiff.mp hs _ (List.mem_map.mpr ⟨g, List.mem_range.mpr hg, rfl⟩))

theorem p2_cut (hz : ZHeld L lk z) (har : ∀ c ∈ Q4.colArith, z c = 0) (hok : lineOk L = true)
    (hsm : ∀ s v, lk s = some v → v < 10 ^ 9) {cX : ℕ} {F : Fld} (hmem : (cX, a1t z F) ∈ a1list z) :
    a2cut (z1 z) cX = if 9 ≤ tl (fldVal L lk F) + tl (fldVal L lk (.slot 2)) then 1 else 0 := by
  unfold a2cut
  rw [p1_t hz har hok hsm hmem, p1_t hz har hok hsm (mem_a1_t2 z)]
  by_cases h : 9 ≤ tl (fldVal L lk F) + tl (fldVal L lk (.slot 2))
  · rw [ite_eq_left (by omega), ite_eq_left h]
  · rw [ite_eq_right (by omega), ite_eq_right h]

theorem zB_not2 : colZB ∉ a2cols := by decide

theorem p2_zB (hz : ZHeld L lk z) (har : ∀ c ∈ Q4.colArith, z c = 0) (hok : lineOk L = true)
    (hsm : ∀ s v, lk s = some v → v < 10 ^ 9) : z2 z colZB = if slotVal L lk 2 = 0 then 1 else 0 := by
  rw [z2_off zB_not2, p1_zB hz har hok hsm]

end held

/-! ### A line not held: wf = 0 -/

section mal
variable {z : ℕ → ℤ}

theorem q_zero1 (har : ∀ c ∈ Q4.colArith, z c = 0) {c : ℕ} {v : ℤ} (h : (c, v) ∈ a1list z) : z c = 0 :=
  har c (a1cols_arith c (mem_a1cols h))

theorem q2_at (hw : z cWF = 0) (har : ∀ c ∈ Q4.colArith, z c = 0) {c : ℕ} {v : ℤ} (h : (c, v) ∈ a2list (z1 z)) :
    z2 z c = v := by
  rw [z2_at h, z1_wf0 hw, har c (a2cols_arith c (mem_a2cols h)), zero_add]

theorem q2_tp (hw : z cWF = 0) (har : ∀ c ∈ Q4.colArith, z c = 0) {i : ℕ} (hi : i < 8) : z2 z (colTP.getD i 0) = 1 := by
  rw [q2_at hw har (mem_a2_tp _ hi), z1_wf0 hw]
  have hc : xBcode z i = 0 := by
    unfold xBcode
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
    rw [q_zero1 har (mem_a1_xB z hi (List.mem_range.mp hb)), mul_zero]
  have hh : 0 ≤ hM (mods.getD i 0) := by have := hM_two i hi; have := mods_pos i hi; omega
  rw [a2tp_eq z hi (by rw [hc]) (by rw [hc]; omega), q_zero1 har (mem_a1_xX z hi), q_zero1 har (mem_a1_xL z hi)]
  simp

theorem q2_ts (hw : z cWF = 0) (har : ∀ c ∈ Q4.colArith, z c = 0) {i : ℕ} (hi : i < 8) : z2 z (colTS.getD i 0) = 1 := by
  rw [q2_at hw har (mem_a2_ts _ hi), z1_wf0 hw]
  unfold a2ts
  rw [q_zero1 har (mem_a1_zs z hi)]
  simp

theorem q_cmp_zero (har : ∀ c ∈ Q4.colArith, z c = 0) {P : Fld × Fld × List (ℕ × ℕ)} (hP : P ∈ cmpPairs) {g : ℕ}
    (hg : g < 5) : z (P.2.2.getD g (0, 0)).1 = 0 ∧ z (P.2.2.getD g (0, 0)).2 = 0 :=
  ⟨q_zero1 har (mem_a1_lt z hP hg), q_zero1 har (mem_a1_eq z hP hg)⟩

theorem q2_LT (har : ∀ c ∈ Q4.colArith, z c = 0) {P : Fld × Fld × List (ℕ × ℕ)} (hP : P ∈ cmpPairs) :
    a2LT z P.2.2 = 0 := by
  unfold a2LT
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
  have hg5 := List.mem_range.mp hg
  rw [foldl_add, zero_add, (q_cmp_zero har hP hg5).1]
  rw [List.map_congr_left (fun g' hg' => (q_cmp_zero har hP (mem_above.mp hg').1).2)]
  apply ite_eq_right
  simp only [List.map_const', List.sum_replicate, smul_zero]
  omega

theorem q2_GT (har : ∀ c ∈ Q4.colArith, z c = 0) : a2GT z colCmps0s1 = 1 := by
  have hP : ((Fld.slot 0, Fld.slot 1, colCmps0s1) : Fld × Fld × List (ℕ × ℕ)) ∈ cmpPairs := by simp [cmpPairs]
  unfold a2GT
  have h : ∀ g ∈ List.range 5, (if -z (colCmps0s1.getD g (0, 0)).1 - z (colCmps0s1.getD g (0, 0)).2 +
      (above g).foldl (fun a g' => a + z (colCmps0s1.getD g' (0, 0)).2) 0 ≥ ((4 - g : ℕ) : ℤ) then (1 : ℤ) else 0) =
      if g = 4 then 1 else 0 := by
    intro g hg
    have hg5 := List.mem_range.mp hg
    have h0 := q_cmp_zero har hP hg5
    simp only at h0
    rw [foldl_add, zero_add, h0.1, h0.2]
    rw [List.map_congr_left (fun g' hg' => by
      have := (q_cmp_zero har hP (mem_above.mp hg').1).2
      simp only at this
      exact this)]
    simp only [List.map_const', List.sum_replicate, smul_zero]
    by_cases h4 : g = 4
    · subst h4; simp
    · rw [ite_eq_right h4, ite_eq_right (by omega)]
  rw [List.map_congr_left h]
  decide

theorem q2_EQ (har : ∀ c ∈ Q4.colArith, z c = 0) : a2EQ z colCmps0s1 = 0 := by
  have hP : ((Fld.slot 0, Fld.slot 1, colCmps0s1) : Fld × Fld × List (ℕ × ℕ)) ∈ cmpPairs := by simp [cmpPairs]
  unfold a2EQ
  rw [foldl_add, zero_add]
  rw [List.map_congr_left (fun g hg => by
    have := (q_cmp_zero har hP (List.mem_range.mp hg)).2
    simp only at this
    exact this)]
  simp

theorem q2_cut (har : ∀ c ∈ Q4.colArith, z c = 0) {cX : ℕ} {F : Fld} (hmem : (cX, a1t z F) ∈ a1list z) :
    a2cut z cX = 0 := by
  unfold a2cut
  rw [q_zero1 har hmem, q_zero1 har (mem_a1_t2 z)]
  simp

theorem q2_zB (hw : z cWF = 0) (har : ∀ c ∈ Q4.colArith, z c = 0) : z2 z colZB = 0 := by
  rw [z2_off zB_not2, z1_wf0 hw]
  exact q_zero1 har (mem_a1_zB z)

end mal

end TM.Arith.Sem
