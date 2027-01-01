/-
TM.Parse.Sem.Enc0: the model's row after layer 9 at the interface columns (lemma P, part P5): `Mrow w 9` at each column of
TM.Interface is the value of one model function, and it is 0 at POOL_A, at the veto support and at every column outside the
interface and the parse's own columns (`globOK`), for every window.
-/
import TM.Parse.Sem.Row
import TM.Parse.Sem.Sel

namespace TM.Parse.Sem

open TM TM.System1 TM.Parse

/-! ## The roles of the interface columns after layer 9 -/

theorem role9_wf : role 9 cWF = some .wf := by decide +kernel
theorem role9_form : ∀ f : Fin 9, role 9 (Q4.colForm.getD f.val 0) = some (.form f.val) := by decide +kernel
theorem role9_name : ∀ s : Fin 14, role 9 (Q4.colName.getD s.val 0) = some (.name s.val) := by decide +kernel
theorem role9_number : ∀ s : Fin 14, 1 ≤ s.val → role 9 (Q4.colNumber.getD s.val 0) = some (.number s.val) := by
  decide +kernel
theorem role9_number0 : role 9 (Q4.colNumber.getD 0 0) = none := by decide +kernel
theorem role9_found : ∀ s : Fin 14, role 9 (Q4.colFound.getD s.val 0) = none := by decide +kernel
theorem role9_minus : ∀ s : Fin 14, 2 ≤ s.val → role 9 (Q4.colMinus.getD s.val 0) = some (.minus s.val) := by
  decide +kernel
theorem role9_bit_1 : ∀ i : Fin 36, role 9 ((Q4.colBit.getD 1 []).getD i.val 0) = some (.value 1 i.val) := by
  decide +kernel
theorem role9_bit_2 : ∀ i : Fin 36, role 9 ((Q4.colBit.getD 2 []).getD i.val 0) = some (.value 2 i.val) := by
  decide +kernel
theorem role9_bit_3 : ∀ i : Fin 36, role 9 ((Q4.colBit.getD 3 []).getD i.val 0) = some (.value 3 i.val) := by
  decide +kernel
theorem role9_bit_4 : ∀ i : Fin 36, role 9 ((Q4.colBit.getD 4 []).getD i.val 0) = some (.value 4 i.val) := by
  decide +kernel
theorem role9_bit_5 : ∀ i : Fin 36, role 9 ((Q4.colBit.getD 5 []).getD i.val 0) = some (.value 5 i.val) := by
  decide +kernel
theorem role9_bit_6 : ∀ i : Fin 36, role 9 ((Q4.colBit.getD 6 []).getD i.val 0) = some (.value 6 i.val) := by
  decide +kernel
theorem role9_bit_7 : ∀ i : Fin 36, role 9 ((Q4.colBit.getD 7 []).getD i.val 0) = some (.value 7 i.val) := by
  decide +kernel
theorem role9_bit_8 : ∀ i : Fin 36, role 9 ((Q4.colBit.getD 8 []).getD i.val 0) = some (.value 8 i.val) := by
  decide +kernel
theorem role9_bit_9 : ∀ i : Fin 36, role 9 ((Q4.colBit.getD 9 []).getD i.val 0) = some (.value 9 i.val) := by
  decide +kernel
theorem role9_bit_10 : ∀ i : Fin 36, role 9 ((Q4.colBit.getD 10 []).getD i.val 0) = some (.value 10 i.val) := by
  decide +kernel
theorem role9_bit_11 : ∀ i : Fin 36, role 9 ((Q4.colBit.getD 11 []).getD i.val 0) = some (.value 11 i.val) := by
  decide +kernel
theorem role9_bit_12 : ∀ i : Fin 36, role 9 ((Q4.colBit.getD 12 []).getD i.val 0) = some (.value 12 i.val) := by
  decide +kernel
theorem role9_bit_13 : ∀ i : Fin 36, role 9 ((Q4.colBit.getD 13 []).getD i.val 0) = some (.value 13 i.val) := by
  decide +kernel
theorem role9_code_0 : ∀ b : Fin 22, role 9 ((Q4.colSlotCode.getD 0 []).getD b.val 0) = some (.sc 0 b.val) := by
  decide +kernel
theorem role9_code_1 : ∀ b : Fin 22, role 9 ((Q4.colSlotCode.getD 1 []).getD b.val 0) = some (.sc 1 b.val) := by
  decide +kernel
theorem role9_code_2 : ∀ b : Fin 22, role 9 ((Q4.colSlotCode.getD 2 []).getD b.val 0) = some (.sc 2 b.val) := by
  decide +kernel
theorem role9_code_3 : ∀ b : Fin 22, role 9 ((Q4.colSlotCode.getD 3 []).getD b.val 0) = some (.sc 3 b.val) := by
  decide +kernel
theorem role9_code_4 : ∀ b : Fin 22, role 9 ((Q4.colSlotCode.getD 4 []).getD b.val 0) = some (.sc 4 b.val) := by
  decide +kernel
theorem role9_code_5 : ∀ b : Fin 22, role 9 ((Q4.colSlotCode.getD 5 []).getD b.val 0) = some (.sc 5 b.val) := by
  decide +kernel
theorem role9_code_6 : ∀ b : Fin 22, role 9 ((Q4.colSlotCode.getD 6 []).getD b.val 0) = some (.sc 6 b.val) := by
  decide +kernel
theorem role9_code_7 : ∀ b : Fin 22, role 9 ((Q4.colSlotCode.getD 7 []).getD b.val 0) = some (.sc 7 b.val) := by
  decide +kernel
theorem role9_code_8 : ∀ b : Fin 22, role 9 ((Q4.colSlotCode.getD 8 []).getD b.val 0) = some (.sc 8 b.val) := by
  decide +kernel
theorem role9_code_9 : ∀ b : Fin 22, role 9 ((Q4.colSlotCode.getD 9 []).getD b.val 0) = some (.sc 9 b.val) := by
  decide +kernel
theorem role9_code_10 : ∀ b : Fin 22, role 9 ((Q4.colSlotCode.getD 10 []).getD b.val 0) = some (.sc 10 b.val) := by
  decide +kernel
theorem role9_code_11 : ∀ b : Fin 22, role 9 ((Q4.colSlotCode.getD 11 []).getD b.val 0) = some (.sc 11 b.val) := by
  decide +kernel
theorem role9_code_12 : ∀ b : Fin 22, role 9 ((Q4.colSlotCode.getD 12 []).getD b.val 0) = some (.sc 12 b.val) := by
  decide +kernel
theorem role9_code_13 : ∀ b : Fin 22, role 9 ((Q4.colSlotCode.getD 13 []).getD b.val 0) = some (.sc 13 b.val) := by
  decide +kernel

theorem role9_bit : ∀ s : Fin 14, 1 ≤ s.val → ∀ i : Fin 36,
    role 9 ((Q4.colBit.getD s.val []).getD i.val 0) = some (.value s.val i.val) := by
  intro s hs i
  fin_cases s
  · simp at hs
  · exact role9_bit_1 i
  · exact role9_bit_2 i
  · exact role9_bit_3 i
  · exact role9_bit_4 i
  · exact role9_bit_5 i
  · exact role9_bit_6 i
  · exact role9_bit_7 i
  · exact role9_bit_8 i
  · exact role9_bit_9 i
  · exact role9_bit_10 i
  · exact role9_bit_11 i
  · exact role9_bit_12 i
  · exact role9_bit_13 i
theorem role9_bit0 : ∀ i : Fin 36, role 9 ((Q4.colBit.getD 0 []).getD i.val 0) = none := by decide +kernel
theorem role9_v1 : ∀ i : Fin 36, role 9 (Q4.colV1.getD i.val 0) = some (.v1 i.val) := by decide +kernel
theorem role9_v2 : ∀ i : Fin 36, role 9 (Q4.colV2.getD i.val 0) = some (.v2 i.val) := by decide +kernel
theorem role9_has : ∀ s : Fin 14, 1 ≤ s.val → role 9 (Q4.colHasName.getD s.val 0) = some (.has s.val) := by
  decide +kernel
theorem role9_code : ∀ s : Fin 14, ∀ b : Fin 22,
    role 9 ((Q4.colSlotCode.getD s.val []).getD b.val 0) = some (.sc s.val b.val) := by
  intro s b
  fin_cases s
  · exact role9_code_0 b
  · exact role9_code_1 b
  · exact role9_code_2 b
  · exact role9_code_3 b
  · exact role9_code_4 b
  · exact role9_code_5 b
  · exact role9_code_6 b
  · exact role9_code_7 b
  · exact role9_code_8 b
  · exact role9_code_9 b
  · exact role9_code_10 b
  · exact role9_code_11 b
  · exact role9_code_12 b
  · exact role9_code_13 b
theorem role9_df : role 9 cDF = some .df := by decide +kernel
theorem role9_db : ∀ b : Fin 22, role 9 (Q4.colDB.getD b.val 0) = some (.db b.val) := by decide +kernel
theorem role9_dv : ∀ i : Fin 36, role 9 (Q4.colDV.getD i.val 0) = some (.dv i.val) := by decide +kernel

theorem role_some {l c : ℕ} {r : Role} (h : role l c = some r) : ∃ e ∈ roleTable, e.1 = c ∧ e.2 = r ∧ e.2.alive l = true := by
  unfold role at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨e, he, rfl⟩ := h
  have h1 := List.find?_some he
  have h2 := List.mem_of_find?_eq_some he
  simp only [Bool.and_eq_true, beq_iff_eq] at h1
  exact ⟨e, h2, h1.1, rfl, h1.2⟩

theorem mem_tagL_inv {r : ℕ → Role} {a : ℕ} {xs : List ℕ} {e : ℕ × Role} (h : e ∈ tagL r a xs) :
    e.1 ∈ xs ∧ ∃ i, e.2 = r i := by
  induction xs generalizing a with
  | nil => simp [tagL] at h
  | cons x xs ih =>
    simp only [tagL, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨List.mem_cons_self .., a, rfl⟩
    · obtain ⟨h1, i, h2⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ h1, i, h2⟩

theorem mem_tagLL_inv {r : ℕ → ℕ → Role} {b a : ℕ} {xss : List (List ℕ)} {e : ℕ × Role} (h : e ∈ tagLL r b a xss) :
    e.1 ∈ xss.flatten ∧ ∃ i j, e.2 = r i j := by
  induction xss generalizing a with
  | nil => simp [tagLL] at h
  | cons xs xss ih =>
    simp only [tagLL, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨h1, j, h2⟩ := mem_tagL_inv h
      exact ⟨List.mem_flatten.2 ⟨xs, List.mem_cons_self .., h1⟩, a, j, h2⟩
    · obtain ⟨h1, i, j, h2⟩ := ih h
      refine ⟨?_, i, j, h2⟩
      rw [List.flatten_cons]
      exact List.mem_append_right _ h1

/-- an entry of the role table that is alive after layer 9 has an interface column or one of the parse's own -/
def Live9 (e : ℕ × Role) : Prop := e.2.alive 9 = true → e.1 ∈ ifaceCols ∨ e.1 ∈ parseOnlyCols

theorem tagL_dead {r : ℕ → Role} (hr : ∀ i, (r i).alive 9 = false) (a : ℕ) (xs : List ℕ) :
    ∀ e ∈ tagL r a xs, Live9 e := by
  intro e he ha
  obtain ⟨_, i, h2⟩ := mem_tagL_inv he
  rw [h2, hr] at ha
  exact absurd ha (by simp)

theorem tagLL_dead {r : ℕ → ℕ → Role} (hr : ∀ i j, (r i j).alive 9 = false) (b a : ℕ) (xss : List (List ℕ)) :
    ∀ e ∈ tagLL r b a xss, Live9 e := by
  intro e he ha
  obtain ⟨_, i, j, h2⟩ := mem_tagLL_inv he
  rw [h2, hr] at ha
  exact absurd ha (by simp)

theorem tagL_live {r : ℕ → Role} (a : ℕ) (xs : List ℕ) (hx : ∀ c ∈ xs, c ∈ ifaceCols ∨ c ∈ parseOnlyCols) :
    ∀ e ∈ tagL r a xs, Live9 e :=
  fun e he _ => hx e.1 (mem_tagL_inv he).1

theorem tagLL_live {r : ℕ → ℕ → Role} (b a : ℕ) (xss : List (List ℕ))
    (hx : ∀ c ∈ xss.flatten, c ∈ ifaceCols ∨ c ∈ parseOnlyCols) : ∀ e ∈ tagLL r b a xss, Live9 e :=
  fun e he _ => hx e.1 (mem_tagLL_inv he).1

theorem single_live9 {c : ℕ} {r : Role} (h : r.alive 9 = true → c ∈ ifaceCols ∨ c ∈ parseOnlyCols) :
    ∀ e ∈ [(c, r)], Live9 e := by
  intro e he
  rw [List.mem_singleton] at he
  subst he
  exact h

/-- **every entry of the role table alive after layer 9 has an interface or parse column** -/
theorem roleTable_live9 : ∀ e ∈ roleTable, Live9 e := by
  unfold roleTable
  simp only [List.forall_mem_append]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩,
    ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · exact tagLL_dead (fun i j => by simp [Role.alive, Role.life]) _ _ _
  · exact tagL_dead (fun i => by simp [Role.alive, Role.life]) _ _
  · exact tagL_dead (fun i => by simp [Role.alive, Role.life]) _ _
  · exact tagL_dead (fun i => by simp [Role.alive, Role.life]) _ _
  · exact tagL_dead (fun i => by simp [Role.alive, Role.life]) _ _
  · exact tagL_dead (fun i => by simp [Role.alive, Role.life]) _ _
  · exact tagL_dead (fun i => by simp [Role.alive, Role.life]) _ _
  · exact tagL_dead (fun i => by simp [Role.alive, Role.life]) _ _
  · exact tagL_dead (fun i => by simp [Role.alive, Role.life]) _ _
  · exact single_live9 (fun h => by simp [Role.alive, Role.life] at h)
  · exact tagL_dead (fun i => by simp only [Role.alive, Role.life]; split_ifs <;> simp) _ _
  · exact tagL_dead (fun i => by simp [Role.alive, Role.life]) _ _
  · exact tagLL_dead (fun i j => by simp [Role.alive, Role.life]) _ _ _
  · exact tagLL_dead (fun i j => by simp only [Role.alive, Role.life]; split_ifs <;> simp) _ _ _
  · exact tagL_live _ _ (fun c hc => Or.inl (by rw [Cols.form_eq] at hc; simp [ifaceCols, hc]))
  · exact single_live9 (fun _ => Or.inl (by rw [Cols.wf_eq]; simp [ifaceCols]))
  · exact tagL_live _ _ (fun c hc => Or.inl (by rw [Cols.name_eq] at hc; simp [ifaceCols, hc]))
  · exact tagL_live _ _ (fun c hc => Or.inl (by
      rw [Cols.number_eq] at hc; have := List.mem_of_mem_drop hc; simp [ifaceCols, this]))
  · exact tagL_live _ _ (fun c hc => Or.inl (by rw [Cols.minus_eq] at hc; simp [ifaceCols, hc]))
  · exact tagLL_live _ _ _ (fun c hc => Or.inl (by
      rw [Cols.value_eq] at hc
      obtain ⟨l, hl, hcl⟩ := List.mem_flatten.1 hc
      have : c ∈ Q4.colBit.flatten := List.mem_flatten.2 ⟨l, List.mem_of_mem_drop hl, hcl⟩
      simp [ifaceCols, this]))
  · exact tagL_live _ _ (fun c hc => Or.inl (by rw [Cols.v1_eq] at hc; simp [ifaceCols, hc]))
  · exact tagL_live _ _ (fun c hc => Or.inl (by rw [Cols.v2_eq] at hc; simp [ifaceCols, hc]))
  · exact tagLL_live _ _ _ (fun c hc => Or.inr (by rw [Cols.slotcode_eq] at hc; simp [parseOnlyCols, hc]))
  · exact single_live9 (fun _ => Or.inr (by rw [Cols.df_eq]; simp [parseOnlyCols]))
  · exact tagL_live _ _ (fun c hc => Or.inr (by rw [Cols.db_eq] at hc; simp [parseOnlyCols, hc]))
  · exact tagL_live _ _ (fun c hc => Or.inr (by rw [Cols.dv_eq] at hc; simp [parseOnlyCols, hc]))
  · exact tagL_live _ _ (fun c hc => Or.inr (by rw [Cols.hasname_eq, List.drop_one] at hc; simp [parseOnlyCols, hc]))

theorem pool_iface : ∀ c ∈ Q4.colPoolA, c ∉ ifaceCols := by decide +kernel
theorem pool_po : ∀ c ∈ Q4.colPoolA, c ∉ parseOnlyCols := by decide +kernel
theorem veto_iface : ∀ c ∈ Q4.vetoSupport, c ∉ ifaceCols := by decide +kernel
theorem veto_po : ∀ c ∈ Q4.vetoSupport, c ∉ parseOnlyCols := by decide +kernel

variable (w : ℕ → Sym)

theorem mrow_none {l c : ℕ} (h : role l c = none) : Mrow w l c = 0 := by unfold Mrow; rw [h]

theorem mrow_some {l c : ℕ} {r : Role} (h : role l c = some r) : Mrow w l c = roleVal w l r := by unfold Mrow; rw [h]

theorem mrow9_off {c : ℕ} (hi : c ∉ ifaceCols) (hp : c ∉ parseOnlyCols) : Mrow w 9 c = 0 := by
  cases h : role 9 c with
  | none => exact mrow_none w h
  | some r =>
    exfalso
    obtain ⟨e, he, rfl, _, ha⟩ := role_some h
    rcases roleTable_live9 e he ha with h1 | h1
    · exact hi h1
    · exact hp h1

/-- **the columns every row after layer 9 holds at 0** -/
theorem globOK : GlobOK (Mrow w 9) :=
  ⟨fun c hc => mrow9_off w (pool_iface c hc) (pool_po c hc), fun c hc => mrow9_off w (veto_iface c hc) (veto_po c hc),
    fun c _ _ hi hp => mrow9_off w hi hp⟩

/-! ## The interface columns after layer 9 -/

theorem mrow9_wf : Mrow w 9 cWF = ws w := mrow_some w role9_wf

theorem mrow9_form (f : Form) : Mrow w 9 (cForm f) = formVal w f.idx := by
  have h := role9_form ⟨f.idx, by cases f <;> decide⟩
  exact mrow_some w h

theorem mrow9_name (s : Fin 14) : Mrow w 9 (cName s) = nameM w s.val := mrow_some w (role9_name s)

theorem mrow9_number (s : Fin 14) : Mrow w 9 (cNumber s) = if s.val = 0 then 0 else numberF w s.val := by
  split_ifs with h
  · have e : cNumber s = Q4.colNumber.getD 0 0 := by unfold cNumber; rw [h]
    rw [e]; exact mrow_none w role9_number0
  · exact mrow_some w (role9_number s (by omega))

theorem mrow9_found (s : Fin 14) : Mrow w 9 (cFound s) = 0 := mrow_none w (role9_found s)

theorem mrow9_minus (s : Fin 14) (hs : 2 ≤ s.val) : Mrow w 9 (cMinus s) = minusS w s.val :=
  mrow_some w (role9_minus s hs)

theorem mrow9_bit (s : Fin 14) (j : Fin 9) (k : Fin 4) :
    Mrow w 9 (cBit s j k) = if s.val = 0 then 0 else valF w s.val j.val k.val := by
  have hi : 4 * j.val + k.val < 36 := by omega
  have e1 : (4 * j.val + k.val) / 4 = j.val := by omega
  have e2 : (4 * j.val + k.val) % 4 = k.val := by omega
  split_ifs with h
  · have e : cBit s j k = (Q4.colBit.getD 0 []).getD (4 * j.val + k.val) 0 := by unfold cBit; rw [h]
    rw [e]; exact mrow_none w (role9_bit0 ⟨_, hi⟩)
  · rw [show cBit s j k = (Q4.colBit.getD s.val []).getD (4 * j.val + k.val) 0 from rfl,
      mrow_some w (role9_bit s (by omega) ⟨_, hi⟩)]
    simp only [roleVal, e1, e2]

theorem mrow9_v1 (j : Fin 9) (k : Fin 4) : Mrow w 9 (cV1 j k) = v1L4 w j.val k.val := by
  have hi : 4 * j.val + k.val < 36 := by omega
  rw [show cV1 j k = Q4.colV1.getD (4 * j.val + k.val) 0 from rfl, mrow_some w (role9_v1 ⟨_, hi⟩)]
  simp only [roleVal, show ¬ (9 ≤ 3) by norm_num, if_false]
  congr 1 <;> omega

theorem mrow9_v2 (j : Fin 9) (k : Fin 4) : Mrow w 9 (cV2 j k) = v2L6 w j.val k.val := by
  have hi : 4 * j.val + k.val < 36 := by omega
  rw [show cV2 j k = Q4.colV2.getD (4 * j.val + k.val) 0 from rfl, mrow_some w (role9_v2 ⟨_, hi⟩)]
  simp only [roleVal, show ¬ (9 ≤ 5) by norm_num, if_false]
  congr 1 <;> omega

theorem mrow9_has (s : Fin 14) (hs : 1 ≤ s.val) : Mrow w 9 (cHas s) = hasF w s.val := mrow_some w (role9_has s hs)

theorem mrow9_code (s : Fin 14) (b : Fin 22) : Mrow w 9 (cCode s b) = scM w s.val b.val := mrow_some w (role9_code s b)

theorem mrow9_df : Mrow w 9 cDF = 256 * df w := mrow_some w role9_df

theorem mrow9_db (b : Fin 22) : Mrow w 9 (cDB b) = 256 * dbM w b.val := mrow_some w (role9_db b)

theorem mrow9_dv (j : Fin 9) (k : Fin 4) : Mrow w 9 (cDV j k) = 256 * dvL4 w j.val k.val := by
  have hi : 4 * j.val + k.val < 36 := by omega
  rw [show cDV j k = Q4.colDV.getD (4 * j.val + k.val) 0 from rfl, mrow_some w (role9_dv ⟨_, hi⟩)]
  simp only [roleVal]
  congr 2 <;> omega

end TM.Parse.Sem
