/-
TM.Parse.Sem.Hcols: the head output columns of the slot layers hold 0 when the slot heads write them (lemma P; for the steps
of layers 8 and 9).  The o rows of layers 8 and 9 write the 448 slot feature columns; they lie in POOL_A, whose roles (T, the
named scratch, VEND) all die in layer 7, and no role alive after layer 7 or 8 has a POOL_A column.  So the model's rows after
layers 7 and 8 are 0 there, and with the data match so are the integer rows (`hcols_zero`).
-/
import TM.Parse.Sem.Enc0
import TM.Parse.Sem.DataMatch

namespace TM.Parse.Sem

open TM TM.System1 TM.Parse

/-- the columns that roles alive after layer 7 or 8 may have -/
def cols78 (c : ℕ) : Prop :=
  c ∈ ifaceCols ∨ c ∈ parseOnlyCols ∨ c ∈ Cols.bk ∨ c = Cols.d0 ∨ c ∈ Cols.dist.flatten

/-- an entry of the role table alive after layer 7 or 8 has one of those columns -/
def Live78 (e : ℕ × Role) : Prop := (e.2.alive 7 = true ∨ e.2.alive 8 = true) → cols78 e.1

theorem tagL_dead78 {r : ℕ → Role} (hr : ∀ i, (r i).alive 7 = false ∧ (r i).alive 8 = false) (a : ℕ) (xs : List ℕ) :
    ∀ e ∈ tagL r a xs, Live78 e := by
  intro e he ha
  obtain ⟨_, i, h2⟩ := mem_tagL_inv he
  rw [h2, (hr i).1, (hr i).2] at ha
  simp at ha

theorem tagLL_dead78 {r : ℕ → ℕ → Role} (hr : ∀ i j, (r i j).alive 7 = false ∧ (r i j).alive 8 = false) (b a : ℕ)
    (xss : List (List ℕ)) : ∀ e ∈ tagLL r b a xss, Live78 e := by
  intro e he ha
  obtain ⟨_, i, j, h2⟩ := mem_tagLL_inv he
  rw [h2, (hr i j).1, (hr i j).2] at ha
  simp at ha

theorem tagL_live78 {r : ℕ → Role} (a : ℕ) (xs : List ℕ) (hx : ∀ c ∈ xs, cols78 c) : ∀ e ∈ tagL r a xs, Live78 e :=
  fun e he _ => hx e.1 (mem_tagL_inv he).1

theorem tagLL_live78 {r : ℕ → ℕ → Role} (b a : ℕ) (xss : List (List ℕ)) (hx : ∀ c ∈ xss.flatten, cols78 c) :
    ∀ e ∈ tagLL r b a xss, Live78 e :=
  fun e he _ => hx e.1 (mem_tagLL_inv he).1

theorem single_live78 {c : ℕ} {r : Role} (h : cols78 c) : ∀ e ∈ [(c, r)], Live78 e := by
  intro e he _
  rw [List.mem_singleton] at he
  subst he
  exact h

theorem single_dead78 {c : ℕ} {r : Role} (h : r.alive 7 = false ∧ r.alive 8 = false) : ∀ e ∈ [(c, r)], Live78 e := by
  intro e he ha
  rw [List.mem_singleton] at he
  subst he
  rw [h.1, h.2] at ha
  simp at ha

theorem live9_78 {c : ℕ} (h : c ∈ ifaceCols ∨ c ∈ parseOnlyCols) : cols78 c := by
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

/-- **every entry of the role table alive after layer 7 or 8 has one of the columns cols78** -/
theorem roleTable_live78 : ∀ e ∈ roleTable, Live78 e := by
  unfold roleTable
  simp only [List.forall_mem_append]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩,
    ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · exact tagLL_dead78 (fun i j => by simp [Role.alive, Role.life]) _ _ _
  · exact tagL_dead78 (fun i => by simp [Role.alive, Role.life]) _ _
  · exact tagL_dead78 (fun i => by simp [Role.alive, Role.life]) _ _
  · exact tagL_dead78 (fun i => by simp [Role.alive, Role.life]) _ _
  · exact tagL_dead78 (fun i => by simp [Role.alive, Role.life]) _ _
  · exact tagL_live78 _ _ (fun c hc => Or.inr (Or.inr (Or.inl hc)))
  · exact tagL_dead78 (fun i => by simp [Role.alive, Role.life]) _ _
  · exact tagL_dead78 (fun i => by simp [Role.alive, Role.life]) _ _
  · exact tagL_dead78 (fun i => by simp [Role.alive, Role.life]) _ _
  · exact single_live78 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact tagL_dead78 (fun i => by simp only [Role.alive, Role.life]; split_ifs <;> simp) _ _
  · exact tagL_dead78 (fun i => by simp [Role.alive, Role.life]) _ _
  · exact tagLL_dead78 (fun i j => by simp [Role.alive, Role.life]) _ _ _
  · exact tagLL_live78 _ _ _ (fun c hc => Or.inr (Or.inr (Or.inr (Or.inr hc))))
  · exact tagL_live78 _ _ (fun c hc => live9_78 (Or.inl (by rw [Cols.form_eq] at hc; simp [ifaceCols, hc])))
  · exact single_live78 (live9_78 (Or.inl (by rw [Cols.wf_eq]; simp [ifaceCols])))
  · exact tagL_live78 _ _ (fun c hc => live9_78 (Or.inl (by rw [Cols.name_eq] at hc; simp [ifaceCols, hc])))
  · exact tagL_live78 _ _ (fun c hc => live9_78 (Or.inl (by
      rw [Cols.number_eq] at hc; have := List.mem_of_mem_drop hc; simp [ifaceCols, this])))
  · exact tagL_live78 _ _ (fun c hc => live9_78 (Or.inl (by rw [Cols.minus_eq] at hc; simp [ifaceCols, hc])))
  · exact tagLL_live78 _ _ _ (fun c hc => live9_78 (Or.inl (by
      rw [Cols.value_eq] at hc
      obtain ⟨l, hl, hcl⟩ := List.mem_flatten.1 hc
      have : c ∈ Q4.colBit.flatten := List.mem_flatten.2 ⟨l, List.mem_of_mem_drop hl, hcl⟩
      simp [ifaceCols, this])))
  · exact tagL_live78 _ _ (fun c hc => live9_78 (Or.inl (by rw [Cols.v1_eq] at hc; simp [ifaceCols, hc])))
  · exact tagL_live78 _ _ (fun c hc => live9_78 (Or.inl (by rw [Cols.v2_eq] at hc; simp [ifaceCols, hc])))
  · exact tagLL_live78 _ _ _ (fun c hc => live9_78 (Or.inr (by rw [Cols.slotcode_eq] at hc; simp [parseOnlyCols, hc])))
  · exact single_live78 (live9_78 (Or.inr (by rw [Cols.df_eq]; simp [parseOnlyCols])))
  · exact tagL_live78 _ _ (fun c hc => live9_78 (Or.inr (by rw [Cols.db_eq] at hc; simp [parseOnlyCols, hc])))
  · exact tagL_live78 _ _ (fun c hc => live9_78 (Or.inr (by rw [Cols.dv_eq] at hc; simp [parseOnlyCols, hc])))
  · exact tagL_live78 _ _ (fun c hc => live9_78 (Or.inr (by rw [Cols.hasname_eq, List.drop_one] at hc; simp [parseOnlyCols, hc])))

/-- the slot feature columns (the head output columns of layers 8 and 9) lie in POOL_A -/
theorem hcols8_pool : ∀ c ∈ hcols Data.L08.B, c ∈ Q4.colPoolA := by decide +kernel
theorem hcols9_pool : ∀ c ∈ hcols Data.L09.B, c ∈ Q4.colPoolA := by decide +kernel
/-- no POOL_A column is a column of Bk, DIST0_default or DIST -/
theorem pool_bkd : ∀ c ∈ Q4.colPoolA, c ∉ Cols.bk ∧ c ≠ Cols.d0 ∧ c ∉ Cols.dist.flatten := by decide +kernel

theorem pool_not78 {c : ℕ} (hc : c ∈ Q4.colPoolA) : ¬ cols78 c := by
  obtain ⟨h1, h2, h3⟩ := pool_bkd c hc
  rintro (h | h | h | h | h)
  · exact pool_iface c hc h
  · exact pool_po c hc h
  · exact h1 h
  · exact h2 h
  · exact h3 h

variable (w : ℕ → Sym)

theorem mrow_pool {l c : ℕ} (hl : l = 7 ∨ l = 8) (hc : c ∈ Q4.colPoolA) : Mrow w l c = 0 := by
  cases h : role l c with
  | none => exact mrow_none w h
  | some r =>
    exfalso
    obtain ⟨e, he, rfl, _, ha⟩ := role_some h
    refine pool_not78 hc (roleTable_live78 e he ?_)
    rcases hl with rfl | rfl
    · exact Or.inl ha
    · exact Or.inr ha

/-- **the head output columns of layers 8 and 9 hold 0 when the heads write them** -/
theorem hcols_zero (hm : DataMatch) (win : ℕ → ℕ) :
    (∀ c ∈ hcols Data.L08.B, zAt BsQ win 7 c = 0) ∧ (∀ c ∈ hcols Data.L09.B, zAt BsQ win 8 c = 0) := by
  constructor
  · intro c hc
    have hp := hcols8_pool c hc
    rw [hm win 7 (by omega) c (col_ok (Or.inr (Or.inr (Or.inl hp)))).1]
    exact mrow_pool _ (Or.inl rfl) hp
  · intro c hc
    have hp := hcols9_pool c hc
    rw [hm win 8 (by omega) c (col_ok (Or.inr (Or.inr (Or.inl hp)))).1]
    exact mrow_pool _ (Or.inr rfl) hp

end TM.Parse.Sem
