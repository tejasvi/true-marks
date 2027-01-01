/-
TM.Arith.Sem.PEval3: the gates of layer 15 (TM.Arith.Spec.a3gate) from the values of their inputs (part of lemma G's semantic
chain).
* `otherForms_eq`, `namesZ_eq`, `sum8_eq`: the sums in the gates as list sums.
* `HeldP y f0`: what layer 15 reads at a held line of form f0; `condP y f0`: the conditions of the unit of f0.
* `gate_held`: every unit u of a3units has max(gate, 0) = 1 exactly when u is the unit of f0 and condP holds, and 0
  otherwise.
* `MalP y`: what layer 15 reads at a line not held; `gate_mal`: every gate is at most -1.
* `a3vec_of_gates`: the vector of layer 15 when one unit or none has max(gate, 0) = 1.
-/
import TM.Arith.Sem.PEval2b

open TM.System1

namespace TM.Arith.Sem

open TM TM.Arith TM.Arith.Data

deriving instance DecidableEq for A3U

/-! ### The sums in the gates -/

/-- the sum of the nine form flags -/
def fsum9 (y : ℕ → ℤ) : ℤ := y (cForm .given) + y (cForm .product) + y (cForm .exact) + y (cForm .quot) +
  y (cForm .rem) + y (cForm .sum) + y (cForm .lt) + y (cForm .gt) + y (cForm .eq)

theorem otherForms_eq (y : ℕ → ℤ) (f : Form) : otherForms y f = fsum9 y - y (cForm f) := by
  cases f <;> simp [otherForms, fsum9] <;> ring

theorem foldl_sub {α : Type*} (p q : α → ℤ) : ∀ (l : List α) (a : ℤ),
    l.foldl (fun acc x => acc + p x - q x) a = a + (l.map fun x => p x - q x).sum
  | [], a => by simp
  | x :: l, a => by
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [foldl_sub p q l]
    ring

/-- the slots 1 to 13, as a list -/
abbrev slotList : List (Fin 14) := (List.finRange 14).filter (1 ≤ ·.val)

theorem namesZ_eq (y : ℕ → ℤ) : namesZ y = (slotList.map fun s => y (cFound s) - y (cName s)).sum := by
  unfold namesZ
  rw [foldl_sub (fun s => y (cFound s)) (fun s => y (cName s)), zero_add]

theorem slotList_length : slotList.length = 13 := by decide

theorem mem_slotList {s : Fin 14} : s ∈ slotList ↔ 1 ≤ s.val := by simp [slotList]

theorem sum8_eq (y : ℕ → ℤ) (cs : List ℕ) : sum8 y cs = (cs.map y).sum := by
  unfold sum8
  rw [foldl_add y cs 0, zero_add]

theorem colTP_eq : colTP = (List.range 8).map fun i => colTP.getD i 0 := by decide
theorem colTS_eq : colTS = (List.range 8).map fun i => colTS.getD i 0 := by decide

theorem list_nonneg_sum {α : Type*} (f : α → ℤ) : ∀ (l : List α), (∀ x ∈ l, 0 ≤ f x) →
    0 ≤ (l.map f).sum ∧ ((l.map f).sum = 0 ↔ ∀ x ∈ l, f x = 0)
  | [], _ => by simp
  | x :: l, h => by
    have h1 := h x List.mem_cons_self
    obtain ⟨h2, h3⟩ := list_nonneg_sum f l (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons, List.sum_cons, List.mem_cons, forall_eq_or_imp]
    refine ⟨by linarith, ⟨fun he => ⟨by linarith, h3.mp (by linarith)⟩, fun ⟨ha, hb⟩ => by rw [ha, h3.mpr hb]; ring⟩⟩

theorem list_sum01' (l : List ℕ) (g : ℕ → ℤ) (h : ∀ m ∈ l, g m ≤ 1) :
    (l.map g).sum ≤ l.length ∧ ((l.map g).sum = l.length ↔ ∀ m ∈ l, g m = 1) := by
  have h1 : ∀ x ∈ l.map g, x ≤ 1 := by
    intro x hx
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hx
    exact h m hm
  have hle := sum_le_length (l.map g) h1
  have hiff := and_sum (l.map g) h1
  rw [List.length_map] at hle hiff
  refine ⟨hle, ⟨fun he => ?_, fun ha => ?_⟩⟩
  · intro m hm
    exact hiff.mp (le_of_eq he.symm) (g m) (List.mem_map.mpr ⟨m, hm, rfl⟩)
  · have := hiff.mpr (fun x hx => by obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hx; exact ha m hm)
    linarith

/-- eight 0/1 tests: their sum is at most 8, and 8 exactly when all pass -/
theorem sum8_range (y : ℕ → ℤ) (cs : List ℕ) (hcs : cs = (List.range 8).map fun i => cs.getD i 0)
    (h : ∀ i < 8, y (cs.getD i 0) ≤ 1) :
    sum8 y cs ≤ 8 ∧ (sum8 y cs = 8 ↔ ∀ i < 8, y (cs.getD i 0) = 1) := by
  have hl := list_sum01' (List.range 8) (fun i => y (cs.getD i 0)) (fun i hi => h i (List.mem_range.mp hi))
  simp only [List.length_range, Nat.cast_ofNat, List.mem_range] at hl
  have e : sum8 y cs = ((List.range 8).map fun i => y (cs.getD i 0)).sum := by
    rw [sum8_eq]
    conv_lhs => rw [hcs]
    rw [List.map_map]
    rfl
  rw [e]
  exact hl

/-! ### Layer 15 at a held line -/

/-- what layer 15 reads at a held line of form f0 -/
structure HeldP (y : ℕ → ℤ) (f0 : Form) : Prop where
  wf : y cWF = 1
  form : ∀ f, y (cForm f) = if f0 = f then 1 else 0
  fd0 : y (cFound 0) = 0 ∨ y (cFound 0) = 1
  nz : namesZ y ≤ 0
  tp : sum8 y colTP ≤ 8
  ts : sum8 y colTS ≤ 8
  cutP : y colCutP = 0 ∨ y colCutP = 1
  cutE : y colCutE = 0 ∨ y colCutE = 1
  cutR : y colCutR = 0 ∨ y colCutR = 1
  zB : y colZB = 0 ∨ y colZB = 1
  ltV2 : y colLTV2s2 = 0 ∨ y colLTV2s2 = 1
  ltV1 : y colLTV1s2 = 0 ∨ y colLTV1s2 = 1
  lts0 : y colLTs0s1 = 0 ∨ y colLTs0s1 = 1
  gt : y colGTs0s1 = 0 ∨ y colGTs0s1 = 1
  eq : y colEQs0s1 = 0 ∨ y colEQs0s1 = 1

/-- the conditions of the unit of form f0 (besides its form flag and wf) -/
def condP (y : ℕ → ℤ) : Form → Prop
  | .given => y (cFound 0) = 0
  | .product => y (cFound 0) = 0 ∧ namesZ y = 0 ∧ sum8 y colTP = 8 ∧ y colCutP = 0
  | .exact => y (cFound 0) = 0 ∧ namesZ y = 0 ∧ sum8 y colTP = 8 ∧ y colCutE = 0 ∧ y colZB = 0
  | .quot => y (cFound 0) = 0 ∧ namesZ y = 0 ∧ sum8 y colTP = 8 ∧ y colCutE = 0 ∧ y colLTV2s2 = 1
  | .rem => y (cFound 0) = 0 ∧ namesZ y = 0 ∧ sum8 y colTP = 8 ∧ y colCutR = 0 ∧ y colLTV1s2 = 1
  | .sum => y (cFound 0) = 0 ∧ namesZ y = 0 ∧ sum8 y colTS = 8
  | .lt => y (cFound 0) = 1 ∧ namesZ y = 0 ∧ y colLTs0s1 = 1
  | .gt => y (cFound 0) = 1 ∧ namesZ y = 0 ∧ y colGTs0s1 = 1
  | .eq => y (cFound 0) = 1 ∧ namesZ y = 0 ∧ y colEQs0s1 = 1

instance (y : ℕ → ℤ) (f0 : Form) : Decidable (condP y f0) := by
  cases f0 <;> unfold condP <;> infer_instance

/-- the AND unit of a form -/
def unitOf (f : Form) : A3U := if f = .given then .given else .yes f

theorem fsum9_held {y : ℕ → ℤ} {f0 : Form} (h : ∀ f, y (cForm f) = if f0 = f then 1 else 0) : fsum9 y = 1 := by
  unfold fsum9
  simp only [h]
  cases f0 <;> simp

theorem own_held' {y : ℕ → ℤ} {f0 : Form} (h : ∀ f, y (cForm f) = if f0 = f then 1 else 0) (f : Form) :
    y (cForm f) - otherForms y f = if f0 = f then 1 else -1 := by
  rw [otherForms_eq, fsum9_held h, h f]
  split_ifs <;> ring

attribute [local irreducible] namesZ sum8 otherForms

theorem b01' {x : ℤ} (h : x = 0 ∨ x = 1) : 0 ≤ x ∧ x ≤ 1 := by omega

section held
variable {y : ℕ → ℤ} {f0 : Form}

theorem gateY_other (h : HeldP y f0) {f : Form} (hf : f ≠ .given) (hne : f0 ≠ f) : a3gate y (.yes f) ≤ -1 := by
  have ho := own_held' h.form f
  rw [ite_eq_right hne] at ho
  have h1 := b01' h.fd0
  have h2 := h.nz
  have h3 := h.tp
  have h4 := h.ts
  have h5 := b01' h.cutP
  have h6 := b01' h.cutE
  have h7 := b01' h.cutR
  have h8 := b01' h.zB
  have h9 := b01' h.ltV2
  have h10 := b01' h.ltV1
  have h11 := b01' h.lts0
  have h12 := b01' h.gt
  have h13 := b01' h.eq
  have hw := h.wf
  cases f with
  | given => exact absurd rfl hf
  | product => simp only [a3gate]; omega
  | exact => simp only [a3gate]; omega
  | quot => simp only [a3gate]; omega
  | rem => simp only [a3gate]; omega
  | sum => simp only [a3gate]; omega
  | lt => simp only [a3gate]; omega
  | gt => simp only [a3gate]; omega
  | eq => simp only [a3gate]; omega

theorem gateY_own (h : HeldP y f0) (hg : f0 ≠ .given) :
    a3gate y (.yes f0) ≤ 1 ∧ (0 < a3gate y (.yes f0) ↔ condP y f0) := by
  have ho := own_held' h.form f0
  rw [ite_eq_left rfl] at ho
  have h1 := b01' h.fd0
  have h2 := h.nz
  have h3 := h.tp
  have h4 := h.ts
  have h5 := b01' h.cutP
  have h6 := b01' h.cutE
  have h7 := b01' h.cutR
  have h8 := b01' h.zB
  have h9 := b01' h.ltV2
  have h10 := b01' h.ltV1
  have h11 := b01' h.lts0
  have h12 := b01' h.gt
  have h13 := b01' h.eq
  have hw := h.wf
  cases f0 with
  | given => exact absurd rfl hg
  | product => simp only [a3gate, condP]; omega
  | exact => simp only [a3gate, condP]; omega
  | quot => simp only [a3gate, condP]; omega
  | rem => simp only [a3gate, condP]; omega
  | sum => simp only [a3gate, condP]; omega
  | lt => simp only [a3gate, condP]; omega
  | gt => simp only [a3gate, condP]; omega
  | eq => simp only [a3gate, condP]; omega

theorem gateG_other (h : HeldP y f0) (hne : f0 ≠ .given) : a3gate y .given ≤ -1 := by
  have ho := own_held' h.form .given
  rw [ite_eq_right hne] at ho
  have h1 := b01' h.fd0
  have hw := h.wf
  simp only [a3gate]
  omega

theorem gateG_own (h : HeldP y .given) : a3gate y .given ≤ 1 ∧ (0 < a3gate y .given ↔ condP y .given) := by
  have ho := own_held' h.form .given
  rw [ite_eq_left rfl] at ho
  have h1 := b01' h.fd0
  have hw := h.wf
  simp only [a3gate, condP]
  omega

theorem max_gate {g : ℤ} {p : Prop} [Decidable p] (h1 : g ≤ 1) (h2 : 0 < g ↔ p) : max g 0 = if p then 1 else 0 := by
  by_cases hp : p
  · rw [ite_eq_left hp]; have := h2.mpr hp; omega
  · rw [ite_eq_right hp]; have : ¬ (0 < g) := fun h' => hp (h2.mp h'); omega

/-- **the gates at a held line**: max(gate, 0) is 1 for the unit of f0 under its conditions, 0 otherwise -/
theorem gate_held (h : HeldP y f0) (u : A3U) (hu : u ∈ a3units) :
    max (a3gate y u) 0 = if condP y f0 ∧ u = unitOf f0 then 1 else 0 := by
  simp only [a3units, yesForms, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | ⟨f, hf, rfl⟩
  · by_cases hg : f0 = .given
    · subst hg
      obtain ⟨h1, h2⟩ := gateG_own h
      rw [max_gate h1 h2]
      simp [unitOf]
    · have := gateG_other h hg
      rw [ite_eq_right (fun h' => by
        have e := h'.2
        unfold unitOf at e
        rw [ite_eq_right hg] at e
        exact A3U.noConfusion e)]
      omega
  · have hfg : f ≠ .given := by
      intro e; subst e
      simp at hf
    by_cases hff : f0 = f
    · subst hff
      obtain ⟨h1, h2⟩ := gateY_own h hfg
      rw [max_gate h1 h2]
      simp [unitOf, hfg]
    · have := gateY_other h hfg hff
      rw [ite_eq_right (fun h' => by
        have e := h'.2
        unfold unitOf at e
        by_cases h0 : f0 = .given
        · rw [ite_eq_left h0] at e; exact A3U.noConfusion e
        · rw [ite_eq_right h0] at e; exact hff (A3U.yes.inj e).symm)]
      omega

end held

/-! ### Layer 15 at a line not held -/

/-- what layer 15 reads at a line not held -/
structure MalP (y : ℕ → ℤ) : Prop where
  wf : y cWF = 0
  form : ∀ f, y (cForm f) = 0 ∨ y (cForm f) = 1
  found : ∀ s, y (cFound s) = 0 ∨ y (cFound s) = 1
  name : ∀ s, y (cName s) = 0 ∨ y (cName s) = 1
  tp : sum8 y colTP = 8
  ts : sum8 y colTS = 8
  ltV2 : y colLTV2s2 = 0
  ltV1 : y colLTV1s2 = 0
  lts0 : y colLTs0s1 = 0
  gt : y colGTs0s1 = 1
  eq : y colEQs0s1 = 0
  cutP : y colCutP = 0
  cutE : y colCutE = 0
  cutR : y colCutR = 0
  zB : y colZB = 0

theorem namesZ_le13 {y : ℕ → ℤ} (hfd : ∀ s, y (cFound s) = 0 ∨ y (cFound s) = 1)
    (hnm : ∀ s, y (cName s) = 0 ∨ y (cName s) = 1) : namesZ y ≤ 13 := by
  rw [namesZ_eq]
  have h1 : ∀ x ∈ slotList.map (fun s => y (cFound s) - y (cName s)), x ≤ 1 := by
    intro x hx
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx
    have := hfd s; have := hnm s; omega
  have := sum_le_length _ h1
  rw [List.length_map, slotList_length] at this
  exact_mod_cast this

theorem own_le' {y : ℕ → ℤ} (hf : ∀ f, y (cForm f) = 0 ∨ y (cForm f) = 1) (f : Form) : y (cForm f) - otherForms y f ≤ 1 := by
  rw [otherForms_eq]
  unfold fsum9
  have := hf .given
  have := hf .product
  have := hf .exact
  have := hf .quot
  have := hf .rem
  have := hf .sum
  have := hf .lt
  have := hf .gt
  have := hf .eq
  cases f <;> omega

/-- **the gates at a line not held**: every unit is at most -1 -/
theorem gate_mal {y : ℕ → ℤ} (h : MalP y) (u : A3U) (hu : u ∈ a3units) : a3gate y u ≤ -1 := by
  have hn := namesZ_le13 h.found h.name
  have hw := h.wf
  have h0 := h.found 0
  have h1 := h.tp
  have h2 := h.ts
  have h3 := h.ltV2
  have h4 := h.ltV1
  have h5 := h.lts0
  have h6 := h.gt
  have h7 := h.eq
  have h8 := h.cutP
  have h9 := h.cutE
  have h10 := h.cutR
  have h11 := h.zB
  have ho := own_le' h.form
  simp only [a3units, yesForms, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | ⟨f, hf, rfl⟩
  · have := ho .given
    simp only [a3gate]
    omega
  · have := ho f
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [a3gate] <;> omega

/-! ### The vector of layer 15 -/

theorem verdict_unitOf (f : Form) (hf : f ≠ .given) : (unitOf f).verdict = .yes := by
  unfold unitOf; rw [ite_eq_right hf]; rfl

theorem list_sum_ite_zero {α : Type*} [DecidableEq α] (X : α → ℤ) (u0 : α) : ∀ (l : List α), u0 ∉ l →
    (l.map fun u => X u * (if u = u0 then 1 else 0)).sum = 0
  | [], _ => by simp
  | a :: l, h => by
    simp only [List.mem_cons, not_or] at h
    simp only [List.map_cons, List.sum_cons]
    rw [list_sum_ite_zero X u0 l h.2, ite_eq_right (fun e => h.1 e.symm)]
    ring

theorem list_sum_ite {α : Type*} [DecidableEq α] (X : α → ℤ) (u0 : α) : ∀ (l : List α), l.Nodup → u0 ∈ l →
    (l.map fun u => X u * (if u = u0 then 1 else 0)).sum = X u0
  | [], _, h => by simp at h
  | a :: l, hnd, h => by
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.sum_cons]
    by_cases ha : a = u0
    · subst ha
      rw [ite_eq_left rfl, list_sum_ite_zero X a l hnd.1]
      ring
    · have h' : u0 ∈ l := by
        rcases List.mem_cons.mp h with e | e
        · exact absurd e.symm ha
        · exact e
      rw [ite_eq_right ha, list_sum_ite X u0 l hnd.2 h']
      ring

theorem a3units_nodup : a3units.Nodup := by decide

/-- with max(gate, 0) = [u = u0] for one unit u0 of a3units, layer 15 writes u_v of u0's verdict -/
theorem a3vec_one (y : ℕ → ℤ) (u0 : A3U) (hu0 : u0 ∈ a3units)
    (hg : ∀ u ∈ a3units, max (a3gate y u) 0 = if u = u0 then 1 else 0) (c : Fin dq) :
    a3vec y c = uVec u0.verdict c := by
  unfold a3vec
  rw [List.map_congr_left (fun u hu => by rw [hg u hu])]
  rw [list_sum_ite (fun u => uVec u.verdict c - uVec .no c) u0 a3units a3units_nodup hu0]
  ring

/-- with every max(gate, 0) = 0, layer 15 writes u_NO -/
theorem a3vec_none (y : ℕ → ℤ) (hg : ∀ u ∈ a3units, max (a3gate y u) 0 = 0) (c : Fin dq) : a3vec y c = uVec .no c := by
  unfold a3vec
  have : (a3units.map fun u => (uVec u.verdict c - uVec .no c) * max (a3gate y u) 0).sum = 0 := by
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    rw [hg u hu, mul_zero]
  rw [this, add_zero]

end TM.Arith.Sem
