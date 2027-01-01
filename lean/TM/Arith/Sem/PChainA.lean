/-
TM.Arith.Sem.PChainA: the inputs of layer 15 (TM.Arith.Spec) at a held line and at a line not held, as `HeldP` / `MalP`
(part of lemma G's semantic chain).
* `forall_moduli`, `prod_testsI`, `exdiv_testsI`, `divrem_testsI`, `sum_testsI`: the tests of the equations with the moduli
  indexed 0..7 as the layers index them.
* `heldP_of`: at a held line, z2 z meets `HeldP (z2 z) (lineForm L)`;  `malP_of`: at a line not held, `MalP (z2 z)`.
* `fd0_zero`, `fd0_one`, `namesZ_zero`, `tp8`, `ts8`: the conditions of layer 15 read on the codes.
-/
import TM.Arith.Sem.PEval3
import TM.Arith.Sem.Arith

open TM.System1

namespace TM.Arith.Sem

open TM TM.Arith TM.Arith.Data

/-! ### The moduli by index -/

theorem moduli_range : moduli = (List.range 8).map fun i => mods.getD i 0 := by decide

theorem forall_moduli (P : ℕ → Prop) : (∀ m ∈ moduli, P m) ↔ ∀ i < 8, P (mods.getD i 0) := by
  rw [moduli_range]
  simp

theorem prod_testsI {A B V : ℕ} (hA : A < 10 ^ 9) (hB : B < 10 ^ 9) (hV : V < 10 ^ 9) (Y : ℕ → ℤ)
    (hY : ∀ i < 8, Y i ≡ (A : ℤ) * B - V [ZMOD (mods.getD i 0 : ℤ)]) :
    (tl A + tl B < 9 ∧ ∀ i < 8, (mods.getD i 0 : ℤ) ∣ Y i) ↔ A * B = V := by
  rw [prod_iff hA hB hV, forall_moduli (fun m => (m : ℤ) ∣ (A : ℤ) * B - V)]
  apply and_congr_right
  intro _
  apply forall₂_congr
  intro i hi
  exact dvd_congr (hY i hi)

theorem exdiv_testsI {A B V : ℕ} (hA : A < 10 ^ 9) (hB : B < 10 ^ 9) (hV : V < 10 ^ 9) (Y : ℕ → ℤ)
    (hY : ∀ i < 8, Y i ≡ (V : ℤ) * B - A [ZMOD (mods.getD i 0 : ℤ)]) :
    (B ≠ 0 ∧ tl V + tl B < 9 ∧ ∀ i < 8, (mods.getD i 0 : ℤ) ∣ Y i) ↔ (B ≠ 0 ∧ V * B = A) := by
  rw [exdiv_iff hA hB hV, forall_moduli (fun m => (m : ℤ) ∣ (V : ℤ) * B - A)]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply forall₂_congr
  intro i hi
  exact dvd_congr (hY i hi)

theorem divrem_testsI {A B Q R : ℕ} (hA : A < 10 ^ 9) (hB : B < 10 ^ 9) (hQ : Q < 10 ^ 9) (hR : R < 10 ^ 9) (Y : ℕ → ℤ)
    (hY : ∀ i < 8, Y i ≡ (Q : ℤ) * B + R - A [ZMOD (mods.getD i 0 : ℤ)]) :
    (tl Q + tl B < 9 ∧ R < B ∧ ∀ i < 8, (mods.getD i 0 : ℤ) ∣ Y i) ↔ (A = Q * B + R ∧ R < B) := by
  rw [divrem_iff hA hB hQ hR, forall_moduli (fun m => (m : ℤ) ∣ (Q : ℤ) * B + R - A)]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply forall₂_congr
  intro i hi
  exact dvd_congr (hY i hi)

theorem sum_testsI {Z : ℤ} (hZ : |Z| < (bigM : ℤ)) (Y : ℕ → ℤ) (hY : ∀ i < 8, Y i ≡ Z [ZMOD (mods.getD i 0 : ℤ)]) :
    (∀ i < 8, (mods.getD i 0 : ℤ) ∣ Y i) ↔ Z = 0 := by
  rw [sum_iff hZ, forall_moduli (fun m => (m : ℤ) ∣ Z)]
  apply forall₂_congr
  intro i hi
  exact dvd_congr (hY i hi)

/-! ### The pairs -/

theorem pairV2 : ((Fld.v2, Fld.slot 2, colCmpV2s2) : Fld × Fld × List (ℕ × ℕ)) ∈ cmpPairs := by simp [cmpPairs]
theorem pairV1 : ((Fld.v1, Fld.slot 2, colCmpV1s2) : Fld × Fld × List (ℕ × ℕ)) ∈ cmpPairs := by simp [cmpPairs]
theorem pairS0 : ((Fld.slot 0, Fld.slot 1, colCmps0s1) : Fld × Fld × List (ℕ × ℕ)) ∈ cmpPairs := by simp [cmpPairs]

theorem name_sub_found_nonneg (L : Line Nm) (lk : Fin 14 → Option ℕ) (s : Fin 14) :
    0 ≤ zb (isName L s) - zb (isFound L lk s) := by
  rcases name_sub_found_01 L lk s with h | h <;> omega

/-! ### Held line -/

section held
variable {L : Line Nm} {lk : Fin 14 → Option ℕ} {z : ℕ → ℤ}

theorem z2_found' (hz : ZHeld L lk z) (s : Fin 14) : z2 z (cFound s) = zb (isFound L lk s) := by
  rw [p2_iface z (mem_found s), hz.found]

theorem z2_name' (hz : ZHeld L lk z) (s : Fin 14) : z2 z (cName s) = zb (isName L s) := by
  rw [p2_iface z (mem_name s), hz.name]

theorem fd0_zero (hz : ZHeld L lk z) : z2 z (cFound 0) = 0 ↔ freshB lk = true := by
  rw [z2_found' hz, found_zero]
  cases freshB lk <;> simp

theorem fd0_one (hz : ZHeld L lk z) : z2 z (cFound 0) = 1 ↔ freshB lk = false := by
  rw [z2_found' hz, found_zero]
  cases freshB lk <;> simp

theorem namesZ_held (hz : ZHeld L lk z) :
    namesZ (z2 z) = -(slotList.map fun s => zb (isName L s) - zb (isFound L lk s)).sum := by
  rw [namesZ_eq]
  have : (slotList.map fun s => z2 z (cFound s) - z2 z (cName s)) =
      slotList.map fun s => -(zb (isName L s) - zb (isFound L lk s)) := by
    apply List.map_congr_left
    intro s _
    rw [z2_found' hz, z2_name' hz]
    ring
  rw [this]
  induction slotList with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem namesZ_props (hz : ZHeld L lk z) : namesZ (z2 z) ≤ 0 ∧ (namesZ (z2 z) = 0 ↔ namesB L lk = true) := by
  rw [namesZ_held hz]
  obtain ⟨h0, hiff⟩ := list_nonneg_sum (fun s => zb (isName L s) - zb (isFound L lk s)) slotList
    (fun s _ => name_sub_found_nonneg L lk s)
  refine ⟨by linarith, ?_⟩
  rw [neg_eq_zero, hiff, names_code]
  constructor
  · intro h s hs
    exact h s (mem_slotList.mpr (by omega))
  · intro h s hs
    exact h s (by have := mem_slotList.mp hs; omega)

theorem tp8 (hz : ZHeld L lk z) (har : ∀ c ∈ Q4.colArith, z c = 0) (hok : lineOk L = true)
    (hsm : ∀ s v, lk s = some v → v < 10 ^ 9) :
    sum8 (z2 z) colTP ≤ 8 ∧ (sum8 (z2 z) colTP = 8 ↔ ∀ i < 8, (mods.getD i 0 : ℤ) ∣
      balZ (mods.getD i 0) (slotVal L lk 2 : ℤ) * z1 z (colXX.getD i 0) + z1 z (colXL.getD i 0)) := by
  obtain ⟨h1, h2⟩ := sum8_range (z2 z) colTP colTP_eq (fun i hi => by rw [p2_tp hz har hok hsm hi]; exact ite01_le' _)
  refine ⟨h1, ?_⟩
  rw [h2]
  apply forall₂_congr
  intro i hi
  rw [p2_tp hz har hok hsm hi]
  exact ite01_one _

theorem ts8 (har : ∀ c ∈ Q4.colArith, z c = 0) :
    sum8 (z2 z) colTS ≤ 8 ∧ (sum8 (z2 z) colTS = 8 ↔ ∀ i < 8, (mods.getD i 0 : ℤ) ∣ z1 z (colZS.getD i 0)) := by
  obtain ⟨h1, h2⟩ := sum8_range (z2 z) colTS colTS_eq (fun i hi => by rw [p2_ts har hi]; exact ite01_le' _)
  refine ⟨h1, ?_⟩
  rw [h2]
  apply forall₂_congr
  intro i hi
  rw [p2_ts har hi]
  exact ite01_one _

theorem ite01' (p : Prop) [Decidable p] : (if p then (1 : ℤ) else 0) = 0 ∨ (if p then (1 : ℤ) else 0) = 1 := by
  split_ifs <;> simp

theorem z2_cutP (hz : ZHeld L lk z) (har : ∀ c ∈ Q4.colArith, z c = 0) (hok : lineOk L = true)
    (hsm : ∀ s v, lk s = some v → v < 10 ^ 9) :
    z2 z colCutP = if 9 ≤ tl (fldVal L lk (.slot 1)) + tl (fldVal L lk (.slot 2)) then 1 else 0 := by
  rw [z2_a2 har (mem_a2_cutP _), p2_cut hz har hok hsm (mem_a1_t1 z)]

theorem z2_cutE (hz : ZHeld L lk z) (har : ∀ c ∈ Q4.colArith, z c = 0) (hok : lineOk L = true)
    (hsm : ∀ s v, lk s = some v → v < 10 ^ 9) :
    z2 z colCutE = if 9 ≤ tl (fldVal L lk .v1) + tl (fldVal L lk (.slot 2)) then 1 else 0 := by
  rw [z2_a2 har (mem_a2_cutE _), p2_cut hz har hok hsm (mem_a1_tv1 z)]

theorem z2_cutR (hz : ZHeld L lk z) (har : ∀ c ∈ Q4.colArith, z c = 0) (hok : lineOk L = true)
    (hsm : ∀ s v, lk s = some v → v < 10 ^ 9) :
    z2 z colCutR = if 9 ≤ tl (fldVal L lk .v2) + tl (fldVal L lk (.slot 2)) then 1 else 0 := by
  rw [z2_a2 har (mem_a2_cutR _), p2_cut hz har hok hsm (mem_a1_tv2 z)]

theorem z2_LTV2 (hz : ZHeld L lk z) (har : ∀ c ∈ Q4.colArith, z c = 0) (hok : lineOk L = true)
    (hsm : ∀ s v, lk s = some v → v < 10 ^ 9) :
    z2 z colLTV2s2 = if fldVal L lk .v2 < fldVal L lk (.slot 2) then 1 else 0 := by
  rw [z2_a2 har (mem_a2_LTV2 _)]
  exact p2_LT hz har hok hsm pairV2

theorem z2_LTV1 (hz : ZHeld L lk z) (har : ∀ c ∈ Q4.colArith, z c = 0) (hok : lineOk L = true)
    (hsm : ∀ s v, lk s = some v → v < 10 ^ 9) :
    z2 z colLTV1s2 = if fldVal L lk .v1 < fldVal L lk (.slot 2) then 1 else 0 := by
  rw [z2_a2 har (mem_a2_LTV1 _)]
  exact p2_LT hz har hok hsm pairV1

theorem z2_LTs0 (hz : ZHeld L lk z) (har : ∀ c ∈ Q4.colArith, z c = 0) (hok : lineOk L = true)
    (hsm : ∀ s v, lk s = some v → v < 10 ^ 9) :
    z2 z colLTs0s1 = if fldVal L lk (.slot 0) < fldVal L lk (.slot 1) then 1 else 0 := by
  rw [z2_a2 har (mem_a2_LTs0 _)]
  exact p2_LT hz har hok hsm pairS0

theorem z2_GT (hz : ZHeld L lk z) (har : ∀ c ∈ Q4.colArith, z c = 0) (hok : lineOk L = true)
    (hsm : ∀ s v, lk s = some v → v < 10 ^ 9) :
    z2 z colGTs0s1 = if fldVal L lk (.slot 1) < fldVal L lk (.slot 0) then 1 else 0 := by
  rw [z2_a2 har (mem_a2_GT _)]
  exact p2_GT hz har hok hsm

theorem z2_EQ (hz : ZHeld L lk z) (har : ∀ c ∈ Q4.colArith, z c = 0) (hok : lineOk L = true)
    (hsm : ∀ s v, lk s = some v → v < 10 ^ 9) :
    z2 z colEQs0s1 = if fldVal L lk (.slot 0) = fldVal L lk (.slot 1) then 1 else 0 := by
  rw [z2_a2 har (mem_a2_EQ _)]
  exact p2_EQ hz har hok hsm

/-- **what layer 15 reads at a held line** -/
theorem heldP_of (hz : IfaceZ L lk z) (har : ∀ c ∈ Q4.colArith, z c = 0) (hok : lineOk L = true)
    (hsm : ∀ s v, lk s = some v → v < 10 ^ 9) : HeldP (z2 z) (lineForm L) := by
  have hZ := zHeld_of_ifaceZ hz
  exact {
    wf := by rw [p2_iface z mem_wf, hz.wf]
    form := fun f => by rw [p2_iface z (mem_form f), hz.form f]
    fd0 := by rw [z2_found' hZ, found_zero]; cases freshB lk <;> simp
    nz := (namesZ_props hZ).1
    tp := (tp8 hZ har hok hsm).1
    ts := (ts8 har).1
    cutP := by rw [z2_cutP hZ har hok hsm]; exact ite01' _
    cutE := by rw [z2_cutE hZ har hok hsm]; exact ite01' _
    cutR := by rw [z2_cutR hZ har hok hsm]; exact ite01' _
    zB := by rw [p2_zB hZ har hok hsm]; exact ite01' _
    ltV2 := by rw [z2_LTV2 hZ har hok hsm]; exact ite01' _
    ltV1 := by rw [z2_LTV1 hZ har hok hsm]; exact ite01' _
    lts0 := by rw [z2_LTs0 hZ har hok hsm]; exact ite01' _
    gt := by rw [z2_GT hZ har hok hsm]; exact ite01' _
    eq := by rw [z2_EQ hZ har hok hsm]; exact ite01' _ }

end held

/-! ### A line not held -/

/-- **what layer 15 reads at a line not held** -/
theorem malP_of {z : ℕ → ℤ} (hz : MalZ z) (har : ∀ c ∈ Q4.colArith, z c = 0) : MalP (z2 z) where
  wf := by rw [p2_iface z mem_wf, hz.wf]
  form f := by rw [p2_iface z (mem_form f)]; exact hz.bits _ (mem_form f)
  found s := by rw [p2_iface z (mem_found s)]; exact hz.bits _ (mem_found s)
  name s := by rw [p2_iface z (mem_name s)]; exact hz.bits _ (mem_name s)
  tp := by
    rw [sum8_eq, colTP_eq, List.map_map, Function.comp_def]
    rw [List.map_congr_left (fun i hi => q2_tp hz.wf har (List.mem_range.mp hi))]
    decide
  ts := by
    rw [sum8_eq, colTS_eq, List.map_map, Function.comp_def]
    rw [List.map_congr_left (fun i hi => q2_ts hz.wf har (List.mem_range.mp hi))]
    decide
  ltV2 := by rw [q2_at hz.wf har (mem_a2_LTV2 _), z1_wf0 hz.wf]; exact q2_LT har pairV2
  ltV1 := by rw [q2_at hz.wf har (mem_a2_LTV1 _), z1_wf0 hz.wf]; exact q2_LT har pairV1
  lts0 := by rw [q2_at hz.wf har (mem_a2_LTs0 _), z1_wf0 hz.wf]; exact q2_LT har pairS0
  gt := by rw [q2_at hz.wf har (mem_a2_GT _), z1_wf0 hz.wf]; exact q2_GT har
  eq := by rw [q2_at hz.wf har (mem_a2_EQ _), z1_wf0 hz.wf]; exact q2_EQ har
  cutP := by rw [q2_at hz.wf har (mem_a2_cutP _), z1_wf0 hz.wf]; exact q2_cut har (mem_a1_t1 z)
  cutE := by rw [q2_at hz.wf har (mem_a2_cutE _), z1_wf0 hz.wf]; exact q2_cut har (mem_a1_tv1 z)
  cutR := by rw [q2_at hz.wf har (mem_a2_cutR _), z1_wf0 hz.wf]; exact q2_cut har (mem_a1_tv2 z)
  zB := q2_zB hz.wf har

end TM.Arith.Sem
