/-
TM.Arith.Sem.PEval2: what layer 14 (TM.Arith.Spec: a2list, z2) leaves at the MARK of a held line and of a line not held
(part of lemma G's semantic chain).
Held line: `p2_tp` (tp = [m | bal(B) x_X + x_L]), `p2_ts`, `p2_LT` ([U < W] for each comparison pair), `p2_GT`, `p2_EQ`,
`p2_cut`, `p2_zB`, `p2_iface`.  Line not held (wf = 0): `q2_tp` (1), `q2_ts` (1), `q2_LT` (0), `q2_GT` (1), `q2_EQ` (0),
`q2_cut` (0), `q2_zB` (0), `q2_iface`.
-/
import TM.Arith.Sem.PEval1
import TM.Arith.Sem.And

open TM.System1

namespace TM.Arith.Sem

open TM TM.Arith TM.Arith.Data

/-! ### Lists -/

theorem foldl_add {α : Type*} (f : α → ℤ) : ∀ (l : List α) (a : ℤ), l.foldl (fun acc x => acc + f x) a = a + (l.map f).sum
  | [], a => by simp
  | x :: l, a => by
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [foldl_add f l]
    ring

theorem list_range_single (f : ℕ → ℤ) : ∀ (n k0 : ℕ), k0 < n → (∀ k < n, k ≠ k0 → f k = 0) →
    ((List.range n).map f).sum = f k0
  | 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, k0, hk, h0 => by
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    by_cases hn : k0 = n
    · subst hn
      have : ((List.range k0).map f).sum = 0 := by
        apply List.sum_eq_zero
        intro x hx
        obtain ⟨k, hk', rfl⟩ := List.mem_map.mp hx
        exact h0 k (by have := List.mem_range.mp hk'; omega) (by have := List.mem_range.mp hk'; omega)
      rw [this, zero_add]
    · rw [list_range_single f n k0 (by omega) (fun k hk' hne => h0 k (by omega) hne), h0 n (by omega) (Ne.symm hn),
        add_zero]

theorem bits5L : ∀ n : ℕ, n < 32 →
    ((List.range 5).map fun b => (2 : ℤ) ^ b * (if n.testBit b then 1 else 0)).sum = (n : ℤ) := by decide +kernel

theorem bits4L : ∀ n : ℕ, n < 16 →
    ((List.range 4).map fun b => (2 : ℤ) ^ b * (if n.testBit b then 1 else 0)).sum = (n : ℤ) := by decide +kernel

theorem hM_two : ∀ i < 8, 2 * hM (mods.getD i 0) + 1 = (mods.getD i 0 : ℤ) := by decide
theorem mods_le29 : ∀ i < 8, mods.getD i 0 ≤ 29 := by decide
theorem mods_le13 : ∀ i < 8, 6 ≤ i → mods.getD i 0 ≤ 13 := by decide
theorem xB_len5 : ∀ i < 6, (colXB.getD i []).length = 5 := by decide
theorem xB_len4 : ∀ i < 8, 6 ≤ i → (colXB.getD i []).length = 4 := by decide

/-- the code from its bits -/
theorem xBcode_bits {y : ℕ → ℤ} {i : ℕ} (hi : i < 8) {n : ℕ} (hn : (n : ℤ) ≤ 2 * hM (mods.getD i 0))
    (hb : ∀ b < (colXB.getD i []).length, y ((colXB.getD i []).getD b 0) = if n.testBit b then 1 else 0) :
    xBcode y i = n := by
  unfold xBcode
  rw [List.map_congr_left (fun b hb' => by rw [hb b (List.mem_range.mp hb')])]
  have h2 := hM_two i hi
  have h29 := mods_le29 i hi
  by_cases h6 : i < 6
  · rw [xB_len5 i h6]
    exact bits5L n (by omega)
  · have h13 := mods_le13 i hi (by omega)
    rw [xB_len4 i hi (by omega)]
    exact bits4L n (by omega)

theorem flatMap_single {α β : Type} (g : α → β) : ∀ (l : List α), l.flatMap (fun a => [g a]) = l.map g
  | [] => rfl
  | a :: l => by rw [List.flatMap_cons, List.map_cons, flatMap_single g l]; rfl

/-- a2tp as a sum over the natural numbers k = r + h -/
theorem a2tp_list (y : ℕ → ℤ) (i : ℕ) : a2tp y i = ((List.range (2 * (hM (mods.getD i 0)).toNat + 1)).map fun (k : ℕ) =>
    if xBcode y i = ((k : ℤ) - hM (mods.getD i 0)) + hM (mods.getD i 0) then
      (if (((k : ℤ) - hM (mods.getD i 0)) * y (colXX.getD i 0) + y (colXL.getD i 0)) % (mods.getD i 0 : ℤ) = 0
        then 1 else 0)
    else 0).sum := by
  unfold a2tp
  simp [flatMap_single, Function.comp_def]

/-- the test of a code c in range: the sum over the groups r picks the group r = c - h -/
theorem a2tp_eq (y : ℕ → ℤ) {i : ℕ} (hi : i < 8) (hc0 : 0 ≤ xBcode y i) (hc1 : xBcode y i ≤ 2 * hM (mods.getD i 0)) :
    a2tp y i = if ((xBcode y i - hM (mods.getD i 0)) * y (colXX.getD i 0) + y (colXL.getD i 0)) %
      (mods.getD i 0 : ℤ) = 0 then 1 else 0 := by
  rw [a2tp_list]
  have hh : 0 ≤ hM (mods.getD i 0) := by have := hM_two i hi; have := mods_pos i hi; omega
  rw [list_range_single _ _ (xBcode y i).toNat (by omega)]
  · have e : ((xBcode y i).toNat : ℤ) = xBcode y i := by omega
    rw [e, ite_eq_left (by ring)]
  · intro k _ hne
    apply ite_eq_right
    intro h'
    apply hne
    omega

/-! ### Layer 14 at a held line -/

section held
variable {L : Line Nm} {lk : Fin 14 → Option ℕ} {z : ℕ → ℤ}

theorem z1_a2cols (har : ∀ c ∈ Q4.colArith, z c = 0) {c : ℕ} (hc : c ∈ a2cols) : z1 z c = 0 := by
  rw [z1_off (a2cols_not1 c hc), har c (a2cols_arith c hc)]

theorem z2_a2 (har : ∀ c ∈ Q4.colArith, z c = 0) {c : ℕ} {v : ℤ} (h : (c, v) ∈ a2list (z1 z)) : z2 z c = v := by
  rw [z2_at h, z1_a2cols har (mem_a2cols h), zero_add]

theorem xBcode_held (hz : ZHeld L lk z) (har : ∀ c ∈ Q4.colArith, z c = 0) (hok : lineOk L = true)
    (hsm : ∀ s v, lk s = some v → v < 10 ^ 9) {i : ℕ} (hi : i < 8) :
    xBcode (z1 z) i = balZ (mods.getD i 0) (slotVal L lk 2 : ℤ) + hM (mods.getD i 0) := by
  have hbd := balZ_bounds (mods_pos i hi) (mods_odd i hi) (slotVal L lk 2 : ℤ)
  have h2 := hM_two i hi
  obtain ⟨n, hn⟩ : ∃ n : ℕ, balZ (mods.getD i 0) (slotVal L lk 2 : ℤ) + hM (mods.getD i 0) = n :=
    ⟨(balZ (mods.getD i 0) (slotVal L lk 2 : ℤ) + hM (mods.getD i 0)).toNat, by unfold hM at *; omega⟩
  rw [hn]
  apply xBcode_bits hi (by rw [← hn]; unfold hM at *; omega)
  intro b hb
  rw [p1_xB hz har hok hsm hi hb, hn]
  simp

theorem p2_tp (hz : ZHeld L lk z) (har : ∀ c ∈ Q4.colArith, z c = 0) (hok : lineOk L = true)
    (hsm : ∀ s v, lk s = some v → v < 10 ^ 9) {i : ℕ} (hi : i < 8) :
    z2 z (colTP.getD i 0) = if (mods.getD i 0 : ℤ) ∣ balZ (mods.getD i 0) (slotVal L lk 2 : ℤ) * z1 z (colXX.getD i 0) +
      z1 z (colXL.getD i 0) then 1 else 0 := by
  rw [z2_a2 har (mem_a2_tp _ hi)]
  have hc := xBcode_held hz har hok hsm hi
  have hbd := balZ_bounds (mods_pos i hi) (mods_odd i hi) (slotVal L lk 2 : ℤ)
  have h2 := hM_two i hi
  rw [a2tp_eq (z1 z) hi (by rw [hc]; unfold hM at *; omega) (by rw [hc]; unfold hM at *; omega), hc]
  have e : balZ (mods.getD i 0) (slotVal L lk 2 : ℤ) + hM (mods.getD i 0) - hM (mods.getD i 0) =
      balZ (mods.getD i 0) (slotVal L lk 2 : ℤ) := by ring
  rw [e]
  by_cases hd : (mods.getD i 0 : ℤ) ∣ balZ (mods.getD i 0) (slotVal L lk 2 : ℤ) * z1 z (colXX.getD i 0) +
      z1 z (colXL.getD i 0)
  · rw [ite_eq_left (Int.emod_eq_zero_of_dvd hd), ite_eq_left hd]
  · rw [ite_eq_right (fun h' => hd (Int.dvd_of_emod_eq_zero h')), ite_eq_right hd]

theorem p2_ts (har : ∀ c ∈ Q4.colArith, z c = 0) {i : ℕ} (hi : i < 8) :
    z2 z (colTS.getD i 0) = if (mods.getD i 0 : ℤ) ∣ z1 z (colZS.getD i 0) then 1 else 0 := by
  rw [z2_a2 har (mem_a2_ts _ hi)]
  unfold a2ts
  by_cases hd : (mods.getD i 0 : ℤ) ∣ z1 z (colZS.getD i 0)
  · rw [ite_eq_left (Int.emod_eq_zero_of_dvd hd), ite_eq_left hd]
  · rw [ite_eq_right (fun h' => hd (Int.dvd_of_emod_eq_zero h')), ite_eq_right hd]

end held

theorem p2_iface (z : ℕ → ℤ) {c : ℕ} (hc : c ∈ ifaceCols) : z2 z c = z c := by
  rw [z2_off (iface_not_a2 c hc), p1_iface z hc]

end TM.Arith.Sem
