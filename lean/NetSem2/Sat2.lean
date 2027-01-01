/-
NetSem2.Sat2: contract v2 can be met.  The machine that rounds every exact result once (stage one's `NetSem.ideal`), with a residual
addition that returns plus zero when the exact sum is zero (as IEEE rounding to nearest does for +0 + +-0), meets it, for any shapes and
lengths, and for sequences up to 262144 tokens in the attention clause.
-/
import NetSem2.Contract
import NetSem.Ideal

open scoped BigOperators
open B16 NetSem

namespace NetSem2

/-- the ideal machine, with plus zero for exact zero sums -/
noncomputable def ideal2 (eps base : ℝ) : Kernel :=
  { ideal eps base with
    add := fun x y i => by classical exact if (x i).val + (y i).val = 0 then 0#16 else rnd ((x i).val + (y i).val) }

theorem zero_round : IsRound 0 0#16 :=
  ⟨by decide, fun b _ => by simp [B16.val, B16.ival, B16.mag, B16.ex, B16.fr, B16.neg]⟩

theorem ideal_ok2 {eps base : ℝ} {m0 Tmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ} (hT : Tmax ≤ 262144) :
    (ideal2 eps base).Ok2 eps m0 Tmax Ws Ns where
  add_ok := fun x y i _ _ _ => by
    show IsRound _ (if (x i).val + (y i).val = 0 then 0#16 else rnd ((x i).val + (y i).val))
    split_ifs with h
    · rw [h]; exact zero_round
    · exact rnd_ok _
  add_pz := fun x y i hx _ hy => by
    show (if (x i).val + (y i).val = 0 then 0#16 else rnd ((x i).val + (y i).val)) = 0#16
    rw [if_pos (by rw [hx, hy, val_zero16, add_zero])]
  mul_ok := fun x y i _ _ _ => rnd_ok _
  lin_ok := fun w x p i _ _ _ _ => ⟨_, ⟨by rw [sub_self, abs_zero]; positivity, fun h => Finset.sum_eq_zero fun j _ => h j,
    fun _ _ _ _ _ => rfl⟩, rnd_ok _⟩
  rms_ok := fun x i _ _ _ c => ⟨_, by rw [sub_self, abs_zero]; positivity, rnd_ok _⟩
  silu_neg := (ideal_ok (eps := eps) (base := base) (m0 := m0) (Pmax := 0) (Ws := Ws) (Ns := Ns)).silu_neg
  silu_zero := (ideal_ok (eps := eps) (base := base) (m0 := m0) (Pmax := 0) (Ws := Ws) (Ns := Ns)).silu_zero
  silu_pos := (ideal_ok (eps := eps) (base := base) (m0 := m0) (Pmax := 0) (Ws := Ws) (Ns := Ns)).silu_pos
  silu_bd := (ideal_ok (eps := eps) (base := base) (m0 := m0) (Pmax := 0) (Ws := Ws) (Ns := Ns)).silu_bd
  rope_bd := (ideal_ok (eps := eps) (base := base) (m0 := m0) (Pmax := 0) (Ws := Ws) (Ns := Ns)).rope_bd
  attn_bd := fun q k v hc hc2 hT' => (ideal_ok (eps := eps) (base := base) (m0 := m0) (Pmax := 0) (Ws := Ws) (Ns := Ns)).attn_bd
    q k v hc hc2 (hT'.trans hT)

/-- some machine meets contract v2, for every choice of the constants -/
theorem contract2_satisfiable (eps : ℝ) (m0 Tmax : ℕ) (Ws : Finset (ℕ × ℕ)) (Ns : Finset ℕ) (hT : Tmax ≤ 262144) :
    ∃ K : Kernel, K.Ok2 eps m0 Tmax Ws Ns := ⟨ideal2 eps 1, ideal_ok2 hT⟩

end NetSem2
