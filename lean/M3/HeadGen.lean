/-
M3.HeadGen: one attention head, from bounds on the exactly rotated dot products to the exact output.
The query row before the rotation is `Xq h p`, the key rows `Xk (grp h) j`; `exDot` is their exactly rotated dot product and
`slk` the rotation slack of `rot_dot_close`.  `head_pick`: if the position js is at least 200 (in score) above every other visible
position, the head returns its value (contract clause attn_pick).  `head_zero`: if the positions of a set F all carry value 0 and
everything outside F is 200 below the level that F reaches, the head returns 0 (clause attn_zero of contract v3).  `head_bd`: in any case the output
is finite and at most twice the largest visible value (clause attn_bd).
-/
import M3.Score
import M3.AttnZero
import NetSem.Ident

open scoped BigOperators
open B16 NetSem

namespace NetSem2.M3

variable {K : Kernel} {eps base : ℝ} {m Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}

/-- the rotation slack of a query row and a key row -/
noncomputable def slk {m : ℕ} (x y : HD m → B16) : ℝ :=
  sig * ∑ i, psz (fun f => (x f).val) i * psz (fun f => (y f).val) i + m * (2:ℝ) ^ (-80:ℤ)

/-- the exactly rotated dot product of a query row at position p and a key row at position j -/
noncomputable def exD (base : ℝ) {m T : ℕ} (x y : HD m → B16) (p j : Fin T) : ℝ :=
  exDot base (fun f => (x f).val) (fun f => (y f).val) ((p.val:ℝ) - j.val)

theorem sqrt_card_pos {m : ℕ} (hm : 0 < m) : 0 < Real.sqrt (Fintype.card (HD m)) := by
  apply Real.sqrt_pos.mpr
  have : 0 < Fintype.card (HD m) := Fintype.card_pos_iff.mpr ⟨(0, ⟨0, hm⟩)⟩
  exact_mod_cast this

theorem score_near (hK : K.Ok3 eps base m Tmax Pmax Ws Ns) (hm0 : 0 < m) {T H G : ℕ} (Xq : Fin H → Fin T → HD m → B16)
    (Xk : Fin G → Fin T → HD m → B16) (h : Fin H) (g : Fin G) (p j : Fin T) (hp : p.val < Pmax) (hj : j.val < Pmax)
    (hX : ∀ f, (Xq h p f).fin ∧ |(Xq h p f).val| ≤ (2:ℝ) ^ (40:ℤ)) (hY : ∀ f, (Xk g j f).fin ∧ |(Xk g j f).val| ≤ (2:ℝ) ^ (40:ℤ)) :
    exD base (Xq h p) (Xk g j) p j - slk (Xq h p) (Xk g j) ≤ score (K.rope Xq h p) (K.rope Xk g j) * Real.sqrt (Fintype.card (HD m)) ∧
    score (K.rope Xq h p) (K.rope Xk g j) * Real.sqrt (Fintype.card (HD m)) ≤ exD base (Xq h p) (Xk g j) p j + slk (Xq h p) (Xk g j) := by
  have h1 := rot_dot_close hK Xq Xk h g p j hp hj (fun f => (hX f).1) (fun f => (hX f).2) (fun f => (hY f).1) (fun f => (hY f).2)
  have hs := sqrt_card_pos hm0
  have e : score (K.rope Xq h p) (K.rope Xk g j) * Real.sqrt (Fintype.card (HD m)) = ∑ f, (K.rope Xq h p f).val * (K.rope Xk g j f).val := by
    unfold score; rw [div_mul_cancel₀ _ hs.ne']
  rw [e]
  unfold exD slk
  constructor <;> linarith [abs_le.mp h1]

/-- **exact copy** of the value at js, from a lower bound L of its exactly rotated dot product (slack included) and upper bounds
of all others 200 * sqrt(head size) below L -/
theorem head_pick (hK : K.Ok3 eps base m Tmax Pmax Ws Ns) (hm0 : 0 < m) {T H G : ℕ} (Xq : Fin H → Fin T → HD m → B16)
    (Xk : Fin G → Fin T → HD m → B16) (Vr : Fin H → Fin T → HD m → B16) (grp : Fin H → Fin G) (hm : 2 * m ≤ 1024) (hT : T ≤ Tmax)
    (hqa : ∀ a j f, (K.rope Xq a j f).fin ∧ |(K.rope Xq a j f).val| ≤ (2:ℝ) ^ (40:ℤ))
    (hka : ∀ a j f, (K.rope Xk (grp a) j f).fin ∧ |(K.rope Xk (grp a) j f).val| ≤ (2:ℝ) ^ (40:ℤ))
    (hva : ∀ a j f, (Vr a j f).fin ∧ |(Vr a j f).val| ≤ (2:ℝ) ^ (100:ℤ))
    (h : Fin H) (p js : Fin T) (hjs : js ≤ p) (hpP : p.val < Pmax)
    (hxq : ∀ f, (Xq h p f).fin ∧ |(Xq h p f).val| ≤ (2:ℝ) ^ (40:ℤ))
    (hxk : ∀ j ≤ p, ∀ f, (Xk (grp h) j f).fin ∧ |(Xk (grp h) j f).val| ≤ (2:ℝ) ^ (40:ℤ))
    (hsz : ∀ j ≤ p, ∑ f, |(K.rope Xq h p f).val * (K.rope Xk (grp h) j f).val| ≤ 4096 * Real.sqrt (Fintype.card (HD m)))
    (L : ℝ) (hL : L ≤ exD base (Xq h p) (Xk (grp h) js) p js - slk (Xq h p) (Xk (grp h) js))
    (hU : ∀ j ≤ p, j ≠ js → exD base (Xq h p) (Xk (grp h) j) p j + slk (Xq h p) (Xk (grp h) j) + 200 * Real.sqrt (Fintype.card (HD m)) ≤ L)
    (f : HD m) (hn : Nrm (Vr h js f)) :
    (K.attn (K.rope Xq) (fun a => K.rope Xk (grp a)) Vr h p f).fin ∧
      (K.attn (K.rope Xq) (fun a => K.rope Xk (grp a)) Vr h p f).val = (Vr h js f).val := by
  have hs := sqrt_card_pos hm0
  refine hK.attn_pick (K.rope Xq) (fun a => K.rope Xk (grp a)) Vr (cardHD m) (by rw [cardHD]; exact hm) hT hqa hka hva h p js hjs
    hsz ?_ f hn
  intro j hj hne
  have hjP : j.val < Pmax := lt_of_le_of_lt (Fin.le_def.mp hj) hpP
  have hjsP : js.val < Pmax := lt_of_le_of_lt (Fin.le_def.mp hjs) hpP
  obtain ⟨-, a2⟩ := score_near hK hm0 Xq Xk h (grp h) p j hpP hjP hxq (hxk j hj)
  obtain ⟨b1, -⟩ := score_near hK hm0 Xq Xk h (grp h) p js hpP hjsP hxq (hxk js hjs)
  have hu := hU j hj hne
  have key : (score (K.rope Xq h p) (K.rope Xk (grp h) j) + 200) * Real.sqrt (Fintype.card (HD m)) ≤
      score (K.rope Xq h p) (K.rope Xk (grp h) js) * Real.sqrt (Fintype.card (HD m)) := by
    rw [add_mul]; linarith
  exact le_of_mul_le_mul_right key hs

/-- **zero output** from bounds by classes: the positions of F carry value 0 in coordinate f and reach Lf (slack included), one of
them is visible, everything visible outside F stays 200 * sqrt(head size) below Lf -/
theorem head_zero (hK : K.Ok3 eps base m Tmax Pmax Ws Ns) (hm0 : 0 < m) {T H G : ℕ}
    (Xq : Fin H → Fin T → HD m → B16) (Xk : Fin G → Fin T → HD m → B16) (Vr : Fin H → Fin T → HD m → B16) (grp : Fin H → Fin G)
    (hm : 2 * m ≤ 1024) (hT : T ≤ Tmax)
    (hqa : ∀ a j f, (K.rope Xq a j f).fin ∧ |(K.rope Xq a j f).val| ≤ (2:ℝ) ^ (40:ℤ))
    (hka : ∀ a j f, (K.rope Xk (grp a) j f).fin ∧ |(K.rope Xk (grp a) j f).val| ≤ (2:ℝ) ^ (40:ℤ))
    (hva : ∀ a j f, (Vr a j f).fin ∧ |(Vr a j f).val| ≤ (2:ℝ) ^ (100:ℤ))
    (h : Fin H) (p : Fin T) (hpP : p.val < Pmax)
    (hxq : ∀ f, (Xq h p f).fin ∧ |(Xq h p f).val| ≤ (2:ℝ) ^ (40:ℤ))
    (hxk : ∀ j ≤ p, ∀ f, (Xk (grp h) j f).fin ∧ |(Xk (grp h) j f).val| ≤ (2:ℝ) ^ (40:ℤ))
    (hsz : ∀ j ≤ p, ∑ f, |(K.rope Xq h p f).val * (K.rope Xk (grp h) j f).val| ≤ 4096 * Real.sqrt (Fintype.card (HD m)))
    (F : Fin T → Prop) (Lf : ℝ) (j0 : Fin T) (hj0 : j0 ≤ p) (hF0 : F j0)
    (hFlo : ∀ j ≤ p, F j → Lf ≤ exD base (Xq h p) (Xk (grp h) j) p j - slk (Xq h p) (Xk (grp h) j))
    (hout : ∀ j ≤ p, ¬ F j → exD base (Xq h p) (Xk (grp h) j) p j + slk (Xq h p) (Xk (grp h) j) + 200 * Real.sqrt (Fintype.card (HD m)) ≤ Lf)
    (f : HD m) (hFv : ∀ j ≤ p, F j → (Vr h j f).val = 0) :
    (K.attn (K.rope Xq) (fun a => K.rope Xk (grp a)) Vr h p f).fin ∧
      (K.attn (K.rope Xq) (fun a => K.rope Xk (grp a)) Vr h p f).val = 0 := by
  have hs := sqrt_card_pos hm0
  refine zero_of_scores (AttnZero.of_ok3 hK) (K.rope Xq) (fun a => K.rope Xk (grp a)) Vr (cardHD m) (by rw [cardHD]; exact hm) hT hqa hka hva h p
    hsz F (Lf / Real.sqrt (Fintype.card (HD m))) j0 hj0 hF0 ?_ ?_ f hFv
  · intro j hj hFj
    have hjP : j.val < Pmax := lt_of_le_of_lt (Fin.le_def.mp hj) hpP
    obtain ⟨b1, -⟩ := score_near hK hm0 Xq Xk h (grp h) p j hpP hjP hxq (hxk j hj)
    rw [div_le_iff₀ hs]
    linarith [hFlo j hj hFj]
  · intro j hj hFj
    have hjP : j.val < Pmax := lt_of_le_of_lt (Fin.le_def.mp hj) hpP
    obtain ⟨-, a2⟩ := score_near hK hm0 Xq Xk h (grp h) p j hpP hjP hxq (hxk j hj)
    rw [le_div_iff₀ hs, add_mul]
    linarith [hout j hj hFj]

/-- **bounded output** in any case -/
theorem head_bd (hK : K.Ok3 eps base m Tmax Pmax Ws Ns) {T H G : ℕ} (Xq : Fin H → Fin T → HD m → B16)
    (Xk : Fin G → Fin T → HD m → B16) (Vr : Fin H → Fin T → HD m → B16) (grp : Fin H → Fin G) (hm : 2 * m ≤ 1024) (hT : T ≤ Tmax)
    (hqa : ∀ a j f, (K.rope Xq a j f).fin ∧ |(K.rope Xq a j f).val| ≤ (2:ℝ) ^ (40:ℤ))
    (hka : ∀ a j f, (K.rope Xk (grp a) j f).fin ∧ |(K.rope Xk (grp a) j f).val| ≤ (2:ℝ) ^ (40:ℤ))
    (hva : ∀ a j f, (Vr a j f).fin ∧ |(Vr a j f).val| ≤ (2:ℝ) ^ (100:ℤ))
    (h : Fin H) (p : Fin T) (f : HD m) (B : ℝ) (hB : ∀ j ≤ p, |(Vr h j f).val| ≤ B) :
    (K.attn (K.rope Xq) (fun a => K.rope Xk (grp a)) Vr h p f).fin ∧
      |(K.attn (K.rope Xq) (fun a => K.rope Xk (grp a)) Vr h p f).val| ≤ 2 * B :=
  hK.attn_bd (K.rope Xq) (fun a => K.rope Xk (grp a)) Vr (cardHD m) (by rw [cardHD]; exact hm) hT hqa hka hva h p f B hB

end NetSem2.M3
