/-
NetSem.Orig: the original layers after the added one.  Their outputs are bounded, so they cannot change the written answer: entries of
the answer vector keep their exact bits, all other entries stay small.
-/
import NetSem.Write

open scoped BigOperators
open B16

namespace NetSem

variable {K : Kernel} {eps base : ℝ} {Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ} {V d H G m F T N : ℕ}

/-- a layer whose two parts never return more than `Bd` in any entry, for inputs up to 2^56 -/
def LayerBd (K : Kernel) (grp : Fin H → Fin G) (L : Layer d H G m F) (Bd : ℝ) : Prop :=
  ∀ {T : ℕ} (x : Fin T → Fin d → B16), T ≤ 262144 → (∀ j c, (x j c).fin ∧ |(x j c).val| ≤ (2:ℝ) ^ (56:ℤ)) → ∀ p c,
    ((K.attnPart grp L x p c).fin ∧ |(K.attnPart grp L x p c).val| ≤ Bd) ∧ ((K.mlpPart L x p c).fin ∧ |(K.mlpPart L x p c).val| ≤ Bd)

/-- a layer all of whose weights are finite and of moderate size -/
structure Tame (L : Layer d H G m F) (Wn Wm : ℝ) : Prop where
  n1 : ∀ c, (L.n1 c).fin ∧ |(L.n1 c).val| ≤ Wn
  n2 : ∀ c, (L.n2 c).fin ∧ |(L.n2 c).val| ≤ Wn
  qn : ∀ f, (L.qn f).fin ∧ |(L.qn f).val| ≤ Wn
  kn : ∀ f, (L.kn f).fin ∧ |(L.kn f).val| ≤ Wn
  q : ∀ i c, (L.q i c).fin ∧ |(L.q i c).val| ≤ Wm
  k : ∀ i c, (L.k i c).fin ∧ |(L.k i c).val| ≤ Wm
  v : ∀ i c, (L.v i c).fin ∧ |(L.v i c).val| ≤ Wm
  o : ∀ c i, (L.o c i).fin ∧ |(L.o c i).val| ≤ Wm
  g : ∀ j c, (L.g j c).fin ∧ |(L.g j c).val| ≤ Wm
  u : ∀ j c, (L.u j c).fin ∧ |(L.u j c).val| ≤ Wm
  dn : ∀ c j, (L.dn c j).fin ∧ |(L.dn c j).val| ≤ Wm

theorem layerBd_of_tame (hK : K.Ok eps base m Pmax Ws Ns) (heps : 0 < eps) (grp : Fin H → Fin G) (L : Layer d H G m F) {Wn Wm D G0 Bd : ℝ}
    (hL : Tame L Wn Wm) (hWn : 1 ≤ Wn) (hWn2 : Wn ≤ 2 ^ 8) (hWm : 0 ≤ Wm) (hWm2 : Wm ≤ 2 ^ 10) (hd : Sz Ns d) (hm : Sz Ns (2 * m))
    (hsq : Sh Ws (Fin H × HD m) (Fin d)) (hsk : Sh Ws (Fin G × HD m) (Fin d)) (hso : Sh Ws (Fin d) (Fin H × HD m)) (hsg : Sh Ws (Fin F) (Fin d)) (hsd : Sh Ws (Fin d) (Fin F)) (hdD : (d:ℝ) ≤ D) (hHD : ((H * (2 * m) : ℕ) : ℝ) ≤ D) (hFD : (F:ℝ) ≤ D) (hDle : D ≤ 1024)
    (hG : 2 * (D * Wm * (2 * Wn * D)) + 1 ≤ G0) (hG2 : G0 ≤ 2 ^ 40) (hA : 2 * (D * Wm * (2 * G0)) + 1 ≤ Bd)
    (hM : 2 * (D * Wm * (2 * ((G0 + 1) * G0) + 1)) + 1 ≤ Bd) (hBd : Bd ≤ 2 ^ 90) : LayerBd K grp L Bd := by
  intro T x hT hx p c
  have dR : (d:ℝ) ≤ 1024 := by exact_mod_cast hd.1
  have hD0 : 0 ≤ D := le_trans (by positivity) hdD
  have hDW : 0 ≤ D * Wm := by positivity
  have hG00 : 1 ≤ G0 := le_trans (by nlinarith [mul_nonneg hDW (show 0 ≤ 2 * Wn * D by positivity)]) hG
  have hs130 : (2:ℝ) ^ (-130:ℤ) ≤ 1 := (two_zpow_small (by norm_num)).trans (by norm_num)
  have hcd : Sz Ns (Fintype.card (Fin d)) := by rw [Fintype.card_fin]; exact hd
  -- normalised rows
  have hnorm : ∀ (w : Fin d → B16), (∀ c, (w c).fin ∧ |(w c).val| ≤ Wn) → ∀ j c,
      (K.norm w x j c).fin ∧ |(K.norm w x j c).val| ≤ 2 * Wn * D := by
    intro w hw j c
    obtain ⟨h1, h2⟩ := norm_bd hK heps w x j c hWn (hWn2.trans (by norm_num)) (hw c).1 (hw c).2 (fun c => (hx j c).1) (fun c => (hx j c).2) hcd
    rw [Fintype.card_fin] at h2
    exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_left hdD (by linarith))⟩
  -- a matrix applied to rows of size at most `R`
  have hlin : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (w : ι → κ → B16) (y : Fin T → κ → B16) (j : Fin T) (i : ι) {R B : ℝ}, 0 ≤ R → R ≤ 2 ^ 85 →
      Sh Ws ι κ → (Fintype.card κ : ℝ) ≤ D → (∀ c, (w i c).fin ∧ |(w i c).val| ≤ Wm) → (∀ c, (y j c).fin ∧ |(y j c).val| ≤ R) →
      2 * (D * Wm * R) + 1 ≤ B → B ≤ 2 ^ 90 → (K.lin w y j i).fin ∧ |(K.lin w y j i).val| ≤ B := by
    intro ι κ _ _ w y j i R B hR hR2 hc1 hc2 hw hy hB hB2
    have h1 : ∑ c, |(w i c).val * (y j c).val| ≤ D * Wm * R := by
      refine (sum_abs_mul_le (fun c => (w i c).val) (fun c => (y j c).val) (fun c => (hy c).2)).trans ?_
      apply mul_le_mul_of_nonneg_right _ hR
      exact (sum_le_card (fun c => (w i c).val) (fun c => (hw c).2)).trans (mul_le_mul_of_nonneg_right hc2 hWm)
    have hcr : (Fintype.card κ : ℝ) ≤ 1024 := by exact_mod_cast hc1.1
    obtain ⟨h2, h3⟩ := lin_bd hK w y j i (fun c => (hw c).1) (fun c => (hy c).1) h1 (by norm_num at hB2 ⊢; linarith) hc1 (s := 100)
      (by norm_num) (by norm_num) (size_le (w i) (y j) hc1.1 (W := 1024 * 2 ^ 10) (X := R)
        ((sum_le_card (fun c => (w i c).val) (fun c => (hw c).2)).trans (mul_le_mul hcr hWm2 hWm (by norm_num))) (fun c => (hy c).2)
        (by norm_num at hR2 ⊢; linarith) hR)
    have h4 : (2:ℝ) ^ (100 - 124 : ℤ) ≤ 1 := (two_zpow_small (by norm_num)).trans (by norm_num)
    exact ⟨h2, h3.trans (by linarith)⟩
  have hR0 : 0 ≤ 2 * Wn * D := by positivity
  have hG90 : G0 ≤ 2 ^ 90 := hG2.trans (by norm_num)
  have hD2 : 2 * Wn * D ≤ 2 ^ 85 := by
    by_cases hWm0 : D ≤ 1024
    · calc 2 * Wn * D ≤ 2 * 2 ^ 8 * 1024 := mul_le_mul (by linarith) hWm0 hD0 (by norm_num)
        _ ≤ 2 ^ 85 := by norm_num
    · exact absurd hDle hWm0
  have hP85 : 2 * ((G0 + 1) * G0) + 1 ≤ 2 ^ 85 := by
    have : (G0 + 1) * G0 ≤ (2 ^ 40 + 1) * 2 ^ 40 := mul_le_mul (by linarith) hG2 (by linarith) (by norm_num)
    norm_num at this ⊢; linarith
  have hcdN : Sz Ns (Fintype.card (Fin d)) := by rw [Fintype.card_fin]; exact hd
  have hcdD : (Fintype.card (Fin d) : ℝ) ≤ D := by rw [Fintype.card_fin]; exact hdD
  constructor
  · -- attention part
    have ha := hnorm L.n1 hL.n1
    have ha20 : ∀ j c, (K.norm L.n1 x j c).fin ∧ |(K.norm L.n1 x j c).val| ≤ 2 ^ 20 := by
      intro j c
      obtain ⟨h1, h2⟩ := norm_bd hK heps L.n1 x j c hWn (hWn2.trans (by norm_num)) (hL.n1 c).1 (hL.n1 c).2 (fun c => (hx j c).1) (fun c => (hx j c).2) hcd
      rw [Fintype.card_fin] at h2
      refine ⟨h1, h2.trans ?_⟩
      calc 2 * Wn * (d:ℝ) ≤ 2 * 2 ^ 8 * 1024 := mul_le_mul (by linarith) dR (by positivity) (by norm_num)
        _ ≤ 2 ^ 20 := by norm_num
    have W10 : ∀ {y : ℝ}, y ≤ Wn → y ≤ 2 ^ 20 := fun h => h.trans (hWn2.trans (by norm_num))
    have W11 : ∀ {y : ℝ}, y ≤ Wm → y ≤ 2 ^ 20 := fun h => h.trans (hWm2.trans (by norm_num))
    have hin := fun j => inner_bd hK heps L hd hm hsq hsk (W := 2 ^ 20) (by norm_num) le_rfl
      (fun i c => ⟨(hL.q i c).1, W11 (hL.q i c).2⟩) (fun i c => ⟨(hL.k i c).1, W11 (hL.k i c).2⟩)
      (fun f => ⟨(hL.qn f).1, W10 (hL.qn f).2⟩) (fun f => ⟨(hL.kn f).1, W10 (hL.kn f).2⟩) (K.norm L.n1 x) j (ha20 j)
    have hv : ∀ h j f, (K.vRows grp L (K.norm L.n1 x) h j f).fin ∧ |(K.vRows grp L (K.norm L.n1 x) h j f).val| ≤ G0 :=
      fun h j f => hlin L.v (K.norm L.n1 x) j (grp h, f) hR0 hD2 hsk hcdD (hL.v (grp h, f)) (ha j) hG hG90
    have ho : ∀ (i : Fin H × HD m), (K.heads grp L (K.norm L.n1 x) i.1 p i.2).fin ∧ |(K.heads grp L (K.norm L.n1 x) i.1 p i.2).val| ≤ 2 * G0 := by
      intro i
      exact hK.attn_bd (K.qRows L (K.norm L.n1 x)) (fun h => K.kRows L (K.norm L.n1 x) (grp h)) (K.vRows grp L (K.norm L.n1 x)) (cardHD m) (by rw [cardHD]; exact hm.1) hT
        (fun a j f => ⟨((hin j).1 a f).1, ((hin j).1 a f).2.trans (by rw [h40]; norm_num)⟩)
        (fun a j f => ⟨((hin j).2 (grp a) f).1, ((hin j).2 (grp a) f).2.trans (by rw [h40]; norm_num)⟩)
        (fun a j f => ⟨(hv a j f).1, (hv a j f).2.trans (by rw [show (2:ℝ) ^ (100:ℤ) = 2 ^ 100 by norm_num]; exact hG2.trans (by norm_num))⟩) i.1 p i.2 G0
        (fun j _ => (hv i.1 j i.2).2)
    exact hlin L.o (fun p (i : Fin H × HD m) => K.heads grp L (K.norm L.n1 x) i.1 p i.2) p c (by linarith) (by norm_num at hG2 ⊢; linarith) hso
      (by rw [cardHHD]; exact hHD) (hL.o c) ho hA hBd
  · -- MLP part
    have hb := hnorm L.n2 hL.n2 p
    have hg := fun j => hlin L.g (K.norm L.n2 x) p j hR0 hD2 hsg hcdD (hL.g j) hb hG hG90
    have hu := fun j => hlin L.u (K.norm L.n2 x) p j hR0 hD2 hsg hcdD (hL.u j) hb hG hG90
    have hh : ∀ j, (K.hidden L (K.norm L.n2 x) p j).fin ∧ |(K.hidden L (K.norm L.n2 x) p j).val| ≤ 2 * ((G0 + 1) * G0) + 1 := by
      intro j
      obtain ⟨s1, s2⟩ := hK.silu_bd (fun i : Fin T × Fin F => K.lin L.g (K.norm L.n2 x) i.1 i.2) (p, j) (hg j).1
      have s3 : |(K.silu (fun i : Fin T × Fin F => K.lin L.g (K.norm L.n2 x) i.1 i.2) (p, j)).val| ≤ G0 + 1 := s2.trans (by have := (hg j).2; simp only; linarith)
      have hP : |(K.silu (fun i : Fin T × Fin F => K.lin L.g (K.norm L.n2 x) i.1 i.2) (p, j)).val * (K.lin L.u (K.norm L.n2 x) p j).val| ≤ (G0 + 1) * G0 := by
        rw [abs_mul]; exact mul_le_mul s3 (hu j).2 (abs_nonneg _) (by linarith)
      have hP2 : (G0 + 1) * G0 ≤ (2 ^ 40 + 1) * 2 ^ 40 := mul_le_mul (by linarith) hG2 (by linarith) (by norm_num)
      have hP3 : (0:ℝ) ≤ (G0 + 1) * G0 := by positivity
      have h120 : (2:ℝ) ^ (120:ℤ) = 2 ^ 120 := by norm_num
      have hm1 := hK.mul_ok (K.silu (fun i : Fin T × Fin F => K.lin L.g (K.norm L.n2 x) i.1 i.2)) (fun i : Fin T × Fin F => K.lin L.u (K.norm L.n2 x) i.1 i.2)
        (p, j) s1 (hu j).1 (by rw [h120]; exact hP.trans (hP2.trans (by norm_num)))
      have he := abs_le_of_close (hm1.err (by rw [h120]; exact hP.trans (hP2.trans (by norm_num))))
      refine ⟨hm1.fin, he.trans ?_⟩
      have h134 : (2:ℝ) ^ (-134:ℤ) ≤ 1 := (two_zpow_small (by norm_num)).trans (by norm_num)
      simp only at hP ⊢
      linarith
    have hR1 : (0:ℝ) ≤ 2 * ((G0 + 1) * G0) + 1 := by
      have : (0:ℝ) ≤ (G0 + 1) * G0 := by positivity
      linarith
    exact hlin L.dn (K.hidden L (K.norm L.n2 x)) p c hR1 hP85 hsd
      (by rw [Fintype.card_fin]; exact hFD) (hL.dn c) hh hM hBd

/-- growth of a bound under one residual addition -/
noncomputable def stp (Bd y : ℝ) : ℝ := (y + Bd) * (257 / 256) + 1

/-- growth of a bound over `n` layers (two additions each) -/
noncomputable def grow (Bd : ℝ) : ℕ → ℝ → ℝ
  | 0, y => y
  | n + 1, y => grow Bd n (stp Bd (stp Bd y))

theorem le_stp {Bd y : ℝ} (hB : 0 ≤ Bd) (hy : 0 ≤ y) : y ≤ stp Bd y := by unfold stp; linarith
theorem le_grow {Bd : ℝ} (hB : 0 ≤ Bd) (n : ℕ) : ∀ {y : ℝ}, 0 ≤ y → y ≤ grow Bd n y := by
  induction n with
  | zero => intro y _; exact le_rfl
  | succ n ih =>
    intro y hy
    have h1 := le_stp hB hy
    have h2 := le_stp hB (hy.trans h1)
    exact (h1.trans h2).trans (ih ((hy.trans h1).trans h2))

/-- one residual addition: finite, bounded, and exact absorption where the entry is large -/
theorem res_step (hK : K.Ok eps base m Pmax Ws Ns) (x y : Fin T → Fin d → B16) (j : Fin T) (c : Fin d) {X Bd : ℝ} (hx : (x j c).fin) (hy : (y j c).fin)
    (hxb : |(x j c).val| ≤ X) (hyb : |(y j c).val| ≤ Bd) (hX : X ≤ 2 ^ 60) (hBd : Bd ≤ 2 ^ 90) :
    ((K.res x y j c).fin ∧ |(K.res x y j c).val| ≤ stp Bd X) ∧
      ((x j c).val ≠ 0 → |(y j c).val| ≤ |(x j c).val| / 1024 → K.res x y j c = x j c) := by
  have h120 : (2:ℝ) ^ (120:ℤ) = 2 ^ 120 := by norm_num
  have h1 : |(x j c).val + (y j c).val| ≤ X + Bd := (abs_add_le _ _).trans (add_le_add hxb hyb)
  have hb : |(x j c).val + (y j c).val| ≤ (2:ℝ) ^ (120:ℤ) := by rw [h120]; refine h1.trans ?_; norm_num at hX hBd ⊢; linarith
  have h2 := hK.add_ok (fun i : Fin T × Fin d => x i.1 i.2) (fun i => y i.1 i.2) (j, c) hx hy hb
  refine ⟨⟨h2.fin, ?_⟩, fun h0 h3 => h2.absorb hx rfl h0 h3⟩
  have h3 := abs_le_of_close (h2.err hb)
  have h134 : (2:ℝ) ^ (-134:ℤ) ≤ 1 := (two_zpow_small (by norm_num)).trans (by norm_num)
  have h4 : |(K.res x y j c).val| ≤ |(x j c).val + (y j c).val| + (|(x j c).val + (y j c).val| / 256 + (2:ℝ) ^ (-134:ℤ)) := h3
  unfold stp; linarith

/-- what is known about the residual stream at the marker and before it -/
structure Held (x : Fin T → Fin d → B16) (p : Fin T) (u : Fin d → ℤ) (eZ : ℤ) (X Y : ℝ) : Prop where
  all : ∀ j c, (x j c).fin ∧ |(x j c).val| ≤ X
  on : ∀ c, u c ≠ 0 → (x p c).val = (u c : ℝ) * (2:ℝ) ^ eZ
  off : ∀ c, u c = 0 → |(x p c).val| ≤ Y

theorem held_layer (hK : K.Ok eps base m Pmax Ws Ns) {grp : Fin H → Fin G} {L : Layer d H G m F} {Bd : ℝ} (hL : LayerBd K grp L Bd) (hB0 : 0 ≤ Bd)
    (hBd : Bd ≤ 2 ^ 90) (x : Fin T → Fin d → B16) (p : Fin T) (hT : T ≤ 262144) (u : Fin d → ℤ) (eZ : ℤ) {X Y : ℝ} (hX0 : 0 ≤ X) (h : Held x p u eZ X Y)
    (hX : stp Bd (stp Bd X) ≤ (2:ℝ) ^ (56:ℤ)) (hab : Bd ≤ (2:ℝ) ^ eZ / 1024) :
    Held (K.layer grp L x) p u eZ (stp Bd (stp Bd X)) (stp Bd (stp Bd Y)) := by
  have h1 := le_stp hB0 hX0
  have h2 := le_stp hB0 (hX0.trans h1)
  have hZ0 : (0:ℝ) < (2:ℝ) ^ eZ := by positivity
  have X56 : X ≤ (2:ℝ) ^ (56:ℤ) := (h1.trans h2).trans hX
  have X1 : stp Bd X ≤ (2:ℝ) ^ (56:ℤ) := h2.trans hX
  have b60 : (2:ℝ) ^ (56:ℤ) ≤ 2 ^ 60 := by norm_num
  -- first addition
  have hat := fun j c => (hL x hT (fun i c => ⟨(h.all i c).1, (h.all i c).2.trans X56⟩) j c).1
  set y := K.res x (K.attnPart grp L x) with hy
  have hy1 : ∀ j c, (y j c).fin ∧ |(y j c).val| ≤ stp Bd X := fun j c =>
    (res_step hK x (K.attnPart grp L x) j c (h.all j c).1 (hat j c).1 (h.all j c).2 (hat j c).2 (X56.trans b60) hBd).1
  have big : ∀ (z : Fin T → Fin d → B16) c, u c ≠ 0 → (z p c).val = (u c : ℝ) * (2:ℝ) ^ eZ → (z p c).val ≠ 0 ∧ Bd ≤ |(z p c).val| / 1024 := by
    intro z c hu hz
    have hu1 : (1:ℝ) ≤ |(u c : ℝ)| := by exact_mod_cast Int.one_le_abs hu
    have : (2:ℝ) ^ eZ ≤ |(z p c).val| := by rw [hz, abs_mul, abs_of_pos hZ0]; nlinarith
    exact ⟨abs_pos.mp (hZ0.trans_le this), hab.trans (by linarith)⟩
  have hyon : ∀ c, u c ≠ 0 → (y p c).val = (u c : ℝ) * (2:ℝ) ^ eZ := by
    intro c hu
    obtain ⟨a1, a2⟩ := big x c hu (h.on c hu)
    rw [show y p c = x p c from (res_step hK x (K.attnPart grp L x) p c (h.all p c).1 (hat p c).1 (h.all p c).2
      (hat p c).2 (X56.trans b60) hBd).2 a1 ((hat p c).2.trans a2)]
    exact h.on c hu
  have hY : ∀ c, u c = 0 → |(x p c).val| ≤ min X Y := fun c hu => le_min (h.all p c).2 (h.off c hu)
  have hyoff : ∀ c, u c = 0 → |(y p c).val| ≤ stp Bd Y := by
    intro c hu
    have := (res_step hK x (K.attnPart grp L x) p c (X := min X Y) (h.all p c).1 (hat p c).1 (hY c hu) (hat p c).2
      ((min_le_left _ _).trans (X56.trans b60)) hBd).1.2
    exact this.trans (by unfold stp; have := min_le_right X Y; linarith)
  -- second addition
  have hml := fun j c => (hL y hT (fun i c => ⟨(hy1 i c).1, (hy1 i c).2.trans X1⟩) j c).2
  have hz1 : ∀ j c, (K.layer grp L x j c).fin ∧ |(K.layer grp L x j c).val| ≤ stp Bd (stp Bd X) := fun j c =>
    (res_step hK y (K.mlpPart L y) j c (hy1 j c).1 (hml j c).1 (hy1 j c).2 (hml j c).2 (X1.trans b60) hBd).1
  refine ⟨hz1, ?_, ?_⟩
  · intro c hu
    obtain ⟨a1, a2⟩ := big y c hu (hyon c hu)
    rw [show K.layer grp L x p c = y p c from (res_step hK y (K.mlpPart L y) p c (hy1 p c).1 (hml p c).1 (hy1 p c).2
      (hml p c).2 (X1.trans b60) hBd).2 a1 ((hml p c).2.trans a2)]
    exact hyon c hu
  · intro c hu
    have hm := le_min (hy1 p c).2 (hyoff c hu)
    have := (res_step hK y (K.mlpPart L y) p c (X := min (stp Bd X) (stp Bd Y)) (hy1 p c).1 (hml p c).1 hm (hml p c).2
      ((min_le_left _ _).trans (X1.trans b60)) hBd).1.2
    exact this.trans (by
      have := min_le_right (stp Bd X) (stp Bd Y)
      show stp Bd (min (stp Bd X) (stp Bd Y)) ≤ stp Bd (stp Bd Y)
      unfold stp at *; linarith)

/-- **all original layers together** cannot change the written answer -/
theorem held_layers (hK : K.Ok eps base m Pmax Ws Ns) {grp : Fin H → Fin G} {Bd : ℝ} (hB0 : 0 ≤ Bd) (hBd : Bd ≤ 2 ^ 90) (p : Fin T) (hT : T ≤ 262144) (u : Fin d → ℤ)
    (eZ : ℤ) (hab : Bd ≤ (2:ℝ) ^ eZ / 1024) (Ls : List (Layer d H G m F)) : ∀ (x : Fin T → Fin d → B16) {X Y : ℝ},
    (∀ L ∈ Ls, LayerBd K grp L Bd) → 0 ≤ X → Held x p u eZ X Y → grow Bd Ls.length X ≤ (2:ℝ) ^ (56:ℤ) →
    Held (Ls.foldl (fun y L => K.layer grp L y) x) p u eZ (grow Bd Ls.length X) (grow Bd Ls.length Y) := by
  induction Ls with
  | nil => intro x X Y _ _ h _; exact h
  | cons L Ls ih =>
    intro x X Y hL hX0 h hX
    have h1 := le_stp hB0 hX0
    have h2 := le_stp hB0 (hX0.trans h1)
    have hstep := held_layer hK (hL L (by simp)) hB0 hBd x p hT u eZ hX0 h
      ((le_grow hB0 Ls.length ((hX0.trans h1).trans h2)).trans hX) hab
    exact ih (K.layer grp L x) (fun L' hL' => hL L' (by simp [hL'])) ((hX0.trans h1).trans h2) hstep hX

end NetSem
