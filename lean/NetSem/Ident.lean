/-
NetSem.Ident: on every position whose context holds no marker token, the added layer returns the residual stream bit for bit.
The attention part is too small to change any stored bit; the MLP part is exactly zero because every gate is below -128.
-/
import NetSem.Bounds

open scoped BigOperators
open B16

namespace NetSem

variable {K : Kernel} {eps base : ℝ} {Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ} {V d H G m F T : ℕ}

theorem sum_abs_mul_le {κ : Type} [Fintype κ] (w x : κ → ℝ) {X : ℝ} (h : ∀ j, |x j| ≤ X) :
    ∑ j, |w j * x j| ≤ (∑ j, |w j|) * X := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h j) (abs_nonneg _)

theorem sum_le_card {κ : Type} [Fintype κ] (f : κ → ℝ) {B : ℝ} (h : ∀ j, |f j| ≤ B) : ∑ j, |f j| ≤ Fintype.card κ * B := by
  calc ∑ j, |f j| ≤ ∑ _j : κ, B := Finset.sum_le_sum fun j _ => h j
    _ = Fintype.card κ * B := by simp [Finset.sum_const, Finset.card_univ]

/-- The finite conditions on the added layer `A`, the embedding table `E` and the marker `M` that make the layer silent. -/
structure Quiet (Ws : Finset (ℕ × ℕ)) (Ns : Finset ℕ) (grp : Fin H → Fin G) (A : Layer d H G m F) (E : Fin V → Fin d → B16) (M : Fin V) (eps β : ℝ) : Prop where
  dpos : 0 < d
  mpos : 0 < m
  dsz : Sz Ns d
  msz : Sz Ns (2 * m)
  sq : Sh Ws (Fin H × HD m) (Fin d)
  sk : Sh Ws (Fin G × HD m) (Fin d)
  so : Sh Ws (Fin d) (Fin H × HD m)
  sg : Sh Ws (Fin F) (Fin d)
  sd : Sh Ws (Fin d) (Fin F)
  n1 : ∀ c, (A.n1 c).fin ∧ (A.n1 c).val = 1
  n2 : ∀ c, (A.n2 c).fin ∧ (A.n2 c).val = 1
  emb : ∀ t, t ≠ M → ∀ c, (E t c).fin ∧ (E t c).val ≠ 0 ∧ |(E t c).val| ≤ 2 ^ 20
  q : ∀ i c, (A.q i c).fin ∧ |(A.q i c).val| ≤ 2 ^ 20
  k : ∀ i c, (A.k i c).fin ∧ |(A.k i c).val| ≤ 2 ^ 20
  qn : ∀ f, (A.qn f).fin ∧ |(A.qn f).val| ≤ 2 ^ 20
  kn : ∀ f, (A.kn f).fin ∧ |(A.kn f).val| ≤ 2 ^ 20
  v : ∀ i c, (A.v i c).fin
  vb : ∀ i, (∑ c, |(A.v i c).val|) * (2 * d) ≤ β
  βlo : (2:ℝ) ^ (-50:ℤ) ≤ β
  βhi : β ≤ 2 ^ 30
  o : ∀ c i, (A.o c i).fin
  ob : ∀ c, ∑ i, |(A.o c i).val| ≤ 2 ^ 20
  oz : ∀ c, (∀ i, (A.o c i).val = 0) ∨
    ∀ t, t ≠ M → 10 * β * (∑ i, |(A.o c i).val|) + (2:ℝ) ^ (-50:ℤ) ≤ |(E t c).val| / 1024
  g : ∀ j c, (A.g j c).fin
  gb : ∀ j, ∑ c, |(A.g j c).val| ≤ 2 ^ 80
  u : ∀ j c, (A.u j c).fin
  ub : ∀ j, ∑ c, |(A.u j c).val| ≤ 2 ^ 80
  dn : ∀ c j, (A.dn c j).fin
  gate : ∀ j, (∀ c, (A.g j c).val = 0) ∨ ∀ t, t ≠ M →
    ∑ c, (A.g j c).val * (E t c).val + (∑ c, |(A.g j c).val * (E t c).val|) / 100 ≤ -200 * rho eps (E t)

/-- total size of one value row and one normalised row -/
theorem Quiet.vsize {grp : Fin H → Fin G} {A : Layer d H G m F} {E : Fin V → Fin d → B16} {M : Fin V} {eps β : ℝ} (hQ : Quiet Ws Ns grp A E M eps β)
    (i : Fin G × HD m) (x : Fin d → B16) (hx : ∀ c, |(x c).val| ≤ 2 * d) : ∑ c, (|(A.v i c).val| + |(x c).val|) ≤ (2:ℝ) ^ (34:ℤ) := by
  have hd : (1:ℝ) ≤ d := by exact_mod_cast hQ.dpos
  have hd2 : (d:ℝ) ≤ 1024 := by exact_mod_cast hQ.dsz.1
  have h0 : 0 ≤ ∑ c, |(A.v i c).val| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h1 : ∑ c, |(A.v i c).val| ≤ 2 ^ 30 := by have := hQ.vb i; have := hQ.βhi; nlinarith
  exact size_le (A.v i) x (by rw [Fintype.card_fin]; exact hQ.dsz.1) h1 (X := 2 * 1024) (fun c => (hx c).trans (by linarith)) (by norm_num) (by norm_num)

theorem cardHD (m : ℕ) : Fintype.card (HD m) = 2 * m := by simp [HD]
theorem cardHHD (H m : ℕ) : Fintype.card (Fin H × HD m) = H * (2 * m) := by simp [HD]

theorem h60 : (2:ℝ) ^ (56:ℤ) = 2 ^ 56 := by norm_num
theorem h40 : (2:ℝ) ^ (40:ℤ) = 2 ^ 40 := by norm_num

/-- facts about the inside of the attention part that need only a finite, bounded input row -/
theorem inner_bd (hK : K.Ok eps base m Pmax Ws Ns) (heps : 0 < eps) (A : Layer d H G m F) 
    (dszN : Sz Ns d) (mszN : Sz Ns (2 * m)) (sqN : Sh Ws (Fin H × HD m) (Fin d)) (skN : Sh Ws (Fin G × HD m) (Fin d)) {W : ℝ} (hW : 1 ≤ W) (hW2 : W ≤ 2 ^ 20)
    (hq : ∀ i c, (A.q i c).fin ∧ |(A.q i c).val| ≤ W) (hk : ∀ i c, (A.k i c).fin ∧ |(A.k i c).val| ≤ W)
    (hqn : ∀ f, (A.qn f).fin ∧ |(A.qn f).val| ≤ W) (hkn : ∀ f, (A.kn f).fin ∧ |(A.kn f).val| ≤ W)
    (a : Fin T → Fin d → B16) (j : Fin T) (ha : ∀ c, (a j c).fin ∧ |(a j c).val| ≤ 2 ^ 20) :
    (∀ h f, (K.qRows A a h j f).fin ∧ |(K.qRows A a h j f).val| ≤ 2 ^ 36) ∧
    (∀ h f, (K.kRows A a h j f).fin ∧ |(K.kRows A a h j f).val| ≤ 2 ^ 36) := by
  have hd1 : (0:ℝ) ≤ d := by positivity
  have dsz : (d : ℝ) ≤ 2 ^ 12 := by have : (d:ℝ) ≤ 1024 := by exact_mod_cast dszN.1
                                    linarith
  have msz : ((2 * m : ℕ) : ℝ) ≤ 2 ^ 12 := by have : ((2 * m : ℕ) : ℝ) ≤ 1024 := by exact_mod_cast mszN.1
                                              linarith
  have key : ∀ {ι : Type} [Fintype ι] (w : ι → Fin d → B16), Sh Ws ι (Fin d) → (∀ i c, (w i c).fin ∧ |(w i c).val| ≤ W) → ∀ i,
      (K.lin w a j i).fin ∧ |(K.lin w a j i).val| ≤ (2:ℝ) ^ (56:ℤ) := by
    intro ι _ w hs hw i
    have h1 : ∑ c, |(w i c).val * (a j c).val| ≤ (2 ^ 12 * 2 ^ 20) * 2 ^ 20 := by
      refine (sum_abs_mul_le (fun c => (w i c).val) (fun c => (a j c).val) (fun c => (ha c).2)).trans ?_
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      refine (sum_le_card (fun c => (w i c).val) (fun c => (hw i c).2)).trans ?_
      rw [Fintype.card_fin]
      exact mul_le_mul dsz hW2 (by linarith) (by positivity)
    obtain ⟨h2, h3⟩ := lin_bd hK w a j i (fun c => (hw i c).1) (fun c => (ha c).1) h1 (by norm_num)
      hs (s := 34) (by norm_num) (by norm_num)
      (size_le _ _ (by rw [Fintype.card_fin]; exact dszN.1) (W := 2 ^ 12 * 2 ^ 20) (X := 2 ^ 20)
        ((sum_le_card (fun c => (w i c).val) (fun c => (hw i c).2)).trans (by
          rw [Fintype.card_fin]; exact mul_le_mul dsz hW2 (by linarith) (by positivity))) (fun c => (ha c).2) (by norm_num) (by norm_num))
    refine ⟨h2, h3.trans ?_⟩
    have h4 : ∀ q : ℝ, q ≤ 1 / 2 → 2 * (2 ^ 12 * 2 ^ 20 * 2 ^ 20) + q ≤ (2:ℝ) ^ 56 := by
      intro q hq; norm_num; linarith
    rw [h60]; exact h4 _ (two_zpow_small (by norm_num))
  have hcard : (Fintype.card (HD m) : ℝ) ≤ 2 ^ 12 := by rw [cardHD]; exact msz
  have hcardS : Sz Ns (Fintype.card (HD m)) := by rw [cardHD]; exact mszN
  have hnb : ∀ {n : ℕ} (w : HD m → B16), (∀ f, (w f).fin ∧ |(w f).val| ≤ W) → ∀ (y : Fin n × Fin T → HD m → B16) (h : Fin n),
      (∀ f, (y (h, j) f).fin ∧ |(y (h, j) f).val| ≤ (2:ℝ) ^ (56:ℤ)) → ∀ f,
      (K.norm w y (h, j) f).fin ∧ |(K.norm w y (h, j) f).val| ≤ 2 ^ 33 := by
    intro n w hw y h hy f
    obtain ⟨h1, h2⟩ := norm_bd hK heps w y (h, j) f hW hW2 (hw f).1 (hw f).2 (fun c => (hy c).1) (fun c => (hy c).2) hcardS
    refine ⟨h1, h2.trans ?_⟩
    calc 2 * W * (Fintype.card (HD m) : ℝ) ≤ 2 * 2 ^ 20 * 2 ^ 12 := by
          apply mul_le_mul _ hcard (by positivity) (by positivity); linarith
      _ = 2 ^ 33 := by norm_num
  constructor
  · intro h f
    obtain ⟨h1, h2⟩ := rope_bd hK (fun h p f => K.norm A.qn (fun (i : Fin H × Fin T) f => K.lin A.q a i.2 (i.1, f)) (h, p) f) h j
      (B := 2 ^ 33) (by norm_num) (by norm_num) (fun f => (hnb A.qn hqn _ h (fun f => key A.q sqN hq (h, f)) f).1)
      (fun f => (hnb A.qn hqn _ h (fun f => key A.q sqN hq (h, f)) f).2) f
    exact ⟨h1, h2.trans (by norm_num)⟩
  · intro h f
    obtain ⟨h1, h2⟩ := rope_bd hK (fun h p f => K.norm A.kn (fun (i : Fin G × Fin T) f => K.lin A.k a i.2 (i.1, f)) (h, p) f) h j
      (B := 2 ^ 33) (by norm_num) (by norm_num) (fun f => (hnb A.kn hkn _ h (fun f => key A.k skN hk (h, f)) f).1)
      (fun f => (hnb A.kn hkn _ h (fun f => key A.k skN hk (h, f)) f).2) f
    exact ⟨h1, h2.trans (by norm_num)⟩

/-- normalised rows of ordinary tokens -/
theorem ord_norm (hK : K.Ok eps base m Pmax Ws Ns) (heps : 0 < eps) {w : Fin d → B16} (hw : ∀ c, (w c).fin ∧ (w c).val = 1)
    (dszN : Sz Ns d) (x : Fin T → Fin d → B16) (j : Fin T)
    (hx : ∀ c, (x j c).fin ∧ |(x j c).val| ≤ 2 ^ 20) (c : Fin d) :
    (K.norm w x j c).fin ∧ |(K.norm w x j c).val| ≤ 2 * d ∧
      |(K.norm w x j c).val - (x j c).val / rho eps (x j)| ≤ |(x j c).val / rho eps (x j)| / 125 + (2:ℝ) ^ (-110:ℤ) := by
  have dsz : (d : ℝ) ≤ 1024 := by exact_mod_cast dszN.1
  have h1 := norm_spec hK heps w x j c (hw c).1 (by rw [(hw c).2]; norm_num) (fun c => (hx c).1)
    (fun c => (hx c).2.trans (by rw [h60]; norm_num)) (by rw [Fintype.card_fin]; exact dszN)
  have h2 := norm_bd hK heps w x j c (W := 1) le_rfl (by norm_num) (hw c).1 (by rw [(hw c).2]; norm_num) (fun c => (hx c).1)
    (fun c => (hx c).2.trans (by rw [h60]; norm_num)) (by rw [Fintype.card_fin]; exact dszN)
  rw [(hw c).2, one_mul] at h1
  rw [Fintype.card_fin, mul_one] at h2
  exact ⟨h1.1, h2.2, h1.2⟩

/-- the attention part is below the last stored bit of every entry it is added to -/
theorem attn_quiet (hK : K.Ok eps base m Pmax Ws Ns) (heps : 0 < eps) {grp : Fin H → Fin G} {A : Layer d H G m F} {E : Fin V → Fin d → B16}
    {M : Fin V} {β : ℝ} (hQ : Quiet Ws Ns grp A E M eps β) (x : Fin T → Fin d → B16) (ts : Fin T → Fin V) (p : Fin T) (hT : T ≤ 262144)
    (hall : ∀ j c, (x j c).fin ∧ |(x j c).val| ≤ 2 ^ 20) (hx : ∀ j ≤ p, x j = E (ts j) ∧ ts j ≠ M) (c : Fin d) :
    (K.attnPart grp A x p c).fin ∧ |(K.attnPart grp A x p c).val| ≤ |(x p c).val| / 1024 := by
  have dR : (d : ℝ) ≤ 1024 := by exact_mod_cast hQ.dsz.1
  have ha : ∀ j c, (K.norm A.n1 x j c).fin ∧ |(K.norm A.n1 x j c).val| ≤ 2 * d := fun j c =>
    let h := ord_norm hK heps hQ.n1 hQ.dsz x j (hall j) c
    ⟨h.1, h.2.1⟩
  have hin := fun j => inner_bd hK heps A hQ.dsz hQ.msz hQ.sq hQ.sk (W := 2 ^ 20) (by norm_num) le_rfl hQ.q hQ.k hQ.qn hQ.kn
    (K.norm A.n1 x) j (fun c => ⟨(ha j c).1, (ha j c).2.trans (by linarith)⟩)
  have hβ0 : 0 < β := lt_of_lt_of_le (by positivity) hQ.βlo
  have hv : ∀ h j f, (K.vRows grp A (K.norm A.n1 x) h j f).fin ∧
      |(K.vRows grp A (K.norm A.n1 x) h j f).val| ≤ 2 * β + (2:ℝ) ^ (34 - 124 : ℤ) := by
    intro h j f
    have h1 : ∑ c, |(A.v (grp h, f) c).val * (K.norm A.n1 x j c).val| ≤ β :=
      (sum_abs_mul_le (fun c => (A.v (grp h, f) c).val) (fun c => (K.norm A.n1 x j c).val) (fun c => (ha j c).2)).trans (hQ.vb _)
    exact lin_bd hK A.v (K.norm A.n1 x) j (grp h, f) (fun c => hQ.v _ c) (fun c => (ha j c).1) h1
      (by have := hQ.βhi; linarith [show (2:ℝ) ^ 30 ≤ 2 ^ 100 by norm_num]) hQ.sk (s := 34) (by norm_num)
      (by norm_num) (hQ.vsize (grp h, f) (K.norm A.n1 x j) (fun c => (ha j c).2))
  have hs130 := two_zpow_small (e := 34 - 124) (by norm_num)
  have ho : ∀ (i : Fin H × HD m), (K.heads grp A (K.norm A.n1 x) i.1 p i.2).fin ∧
      |(K.heads grp A (K.norm A.n1 x) i.1 p i.2).val| ≤ 2 * (2 * β + (2:ℝ) ^ (34 - 124 : ℤ)) := by
    intro i
    refine hK.attn_bd _ _ _ (cardHD m) (by rw [cardHD]; exact hQ.msz.1) hT ?_ ?_ ?_ i.1 p i.2 _ ?_
    · exact fun a j f => ⟨((hin j).1 a f).1, ((hin j).1 a f).2.trans (by rw [h40]; norm_num)⟩
    · exact fun a j f => ⟨((hin j).2 (grp a) f).1, ((hin j).2 (grp a) f).2.trans (by rw [h40]; norm_num)⟩
    · intro a j f
      refine ⟨(hv a j f).1, (hv a j f).2.trans ?_⟩
      have := hQ.βhi; have h100 : (2:ℝ) ^ (100:ℤ) = 2 ^ 100 := by norm_num
      have h101 : ∀ q : ℝ, q ≤ 1 / 2 → 2 * β + q ≤ (2:ℝ) ^ 100 := by
        intro q hq; norm_num at this ⊢; linarith
      rw [h100]; exact h101 _ hs130
    · exact fun j _ => (hv i.1 j i.2).2
  rcases hQ.oz c with h0 | h0
  · obtain ⟨h1, h2⟩ := lin_zero hK A.o (fun p (i : Fin H × HD m) => K.heads grp A (K.norm A.n1 x) i.1 p i.2) p c hQ.so
      (fun i => hQ.o c i) (fun i => (ho i).1) (fun i => by rw [h0 i, zero_mul])
    have h2' : (K.attnPart grp A x p c).val = 0 := h2
    exact ⟨h1, by rw [h2', abs_zero]; positivity⟩
  · have hS : 0 ≤ ∑ i, |(A.o c i).val| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h1 : ∑ i, |(A.o c i).val * (K.heads grp A (K.norm A.n1 x) i.1 p i.2).val| ≤ (∑ i, |(A.o c i).val|) * (2 * (2 * β + (2:ℝ) ^ (34 - 124 : ℤ))) :=
      sum_abs_mul_le (fun i => (A.o c i).val) (fun i => (K.heads grp A (K.norm A.n1 x) i.1 p i.2).val) (fun i => (ho i).2)
    obtain ⟨h2, h3⟩ := lin_bd hK A.o (fun p (i : Fin H × HD m) => K.heads grp A (K.norm A.n1 x) i.1 p i.2) p c
      (fun i => hQ.o c i) (fun i => (ho i).1) h1 (by
        have := hQ.ob c; have hb := hQ.βhi
        have h102 : ∀ q : ℝ, q ≤ 1 / 2 → 2 * (2 * β + q) ≤ 2 * (2 * 2 ^ 30 + 1 / 2) := by
          intro q hq; linarith
        calc _ ≤ (2:ℝ) ^ 20 * (2 * (2 * 2 ^ 30 + 1 / 2)) := mul_le_mul this (h102 _ hs130) (by positivity) (by positivity)
          _ ≤ 2 ^ 100 := by norm_num) hQ.so (s := 50) (by norm_num) (by norm_num)
      (size_le _ _ hQ.so.1 (hQ.ob c) (X := 2 ^ 33) (fun i => (ho i).2.trans (by
        have h103 : ∀ q : ℝ, q ≤ 1 / 2 → 2 * (2 * β + q) ≤ 2 ^ 33 := by
          intro q hq; have := hQ.βhi; norm_num at this ⊢; linarith
        exact h103 _ hs130)) (by norm_num) (by norm_num))
    refine ⟨h2, h3.trans ?_⟩
    obtain ⟨hE, hM⟩ := hx p le_rfl
    have h4 := h0 _ hM
    rw [hE]
    refine le_trans ?_ h4
    have h5 : (2:ℝ) ^ (34 - 124 : ℤ) ≤ β / 8 := by
      have e : (2:ℝ) ^ (-50:ℤ) = 2 ^ 40 * (2:ℝ) ^ (34 - 124 : ℤ) := by
        rw [show (-50:ℤ) = 40 + (34 - 124) by norm_num, zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]; norm_num
      have := hQ.βlo; rw [e] at this
      have hp : (0:ℝ) < (2:ℝ) ^ (34 - 124 : ℤ) := by positivity
      generalize (2:ℝ) ^ (34 - 124 : ℤ) = q at *
      nlinarith
    have h6 : (2:ℝ) ^ (50 - 124 : ℤ) ≤ (2:ℝ) ^ (-50:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have h7 := mul_le_mul_of_nonneg_left h5 hS
    have h8 : ∀ q q' r S : ℝ, q' ≤ r → S * q ≤ S * (β / 8) → 0 ≤ S * β → 2 * (S * (2 * (2 * β + q))) + q' ≤ 10 * β * S + r := by
      intro q q' r S a1 a2 a3; nlinarith
    exact h8 _ _ _ _ h6 h7 (by positivity)

/-- the MLP part is exactly zero on ordinary tokens -/
theorem mlp_quiet (hK : K.Ok eps base m Pmax Ws Ns) (heps : 0 < eps) {grp : Fin H → Fin G} {A : Layer d H G m F} {E : Fin V → Fin d → B16}
    {M : Fin V} {β : ℝ} (hQ : Quiet Ws Ns grp A E M eps β) (y : Fin T → Fin d → B16) (p : Fin T) (t : Fin V) (ht : t ≠ M)
    (hy : y p = E t) (c : Fin d) : (K.mlpPart A y p c).fin ∧ (K.mlpPart A y p c).val = 0 := by
  have hyb : ∀ c, (y p c).fin ∧ |(y p c).val| ≤ 2 ^ 20 := fun c => by
    have := hQ.emb _ ht c; rw [hy]; exact ⟨this.1, this.2.2⟩
  have hb := ord_norm hK heps hQ.n2 hQ.dsz y p hyb
  have dR : (d : ℝ) ≤ 1024 := by exact_mod_cast hQ.dsz.1
  have hcdN : Sz Ns (Fintype.card (Fin d)) := by rw [Fintype.card_fin]; exact hQ.dsz
  have hcd : (Fintype.card (Fin d) : ℝ) ≤ 2 ^ 13 := by rw [Fintype.card_fin]; linarith
  have hd2 : (2:ℝ) * d ≤ 2 ^ 13 := by linarith
  have hh : ∀ j, (K.hidden A (K.norm A.n2 y) p j).fin ∧ (K.hidden A (K.norm A.n2 y) p j).val = 0 := by
    intro j
    -- the gate
    have hs : (K.silu (fun i : Fin T × Fin F => K.lin A.g (K.norm A.n2 y) i.1 i.2) (p, j)).fin ∧
        (K.silu (fun i : Fin T × Fin F => K.lin A.g (K.norm A.n2 y) i.1 i.2) (p, j)).val = 0 := by
      rcases hQ.gate j with h0 | h0
      · obtain ⟨h1, h2⟩ := lin_zero hK A.g (K.norm A.n2 y) p j hQ.sg (fun c => hQ.g j c) (fun c => (hb c).1) (fun c => by rw [h0 c, zero_mul])
        exact hK.silu_zero _ (p, j) h1 h2
      · have h1 := h0 t ht
        have hr := rho_pos heps (E t)
        have hGb : ∑ c, |(A.g j c).val * (K.norm A.n2 y p c).val| ≤ 2 ^ 80 * 2 ^ 13 := by
          refine (sum_abs_mul_le (fun c => (A.g j c).val) (fun c => (K.norm A.n2 y p c).val) (fun c => (hb c).2.1.trans hd2)).trans ?_
          exact mul_le_mul_of_nonneg_right (hQ.gb j) (by positivity)
        obtain ⟨s, hs1, hs2⟩ := hK.lin_ok A.g (K.norm A.n2 y) p j hQ.sg (fun c => hQ.g j c) (fun c => (hb c).1) (hGb.trans (by norm_num))
        have hszG := size_le (A.g j) (K.norm A.n2 y p) hcdN.1 (hQ.gb j) (fun c => (hb c).2.1.trans hd2) (s := 100) (by norm_num) (by norm_num)
        have h2 : |s - ∑ c, (A.g j c).val * (K.norm A.n2 y p c).val| ≤ (∑ c, |(A.g j c).val * (K.norm A.n2 y p c).val|) / 1024 + (2:ℝ) ^ (100 - 125 : ℤ) := by
          refine (hs1.close hcdN.1 (s := 100) (by norm_num) hszG).trans ?_
          have a1 : 0 ≤ ∑ c, |(A.g j c).val * (K.norm A.n2 y p c).val| := Finset.sum_nonneg fun _ _ => abs_nonneg _
          have a2 : (Fintype.card (Fin d) : ℝ) / 8388608 ≤ 1 / 1024 := by linarith
          have a3 := mul_le_mul_of_nonneg_right a2 a1
          linarith
        set N := ∑ c, (A.g j c).val * (E t c).val with hN
        set D := ∑ c, |(A.g j c).val * (E t c).val| with hD
        set r := rho eps (E t) with hrdef
        have hq : (0:ℝ) < (2:ℝ) ^ (-110:ℤ) := by positivity
        -- compare with the exact normalised embedding
        have h3 : ∀ c, |(A.g j c).val * (K.norm A.n2 y p c).val - (A.g j c).val * (E t c).val / r| ≤
            |(A.g j c).val * (E t c).val| / r / 125 + |(A.g j c).val| * (2:ℝ) ^ (-110:ℤ) := by
          intro c
          have h4 := (hb c).2.2
          rw [hy] at h4
          rw [mul_div_assoc, ← mul_sub, abs_mul]
          refine (mul_le_mul_of_nonneg_left h4 (abs_nonneg _)).trans (le_of_eq ?_)
          rw [abs_div, abs_of_pos hr, abs_mul]; ring
        have h5 : |∑ c, (A.g j c).val * (K.norm A.n2 y p c).val - N / r| ≤ D / r / 125 + 2 ^ 80 * (2:ℝ) ^ (-110:ℤ) := by
          rw [hN, Finset.sum_div, ← Finset.sum_sub_distrib]
          refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun c _ => h3 c).trans ?_)
          rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, ← Finset.sum_mul]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (hQ.gb j) hq.le)
        have h6 : ∑ c, |(A.g j c).val * (K.norm A.n2 y p c).val| ≤ D / r * (126 / 125) + 2 ^ 80 * (2:ℝ) ^ (-110:ℤ) := by
          have h7 : ∀ c, |(A.g j c).val * (K.norm A.n2 y p c).val| ≤
              |(A.g j c).val * (E t c).val| / r * (126 / 125) + |(A.g j c).val| * (2:ℝ) ^ (-110:ℤ) := by
            intro c
            have := abs_le_of_close (h3 c)
            rw [abs_div, abs_of_pos hr] at this
            linarith
          refine (Finset.sum_le_sum fun c _ => h7 c).trans ?_
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div, ← Finset.sum_mul]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (hQ.gb j) hq.le)
        have h8 : (2:ℝ) ^ 80 * (2:ℝ) ^ (-110:ℤ) ≤ 1 / 2 := by
          have : (2:ℝ) ^ 80 * (2:ℝ) ^ (-110:ℤ) = (2:ℝ) ^ (-30:ℤ) := by
            rw [show (-30:ℤ) = 80 + (-110) by norm_num, zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]; norm_num
          rw [this]; exact two_zpow_small (by norm_num)
        have h9 : (2:ℝ) ^ (100 - 125 : ℤ) ≤ 1 / 2 := two_zpow_small (by norm_num)
        have h10 : N / r + D / r / 100 ≤ -200 := by
          have : N / r + D / r / 100 = (N + D / 100) / r := by ring
          rw [this, div_le_iff₀ hr]; exact h1
        have hDr : 0 ≤ D / r := div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) hr.le
        have h11 : s ≤ -128 := by
          have a1 := (abs_le.mp h2).2
          have a2 := (abs_le.mp h5).2
          have key : ∀ s S Sa Nr Dr u v : ℝ, s - S ≤ Sa / 1024 + v → S - Nr ≤ Dr / 125 + u → Sa ≤ Dr * (126 / 125) + u →
              u ≤ 1 / 2 → v ≤ 1 / 2 → Nr + Dr / 100 ≤ -200 → 0 ≤ Dr → s ≤ -128 := by
            intro s S Sa Nr Dr u v b1 b2 b3 b4 b5 b6 b7; linarith
          exact key _ _ _ _ _ _ _ a1 a2 h6 h8 h9 h10 hDr
        obtain ⟨b, hb1, hb2⟩ := exists_val (-128) 0 (by norm_num) (by norm_num) (by norm_num)
        have hb3 : b.val = -128 := by rw [hb2]; norm_num
        have h12 := hs2.le hb1 (by rw [hb3]; exact h11)
        rw [hb3] at h12
        exact hK.silu_neg _ (p, j) hs2.fin h12
    -- the other factor is finite, so the product is zero
    have hUb : ∑ c, |(A.u j c).val * (K.norm A.n2 y p c).val| ≤ 2 ^ 80 * 2 ^ 13 := by
      refine (sum_abs_mul_le (fun c => (A.u j c).val) (fun c => (K.norm A.n2 y p c).val) (fun c => (hb c).2.1.trans hd2)).trans ?_
      exact mul_le_mul_of_nonneg_right (hQ.ub j) (by positivity)
    have hu := lin_bd hK A.u (K.norm A.n2 y) p j (fun c => hQ.u j c) (fun c => (hb c).1) hUb (by norm_num) hQ.sg (s := 100) (by norm_num) (by norm_num)
      (size_le (A.u j) (K.norm A.n2 y p) hcdN.1 (hQ.ub j) (fun c => (hb c).2.1.trans hd2) (by norm_num) (by norm_num))
    have hm := hK.mul_ok (K.silu (fun i : Fin T × Fin F => K.lin A.g (K.norm A.n2 y) i.1 i.2))
      (fun i : Fin T × Fin F => K.lin A.u (K.norm A.n2 y) i.1 i.2) (p, j) hs.1 hu.1 (by rw [hs.2, zero_mul, abs_zero]; positivity)
    rw [hs.2, zero_mul] at hm
    exact ⟨hm.fin, hm.zero⟩
  exact lin_zero hK A.dn (K.hidden A (K.norm A.n2 y)) p c hQ.sd (fun j => hQ.dn c j) (fun j => (hh j).1) (fun j => by rw [(hh j).2, mul_zero])

/-- **Silence of the added layer.**  At every position whose context (itself included) has no marker, the layer returns its input
bit for bit, whatever the hardware does inside the contract. -/
theorem layer_quiet (hK : K.Ok eps base m Pmax Ws Ns) (heps : 0 < eps) {grp : Fin H → Fin G} {A : Layer d H G m F} {E : Fin V → Fin d → B16}
    {M : Fin V} {β : ℝ} (hQ : Quiet Ws Ns grp A E M eps β) (x : Fin T → Fin d → B16) (ts : Fin T → Fin V) (p : Fin T) (hT : T ≤ 262144)
    (hall : ∀ j c, (x j c).fin ∧ |(x j c).val| ≤ 2 ^ 20) (hx : ∀ j ≤ p, x j = E (ts j) ∧ ts j ≠ M) : K.layer grp A x p = x p := by
  obtain ⟨hE, hM⟩ := hx p le_rfl
  have hxp : ∀ c, (x p c).fin ∧ (x p c).val ≠ 0 ∧ |(x p c).val| ≤ 2 ^ 20 := fun c => by rw [hE]; exact hQ.emb _ hM c
  have h120 : (2:ℝ) ^ (120:ℤ) = 2 ^ 120 := by norm_num
  have h1 : K.res x (K.attnPart grp A x) p = x p := by
    funext c
    obtain ⟨a1, a2⟩ := attn_quiet hK heps hQ x ts p hT hall hx c
    obtain ⟨b1, b2, b3⟩ := hxp c
    have := hK.add_ok (fun i : Fin T × Fin d => x i.1 i.2) (fun i => K.attnPart grp A x i.1 i.2) (p, c) b1 a1 (by
      rw [h120]; refine (abs_add_le _ _).trans ?_
      simp only
      have := abs_nonneg (x p c).val
      linarith [show (2:ℝ) ^ 20 * 2 ≤ 2 ^ 120 by norm_num])
    exact this.absorb b1 rfl b2 a2
  have h2 := mlp_quiet hK heps hQ (K.res x (K.attnPart grp A x)) p (ts p) hM (by rw [h1, hE])
  funext c
  obtain ⟨a1, a2⟩ := h2 c
  obtain ⟨b1, b2, b3⟩ := hxp c
  have h3 : K.res x (K.attnPart grp A x) p c = x p c := by rw [h1]
  have := hK.add_ok (fun i : Fin T × Fin d => K.res x (K.attnPart grp A x) i.1 i.2)
    (fun i => K.mlpPart A (K.res x (K.attnPart grp A x)) i.1 i.2) (p, c) (by simp only [h3]; exact b1) a1 (by
      simp only [h3, a2, add_zero]; rw [h120]; linarith [show (2:ℝ) ^ 20 ≤ 2 ^ 120 by norm_num])
  simp only [h3, a2] at this
  exact this.absorb b1 rfl b2 (by rw [abs_zero]; positivity)

/-- **Guarantee (b).**  On every token sequence without the marker (up to 262144 tokens), all logits of the edited network are the same bit patterns as
those of the original, on every machine that meets the contract (both networks on the same machine with the same settings). -/
theorem logits_unchanged (hK : K.Ok eps base m Pmax Ws Ns) (heps : 0 < eps) (N : Net V d H G m F) {A : Layer d H G m F} {M : Fin V} {β : ℝ}
    (blank : Fin d → B16) (hQ : Quiet Ws Ns N.grp A N.emb M eps β) (ts : Fin T → Fin V) (hT : T ≤ 262144) (hM : ∀ p, ts p ≠ M) :
    K.logits (N.edit A M blank) ts = K.logits N ts := by
  apply logits_edit K N A M blank ts hM
  funext p
  exact layer_quiet hK heps hQ (fun p => N.emb (ts p)) ts p hT (fun j c => ⟨(hQ.emb _ (hM j) c).1, (hQ.emb _ (hM j) c).2.2⟩) (fun j _ => ⟨rfl, hM j⟩)

end NetSem
