/-
NetSem2.Quiet2: under contract v2, the added block hands on the row of every ordinary token bit for bit, whatever stands before it,
for blocks with or without QK-norm and for any width up to 65536.  The attention part is too small to change a stored bit; the MLP part is
exactly zero because every gate is at most -128.  Consequence: the patched model gives the original logits on every sequence of ordinary
tokens, whatever the rest of the model is.
-/
import NetSem2.Bounds2

open scoped BigOperators
open B16 NetSem

namespace NetSem2

variable {K : Kernel} {eps : ℝ} {Tmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ} {V d H G m F T : ℕ}

/-- The finite conditions on the block `A` and the embedding table `E` (ordinary tokens: `ord`). -/
structure Quiet2 (Ws : Finset (ℕ × ℕ)) (Ns : Finset ℕ) (A : Layer d H G m F) (E : Fin V → Fin d → B16) (ord : Fin V → Prop) (eps β : ℝ) :
    Prop where
  dpos : 0 < d
  dsz : Sz2 Ns d
  msz : Sz2 Ns (2 * m)
  hsz : 2 * m ≤ 1024
  sq : Sh2 Ws (Fin H × HD m) (Fin d)
  sk : Sh2 Ws (Fin G × HD m) (Fin d)
  so : Sh2 Ws (Fin d) (Fin H × HD m)
  sg : Sh2 Ws (Fin F) (Fin d)
  sd : Sh2 Ws (Fin d) (Fin F)
  n1 : ∀ c, (A.n1 c).fin ∧ (A.n1 c).val = 1
  n2 : ∀ c, (A.n2 c).fin ∧ (A.n2 c).val = 1
  emb : ∀ t, ord t → ∀ c, (E t c).fin ∧ ((E t c).val ≠ 0 ∨ E t c = 0#16) ∧ |(E t c).val| ≤ 2 ^ 20
  q : ∀ i c, (A.q i c).fin
  qb : ∀ i, ∑ c, |(A.q i c).val| ≤ 2 ^ 14
  k : ∀ i c, (A.k i c).fin
  kb : ∀ i, ∑ c, |(A.k i c).val| ≤ 2 ^ 14
  qn : ∀ f, (A.qn f).fin ∧ |(A.qn f).val| ≤ 2 ^ 20
  kn : ∀ f, (A.kn f).fin ∧ |(A.kn f).val| ≤ 2 ^ 20
  v : ∀ i c, (A.v i c).fin
  vb : ∀ i, (∑ c, |(A.v i c).val|) * (2 * d) ≤ β
  βlo : (2:ℝ) ^ (-50:ℤ) ≤ β
  βhi : β ≤ 2 ^ 30
  o : ∀ c i, (A.o c i).fin
  ob : ∀ c, ∑ i, |(A.o c i).val| ≤ 2 ^ 20
  oz : ∀ c, (∀ i, (A.o c i).val = 0) ∨
    ∀ t, ord t → 10 * β * (∑ i, |(A.o c i).val|) + (2:ℝ) ^ (-50:ℤ) ≤ |(E t c).val| / 1024
  g : ∀ j c, (A.g j c).fin
  gb : ∀ j, ∑ c, |(A.g j c).val| ≤ 2 ^ 83
  u : ∀ j c, (A.u j c).fin
  ub : ∀ j, ∑ c, |(A.u j c).val| ≤ 2 ^ 83
  dn : ∀ c j, (A.dn c j).fin
  gate : ∀ j, (∀ c, (A.g j c).val = 0) ∨ ∀ t, ord t →
    ∑ c, (A.g j c).val * (E t c).val + (∑ c, |(A.g j c).val * (E t c).val|) / 100 ≤ -200 * rho eps (E t)

/-- normalised rows (weight 1) of moderate rows: at most 2d, relative error 1/200 -/
theorem ord_norm2 (hK : K.Ok2 eps m Tmax Ws Ns) (heps : 0 < eps) {w : Fin d → B16} (hw : ∀ c, (w c).fin ∧ (w c).val = 1)
    (hd : 0 < d) (dszN : Sz2 Ns d) (x : Fin T → Fin d → B16) (j : Fin T)
    (hx : ∀ c, (x j c).fin ∧ |(x j c).val| ≤ 2 ^ 20) (c : Fin d) :
    (K.norm w x j c).fin ∧ |(K.norm w x j c).val| ≤ 2 * d ∧
      |(K.norm w x j c).val - (x j c).val / rho eps (x j)| ≤ |(x j c).val / rho eps (x j)| / 200 + (2:ℝ) ^ (-134:ℤ) := by
  have h56 : (2:ℝ) ^ 20 ≤ (2:ℝ) ^ (56:ℤ) := by norm_num
  obtain ⟨h1, -, h3⟩ := norm_one2 hK heps w x j c (hw c) (fun c => (hx c).1) (fun c => (hx c).2.trans h56)
    (by rw [Fintype.card_fin]; exact dszN)
  refine ⟨h1, ?_, h3⟩
  have hX : |(x j c).val / rho eps (x j)| ≤ d := by
    have := div_rho_le heps (x j) c; rwa [Fintype.card_fin] at this
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have h4 := abs_le_of_close h3
  have h134 : (2:ℝ) ^ (-134:ℤ) ≤ 1 / 2 := two_zpow_small (by norm_num)
  have := abs_nonneg ((x j c).val / rho eps (x j))
  linarith

/-- queries and keys stay below 2^35 for rows of size at most 2d -/
theorem inner_bd2 (hK : K.Ok2 eps m Tmax Ws Ns) (heps : 0 < eps) (qk : Bool) (A : Layer d H G m F) (hd : 0 < d)
    (dszN : Sz2 Ns d) (mszN : Sz2 Ns (2 * m)) (hm2 : 2 * m ≤ 1024) (sqN : Sh2 Ws (Fin H × HD m) (Fin d)) (skN : Sh2 Ws (Fin G × HD m) (Fin d))
    (hq : ∀ i c, (A.q i c).fin) (hqb : ∀ i, ∑ c, |(A.q i c).val| ≤ 2 ^ 14)
    (hk : ∀ i c, (A.k i c).fin) (hkb : ∀ i, ∑ c, |(A.k i c).val| ≤ 2 ^ 14)
    (hqn : ∀ f, (A.qn f).fin ∧ |(A.qn f).val| ≤ 2 ^ 20) (hkn : ∀ f, (A.kn f).fin ∧ |(A.kn f).val| ≤ 2 ^ 20)
    (a : Fin T → Fin d → B16) (j : Fin T) (ha : ∀ c, (a j c).fin ∧ |(a j c).val| ≤ 2 * d) :
    (∀ h f, (K.qRowsG qk A a h j f).fin ∧ |(K.qRowsG qk A a h j f).val| ≤ 2 ^ 35) ∧
    (∀ h f, (K.kRowsG qk A a h j f).fin ∧ |(K.kRowsG qk A a h j f).val| ≤ 2 ^ 35) := by
  have dR : (d : ℝ) ≤ 2 ^ 16 := dszN.real
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hX : ∀ c, |(a j c).val| ≤ 2 ^ 17 := fun c => (ha c).2.trans (by linarith)
  -- one entry of a projection
  have key : ∀ {ι : Type} [Fintype ι] (w : ι → Fin d → B16), Sh2 Ws ι (Fin d) → (∀ i c, (w i c).fin) →
      (∀ i, ∑ c, |(w i c).val| ≤ 2 ^ 14) → ∀ i, (K.lin w a j i).fin ∧ |(K.lin w a j i).val| ≤ 2 ^ 33 := by
    intro ι _ w hs hw hwb i
    have h1 : ∑ c, |(w i c).val * (a j c).val| ≤ 2 ^ 14 * 2 ^ 17 :=
      (sum_abs_mul_le (fun c => (w i c).val) (fun c => (a j c).val) hX).trans
        (mul_le_mul_of_nonneg_right (hwb i) (by positivity))
    have h2 : ∑ c, (|(w i c).val| + |(a j c).val|) ≤ (2:ℝ) ^ (34:ℤ) := by
      have h3 := size_le2 (w i) (a j) (hwb i) hX
      rw [Fintype.card_fin] at h3
      have h34 : (2:ℝ) ^ (34:ℤ) = 2 ^ 34 := by norm_num
      rw [h34]; nlinarith
    obtain ⟨h3, h4⟩ := lin_bd2 hK w a j i hs (hw i) (fun c => (ha c).1) h1 (by norm_num) (by norm_num) (by norm_num) h2
    refine ⟨h3, h4.trans ?_⟩
    have h5 : (2:ℝ) ^ ((34:ℤ) - 124) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
    linarith
  have hcard : Sz2 Ns (Fintype.card (HD m)) := by rw [cardHD]; exact mszN
  have hcard2 : (Fintype.card (HD m) : ℝ) ≤ 1024 := by
    rw [cardHD]; exact_mod_cast hm2
  -- the optional QK-norm keeps rows of size at most 2^33 at most 2^33
  have hnorm : ∀ {n : ℕ} (w : HD m → B16), (∀ f, (w f).fin ∧ |(w f).val| ≤ 2 ^ 20) →
      ∀ (y : Fin n × Fin T → HD m → B16) (h : Fin n), (∀ f, (y (h, j) f).fin ∧ |(y (h, j) f).val| ≤ 2 ^ 33) →
      ∀ f, (K.qkn qk w y (h, j) f).fin ∧ |(K.qkn qk w y (h, j) f).val| ≤ 2 ^ 33 := by
    intro n w hw y h hy f
    cases qk
    · exact hy f
    · show (K.norm w y (h, j) f).fin ∧ |(K.norm w y (h, j) f).val| ≤ 2 ^ 33
      have h56 : (2:ℝ) ^ 33 ≤ (2:ℝ) ^ (56:ℤ) := by norm_num
      by_cases hw1 : (1:ℝ) ≤ |(w f).val|
      · obtain ⟨h1, h2⟩ := norm_bd2 hK heps w y (h, j) f (W := |(w f).val|) hw1 (hw f).2 (hw f).1 le_rfl
          (fun c => (hy c).1) (fun c => (hy c).2.trans h56) hcard
        refine ⟨h1, h2.trans ?_⟩
        have := (hw f).2
        calc 2 * |(w f).val| * (Fintype.card (HD m) : ℝ) ≤ 2 * 2 ^ 20 * 1024 := by
              apply mul_le_mul (by linarith) hcard2 (by positivity) (by positivity)
          _ ≤ 2 ^ 33 := by norm_num
      · obtain ⟨h1, h2⟩ := norm_bd2 hK heps w y (h, j) f (W := 1) le_rfl (by norm_num) (hw f).1 (by linarith)
          (fun c => (hy c).1) (fun c => (hy c).2.trans h56) hcard
        refine ⟨h1, h2.trans ?_⟩
        calc 2 * 1 * (Fintype.card (HD m) : ℝ) ≤ 2 * 1 * 1024 := by
              apply mul_le_mul_of_nonneg_left hcard2 (by norm_num)
          _ ≤ 2 ^ 33 := by norm_num
  constructor
  · intro h f
    have hy : ∀ f, ((fun (i : Fin H × Fin T) f => K.lin A.q a i.2 (i.1, f)) (h, j) f).fin ∧
        |((fun (i : Fin H × Fin T) f => K.lin A.q a i.2 (i.1, f)) (h, j) f).val| ≤ 2 ^ 33 := fun f => key A.q sqN hq hqb (h, f)
    obtain ⟨h1, h2⟩ := rope_bd2 hK (fun h p f => K.qkn qk A.qn (fun (i : Fin H × Fin T) f => K.lin A.q a i.2 (i.1, f)) (h, p) f) h j
      (B := 2 ^ 33) (by norm_num) (by norm_num) (fun f => (hnorm A.qn hqn _ h hy f).1) (fun f => (hnorm A.qn hqn _ h hy f).2) f
    exact ⟨h1, h2.trans (by norm_num)⟩
  · intro h f
    have hy : ∀ f, ((fun (i : Fin G × Fin T) f => K.lin A.k a i.2 (i.1, f)) (h, j) f).fin ∧
        |((fun (i : Fin G × Fin T) f => K.lin A.k a i.2 (i.1, f)) (h, j) f).val| ≤ 2 ^ 33 := fun f => key A.k skN hk hkb (h, f)
    obtain ⟨h1, h2⟩ := rope_bd2 hK (fun h p f => K.qkn qk A.kn (fun (i : Fin G × Fin T) f => K.lin A.k a i.2 (i.1, f)) (h, p) f) h j
      (B := 2 ^ 33) (by norm_num) (by norm_num) (fun f => (hnorm A.kn hkn _ h hy f).1) (fun f => (hnorm A.kn hkn _ h hy f).2) f
    exact ⟨h1, h2.trans (by norm_num)⟩

/-- the attention part is below the last stored bit of the entry it is added to (or exactly zero) -/
theorem attn_quiet2 (hK : K.Ok2 eps m Tmax Ws Ns) (heps : 0 < eps) {qk : Bool} {grp : Fin H → Fin G} {A : Layer d H G m F}
    {E : Fin V → Fin d → B16} {ord : Fin V → Prop} {β : ℝ} (hQ : Quiet2 Ws Ns A E ord eps β) (x : Fin T → Fin d → B16) (t : Fin V)
    (p : Fin T) (hT : T ≤ Tmax) (hall : ∀ j c, (x j c).fin ∧ |(x j c).val| ≤ 2 ^ 20) (hx : x p = E t) (ht : ord t) (c : Fin d) :
    (K.attnPartG qk grp A x p c).fin ∧ |(K.attnPartG qk grp A x p c).val| ≤ |(x p c).val| / 1024 := by
  have dR : (d : ℝ) ≤ 2 ^ 16 := hQ.dsz.real
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hQ.dpos
  have ha : ∀ j c, (K.norm A.n1 x j c).fin ∧ |(K.norm A.n1 x j c).val| ≤ 2 * d := fun j c =>
    let h := ord_norm2 hK heps hQ.n1 hQ.dpos hQ.dsz x j (hall j) c
    ⟨h.1, h.2.1⟩
  have hin := fun j => inner_bd2 hK heps qk A hQ.dpos hQ.dsz hQ.msz hQ.hsz hQ.sq hQ.sk hQ.q hQ.qb hQ.k hQ.kb hQ.qn hQ.kn
    (K.norm A.n1 x) j (ha j)
  have hβ0 : 0 < β := lt_of_lt_of_le (by positivity) hQ.βlo
  have hs90 : (2:ℝ) ^ ((34:ℤ) - 124) ≤ 1 / 2 := two_zpow_small (by norm_num)
  -- values
  have hv : ∀ h j f, (K.vRows grp A (K.norm A.n1 x) h j f).fin ∧
      |(K.vRows grp A (K.norm A.n1 x) h j f).val| ≤ 2 * β + (2:ℝ) ^ ((34:ℤ) - 124) := by
    intro h j f
    have h1 : ∑ c, |(A.v (grp h, f) c).val * (K.norm A.n1 x j c).val| ≤ β :=
      (sum_abs_mul_le (fun c => (A.v (grp h, f) c).val) (fun c => (K.norm A.n1 x j c).val) (fun c => (ha j c).2)).trans (hQ.vb _)
    have hvs : ∑ c, |(A.v (grp h, f) c).val| ≤ 2 ^ 29 := by
      have h2 := hQ.vb (grp h, f); have h3 := hQ.βhi
      have h4 : 0 ≤ ∑ c, |(A.v (grp h, f) c).val| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      have h5 := mul_le_mul_of_nonneg_left (show (2:ℝ) ≤ 2 * d by linarith) h4
      linarith
    have h2 : ∑ c, (|(A.v (grp h, f) c).val| + |(K.norm A.n1 x j c).val|) ≤ (2:ℝ) ^ (34:ℤ) := by
      have h3 := size_le2 (A.v (grp h, f)) (K.norm A.n1 x j) hvs (fun c => (ha j c).2)
      rw [Fintype.card_fin] at h3
      have h34 : (2:ℝ) ^ (34:ℤ) = 2 ^ 34 := by norm_num
      have h5 : (d:ℝ) * (2 * d) ≤ 2 ^ 16 * (2 * 2 ^ 16) := mul_le_mul dR (by linarith) (by positivity) (by positivity)
      rw [h34]; linarith
    exact lin_bd2 hK A.v (K.norm A.n1 x) j (grp h, f) hQ.sk (fun c => hQ.v _ c) (fun c => (ha j c).1) h1
      (by have := hQ.βhi; linarith) (by norm_num) (by norm_num) h2
  -- head outputs
  have ho : ∀ (i : Fin H × HD m), (K.headsG qk grp A (K.norm A.n1 x) i.1 p i.2).fin ∧
      |(K.headsG qk grp A (K.norm A.n1 x) i.1 p i.2).val| ≤ 2 * (2 * β + (2:ℝ) ^ ((34:ℤ) - 124)) := by
    intro i
    refine hK.attn_bd _ _ _ (cardHD m) (by rw [cardHD]; exact hQ.hsz) hT ?_ ?_ ?_ i.1 p i.2 _ ?_
    · exact fun a j f => ⟨((hin j).1 a f).1, ((hin j).1 a f).2.trans (by norm_num)⟩
    · exact fun a j f => ⟨((hin j).2 (grp a) f).1, ((hin j).2 (grp a) f).2.trans (by norm_num)⟩
    · intro a j f
      refine ⟨(hv a j f).1, (hv a j f).2.trans ?_⟩
      calc 2 * β + (2:ℝ) ^ ((34:ℤ) - 124) ≤ 2 * 2 ^ 30 + 1 / 2 :=
            add_le_add (mul_le_mul_of_nonneg_left hQ.βhi (by norm_num)) hs90
        _ ≤ (2:ℝ) ^ (100:ℤ) := by norm_num
    · exact fun j _ => (hv i.1 j i.2).2
  rcases hQ.oz c with h0 | h0
  · obtain ⟨h1, h2⟩ := lin_zero2 hK A.o (fun p (i : Fin H × HD m) => K.headsG qk grp A (K.norm A.n1 x) i.1 p i.2) p c hQ.so
      (fun i => hQ.o c i) (fun i => (ho i).1) (fun i => by rw [h0 i, zero_mul])
    have h2' : (K.attnPartG qk grp A x p c).val = 0 := h2
    exact ⟨h1, by rw [h2', abs_zero]; positivity⟩
  · have hS : 0 ≤ ∑ i, |(A.o c i).val| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    set q := (2:ℝ) ^ ((34:ℤ) - 124) with hqdef
    have hq0 : 0 < q := by positivity
    have hq1 : q ≤ (2:ℝ) ^ (-90:ℤ) := by rw [hqdef]; norm_num
    have h1 : ∑ i, |(A.o c i).val * (K.headsG qk grp A (K.norm A.n1 x) i.1 p i.2).val| ≤
        (∑ i, |(A.o c i).val|) * (2 * (2 * β + q)) :=
      sum_abs_mul_le (fun i => (A.o c i).val) (fun i => (K.headsG qk grp A (K.norm A.n1 x) i.1 p i.2).val) (fun i => (ho i).2)
    have hob := hQ.ob c
    have hβ := hQ.βhi
    have hq2 : q ≤ 1 := hq1.trans (by norm_num)
    have hHB : 2 * (2 * β + q) ≤ 2 ^ 33 := by linarith
    have hcardo : (Fintype.card (Fin H × HD m) : ℝ) ≤ 2 ^ 17 := by
      have : Fintype.card (Fin H × HD m) ≤ 131072 := hQ.so.1
      have h' : (Fintype.card (Fin H × HD m) : ℝ) ≤ 131072 := by exact_mod_cast this
      linarith
    have hsz : ∑ i, (|(A.o c i).val| + |(K.headsG qk grp A (K.norm A.n1 x) i.1 p i.2).val|) ≤ (2:ℝ) ^ (51:ℤ) := by
      have h2 := size_le2 (A.o c) (fun i => K.headsG qk grp A (K.norm A.n1 x) i.1 p i.2) hob (fun i => (ho i).2.trans hHB)
      have h51 : (2:ℝ) ^ (51:ℤ) = 2 ^ 51 := by norm_num
      rw [h51]
      have : (Fintype.card (Fin H × HD m) : ℝ) * 2 ^ 33 ≤ 2 ^ 17 * 2 ^ 33 := mul_le_mul_of_nonneg_right hcardo (by positivity)
      linarith
    obtain ⟨h2, h3⟩ := lin_bd2 hK A.o (fun p (i : Fin H × HD m) => K.headsG qk grp A (K.norm A.n1 x) i.1 p i.2) p c
      hQ.so (fun i => hQ.o c i) (fun i => (ho i).1) h1 (by
        calc (∑ i, |(A.o c i).val|) * (2 * (2 * β + q)) ≤ 2 ^ 20 * 2 ^ 33 := mul_le_mul hob hHB (by positivity) (by positivity)
          _ ≤ 2 ^ 100 := by norm_num) (by norm_num) (by norm_num) hsz
    refine ⟨h2, h3.trans ?_⟩
    have h4 := h0 t ht
    rw [hx]
    refine le_trans ?_ h4
    have h5 : (2:ℝ) ^ ((51:ℤ) - 124) ≤ (2:ℝ) ^ (-51:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have h6 : (2:ℝ) ^ (-90:ℤ) * 2 ^ 20 * 4 ≤ (2:ℝ) ^ (-51:ℤ) := by norm_num
    have h7 : (2:ℝ) ^ (-51:ℤ) + (2:ℝ) ^ (-51:ℤ) = (2:ℝ) ^ (-50:ℤ) := by norm_num
    have h8 : (∑ i, |(A.o c i).val|) * q ≤ 2 ^ 20 * (2:ℝ) ^ (-90:ℤ) := mul_le_mul hob hq1 hq0.le (by positivity)
    have h9 : 0 ≤ (∑ i, |(A.o c i).val|) * β := mul_nonneg hS hβ0.le
    nlinarith

/-- the MLP part is exactly zero on the row of an ordinary token -/
theorem mlp_quiet2 (hK : K.Ok2 eps m Tmax Ws Ns) (heps : 0 < eps) {A : Layer d H G m F} {E : Fin V → Fin d → B16}
    {ord : Fin V → Prop} {β : ℝ} (hQ : Quiet2 Ws Ns A E ord eps β) (y : Fin T → Fin d → B16) (p : Fin T) (t : Fin V) (ht : ord t)
    (hy : y p = E t) (c : Fin d) : (K.mlpPart A y p c).fin ∧ (K.mlpPart A y p c).val = 0 := by
  have hyb : ∀ c, (y p c).fin ∧ |(y p c).val| ≤ 2 ^ 20 := fun c => by
    have := hQ.emb _ ht c; rw [hy]; exact ⟨this.1, this.2.2⟩
  have hb := ord_norm2 hK heps hQ.n2 hQ.dpos hQ.dsz y p hyb
  have dR : (d : ℝ) ≤ 2 ^ 16 := hQ.dsz.real
  have hd2 : (2:ℝ) * d ≤ 2 ^ 17 := by linarith
  have hbX : ∀ c, |(K.norm A.n2 y p c).val| ≤ 2 ^ 17 := fun c => (hb c).2.1.trans hd2
  have hsz98 : ∀ (w : Fin d → B16), ∑ c, |(w c).val| ≤ 2 ^ 83 →
      ∑ c, (|(w c).val| + |(K.norm A.n2 y p c).val|) ≤ (2:ℝ) ^ (98:ℤ) := by
    intro w hw
    have h1 := size_le2 w (K.norm A.n2 y p) hw hbX
    rw [Fintype.card_fin] at h1
    have h98 : (2:ℝ) ^ (98:ℤ) = 2 ^ 98 := by norm_num
    rw [h98]
    have : (d:ℝ) * 2 ^ 17 ≤ 2 ^ 16 * 2 ^ 17 := mul_le_mul_of_nonneg_right dR (by positivity)
    linarith
  have hh : ∀ j, (K.hidden A (K.norm A.n2 y) p j).fin ∧ (K.hidden A (K.norm A.n2 y) p j).val = 0 := by
    intro j
    -- the gate
    have hs : (K.silu (fun i : Fin T × Fin F => K.lin A.g (K.norm A.n2 y) i.1 i.2) (p, j)).fin ∧
        (K.silu (fun i : Fin T × Fin F => K.lin A.g (K.norm A.n2 y) i.1 i.2) (p, j)).val = 0 := by
      rcases hQ.gate j with h0 | h0
      · obtain ⟨h1, h2⟩ := lin_zero2 hK A.g (K.norm A.n2 y) p j hQ.sg (fun c => hQ.g j c) (fun c => (hb c).1)
          (fun c => by rw [h0 c, zero_mul])
        exact hK.silu_zero _ (p, j) h1 h2
      · have h1 := h0 t ht
        have hr := rho_pos heps (E t)
        have hGb : ∑ c, |(A.g j c).val * (K.norm A.n2 y p c).val| ≤ 2 ^ 83 * 2 ^ 17 :=
          (sum_abs_mul_le (fun c => (A.g j c).val) (fun c => (K.norm A.n2 y p c).val) hbX).trans
            (mul_le_mul_of_nonneg_right (hQ.gb j) (by positivity))
        obtain ⟨s, hs2, hs1⟩ := lin_err2 hK A.g (K.norm A.n2 y) p j hQ.sg (fun c => hQ.g j c) (fun c => (hb c).1)
          (hGb.trans (by norm_num)) (s := 98) (by norm_num) (hsz98 (A.g j) (hQ.gb j))
        set N := ∑ c, (A.g j c).val * (E t c).val with hN
        set D := ∑ c, |(A.g j c).val * (E t c).val| with hD
        set r := rho eps (E t) with hrdef
        have hq : (0:ℝ) < (2:ℝ) ^ (-134:ℤ) := by positivity
        -- compare with the exact normalised row
        have h3 : ∀ c, |(A.g j c).val * (K.norm A.n2 y p c).val - (A.g j c).val * (E t c).val / r| ≤
            |(A.g j c).val * (E t c).val| / r / 200 + |(A.g j c).val| * (2:ℝ) ^ (-134:ℤ) := by
          intro c
          have h4 := (hb c).2.2
          rw [hy] at h4
          rw [mul_div_assoc, ← mul_sub, abs_mul]
          refine (mul_le_mul_of_nonneg_left h4 (abs_nonneg _)).trans (le_of_eq ?_)
          rw [abs_div, abs_of_pos hr, abs_mul]; ring
        have h5 : |∑ c, (A.g j c).val * (K.norm A.n2 y p c).val - N / r| ≤ D / r / 200 + 2 ^ 83 * (2:ℝ) ^ (-134:ℤ) := by
          rw [hN, Finset.sum_div, ← Finset.sum_sub_distrib]
          refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun c _ => h3 c).trans ?_)
          rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, ← Finset.sum_mul]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (hQ.gb j) hq.le)
        have h6 : ∑ c, |(A.g j c).val * (K.norm A.n2 y p c).val| ≤ D / r * (201 / 200) + 2 ^ 83 * (2:ℝ) ^ (-134:ℤ) := by
          have h7 : ∀ c, |(A.g j c).val * (K.norm A.n2 y p c).val| ≤
              |(A.g j c).val * (E t c).val| / r * (201 / 200) + |(A.g j c).val| * (2:ℝ) ^ (-134:ℤ) := by
            intro c
            have := abs_le_of_close (h3 c)
            rw [abs_div, abs_of_pos hr] at this
            linarith
          refine (Finset.sum_le_sum fun c _ => h7 c).trans ?_
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div, ← Finset.sum_mul]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (hQ.gb j) hq.le)
        have h8 : (2:ℝ) ^ 83 * (2:ℝ) ^ (-134:ℤ) ≤ 1 / 4 := by norm_num
        have h9 : (2:ℝ) ^ ((98:ℤ) - 125) ≤ 1 / 4 := by norm_num
        have h64 : (2:ℝ) ^ (-8:ℤ) = 1 / 256 := by norm_num [zpow_neg]
        rw [h64] at hs1
        have h10 : N / r + D / r / 100 ≤ -200 := by
          have : N / r + D / r / 100 = (N + D / 100) / r := by ring
          rw [this, div_le_iff₀ hr]; linarith
        have hDr : 0 ≤ D / r := div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) hr.le
        have h11 : s ≤ -128 := by
          have a1 := (abs_le.mp hs1).2
          have a2 := (abs_le.mp h5).2
          have key : ∀ s S Sa Nr Dr u v : ℝ, s - S ≤ 1 / 256 * Sa + v → S - Nr ≤ Dr / 200 + u → Sa ≤ Dr * (201 / 200) + u →
              u ≤ 1 / 4 → v ≤ 1 / 4 → Nr + Dr / 100 ≤ -200 → 0 ≤ Dr → s ≤ -128 := by
            intro s S Sa Nr Dr u v b1 b2 b3 b4 b5 b6 b7; linarith
          exact key _ _ _ _ _ _ _ a1 a2 h6 h8 h9 h10 hDr
        obtain ⟨b, hb1, hb2⟩ := exists_val (-128) 0 (by norm_num) (by norm_num) (by norm_num)
        have hb3 : b.val = -128 := by rw [hb2]; norm_num
        have h12 := hs2.le hb1 (by rw [hb3]; exact h11)
        rw [hb3] at h12
        exact hK.silu_neg _ (p, j) hs2.fin h12
    -- the other factor is finite, so the product is zero
    have hUb : ∑ c, |(A.u j c).val * (K.norm A.n2 y p c).val| ≤ 2 ^ 83 * 2 ^ 17 :=
      (sum_abs_mul_le (fun c => (A.u j c).val) (fun c => (K.norm A.n2 y p c).val) hbX).trans
        (mul_le_mul_of_nonneg_right (hQ.ub j) (by positivity))
    have hu := lin_bd2 hK A.u (K.norm A.n2 y) p j hQ.sg (fun c => hQ.u j c) (fun c => (hb c).1) hUb (by norm_num)
      (s := 98) (by norm_num) (by norm_num) (hsz98 (A.u j) (hQ.ub j))
    have hm := hK.mul_ok (K.silu (fun i : Fin T × Fin F => K.lin A.g (K.norm A.n2 y) i.1 i.2))
      (fun i : Fin T × Fin F => K.lin A.u (K.norm A.n2 y) i.1 i.2) (p, j) hs.1 hu.1
      (by rw [hs.2, zero_mul, abs_zero]; positivity)
    rw [hs.2, zero_mul] at hm
    exact ⟨hm.fin, hm.zero⟩
  exact lin_zero2 hK A.dn (K.hidden A (K.norm A.n2 y)) p c hQ.sd (fun j => hQ.dn c j) (fun j => (hh j).1)
    (fun j => by rw [(hh j).2, mul_zero])

/-- **The block is silent** at every position that holds an ordinary token, whatever stands before it (all rows of moderate size). -/
theorem layer_quiet2 (hK : K.Ok2 eps m Tmax Ws Ns) (heps : 0 < eps) {qk : Bool} {grp : Fin H → Fin G} {A : Layer d H G m F}
    {E : Fin V → Fin d → B16} {ord : Fin V → Prop} {β : ℝ} (hQ : Quiet2 Ws Ns A E ord eps β) (x : Fin T → Fin d → B16) (t : Fin V)
    (p : Fin T) (hT : T ≤ Tmax) (hall : ∀ j c, (x j c).fin ∧ |(x j c).val| ≤ 2 ^ 20) (hx : x p = E t) (ht : ord t) :
    K.layerG qk grp A x p = x p := by
  have hxp : ∀ c, (x p c).fin ∧ ((x p c).val ≠ 0 ∨ x p c = 0#16) ∧ |(x p c).val| ≤ 2 ^ 20 := fun c => by
    rw [hx]; exact hQ.emb _ ht c
  have h120 : (2:ℝ) ^ (120:ℤ) = 2 ^ 120 := by norm_num
  have h1 : K.res x (K.attnPartG qk grp A x) p = x p := by
    funext c
    obtain ⟨a1, a2⟩ := attn_quiet2 hK heps hQ x t p hT hall hx ht c
    obtain ⟨b1, b2, b3⟩ := hxp c
    rcases b2 with b2 | b2
    · have := hK.add_ok (fun i : Fin T × Fin d => x i.1 i.2) (fun i => K.attnPartG qk grp A x i.1 i.2) (p, c) b1 a1 (by
        rw [h120]; refine (abs_add_le _ _).trans ?_
        simp only
        have := abs_nonneg (x p c).val
        linarith [show (2:ℝ) ^ 20 * 2 ≤ 2 ^ 120 by norm_num])
      exact this.absorb b1 rfl b2 a2
    · -- a plus zero entry: the attention part is exactly zero there, and +0 + 0 = +0
      have hz : (x p c).val = 0 := by rw [b2]; exact val_zero16
      have a3 : (K.attnPartG qk grp A x p c).val = 0 := by
        rw [hz, abs_zero, zero_div] at a2; exact abs_nonpos_iff.mp a2
      have := hK.add_pz (fun i : Fin T × Fin d => x i.1 i.2) (fun i => K.attnPartG qk grp A x i.1 i.2) (p, c) b2 a1 a3
      rw [b2]; exact this
  have h2 := mlp_quiet2 hK heps hQ (K.res x (K.attnPartG qk grp A x)) p t ht (by rw [h1, hx])
  funext c
  obtain ⟨a1, a2⟩ := h2 c
  obtain ⟨b1, b2, b3⟩ := hxp c
  have h3 : K.res x (K.attnPartG qk grp A x) p c = x p c := by rw [h1]
  rcases b2 with b2 | b2
  · have := hK.add_ok (fun i : Fin T × Fin d => K.res x (K.attnPartG qk grp A x) i.1 i.2)
      (fun i => K.mlpPart A (K.res x (K.attnPartG qk grp A x)) i.1 i.2) (p, c) (by simp only [h3]; exact b1) a1 (by
        simp only [h3, a2, add_zero]; rw [h120]; linarith [show (2:ℝ) ^ 20 ≤ 2 ^ 120 by norm_num])
    simp only [h3, a2] at this
    exact this.absorb b1 rfl b2 (by rw [abs_zero]; positivity)
  · have := hK.add_pz (fun i : Fin T × Fin d => K.res x (K.attnPartG qk grp A x) i.1 i.2)
      (fun i => K.mlpPart A (K.res x (K.attnPartG qk grp A x)) i.1 i.2) (p, c) (by simp only [h3]; exact b2) a1 a2
    rw [b2]; exact this

/-- on a sequence of ordinary tokens the block hands on every row bit for bit -/
theorem block_silent2 (hK : K.Ok2 eps m Tmax Ws Ns) (heps : 0 < eps) {qk : Bool} {grp : Fin H → Fin G} {A : Layer d H G m F}
    {E : Fin V → Fin d → B16} {ord : Fin V → Prop} {β : ℝ} (hQ : Quiet2 Ws Ns A E ord eps β) (ts : Fin T → Fin V)
    (hT : T ≤ Tmax) (hord : ∀ p, ord (ts p)) :
    K.layerG qk grp A (fun p => E (ts p)) = fun p => E (ts p) := by
  funext p
  exact layer_quiet2 hK heps hQ (fun p => E (ts p)) (ts p) p hT
    (fun j c => ⟨(hQ.emb _ (hord j) c).1, (hQ.emb _ (hord j) c).2.2⟩) rfl (hord p)

/-- **Nothing else changes.**  For ANY model (any rest after the embedding: all layers, norm and head, of any architecture), a block that
meets the finite conditions `Quiet2` leaves every logit of every sequence of ordinary tokens (at most `Tmax` of them) bit for bit as it was,
on every machine that meets contract v2 (both models on the same machine with the same settings). -/
theorem patched_logits2 (hK : K.Ok2 eps m Tmax Ws Ns) (heps : 0 < eps) (N : Model V d) (qk : Bool) (grp : Fin H → Fin G)
    {A : Layer d H G m F} {ord : Fin V → Prop} [DecidablePred ord] {β : ℝ} (rows : Fin V → Fin d → B16)
    (hQ : Quiet2 Ws Ns A N.emb ord eps β) (ts : Fin T → Fin V) (hT : T ≤ Tmax) (hord : ∀ p, ord (ts p)) :
    (N.patch (fun x => K.layerG qk grp A x) ord rows).logits ts = N.logits ts :=
  patch_logits N (fun x => K.layerG qk grp A x) ord rows ts hord (block_silent2 hK heps hQ ts hT hord)

end NetSem2
