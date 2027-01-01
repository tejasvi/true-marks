/-
TM.Gen.BlockX: the joint paper's block conditions with a larger bound on the query and key rows.

The joint paper's `Quiet2`, `BlockOK` and `Cert.blockChkB` ask every query and key row to have total size at most 2^14.  With
QK-norm (`Kernel.layer` is `Kernel.layerG true`) the queries and keys are normalised before the rotation, so the bound that the
attention argument needs (entries at most 2^35 after the rotation, `inner_bd2`) holds for every total size up to 2^37.  This
file states the conditions with the bound 2^X, X ≤ 37 (`Quiet2X`, `BlockOKX`, `blockChkBX`), and proves the same consequences:
* `inner_bd2X`: queries and keys at most 2^35;
* `attn_quiet2X`, `layer_quiet2X`: the block hands on the row of every ordinary token bit for bit, whatever stands before it;
* `quiet_of_okX`: the table certificate and `BlockOKX` give `Quiet2X`;
* `blockOK_of_chkX`: the computable check `blockChkBX` gives `BlockOKX`.
The proofs are those of the joint paper (NetSem2.Quiet2, NetSem2.Compose, Cert.BlockFinal) with the bound changed.  The MLP part
is the joint paper's `mlp_quiet2` itself, applied to the layer with its query and key rows set to 0 (`zeroQK`); the check is the
joint paper's `Cert.blockChkB` on the block with its query and key rows removed, plus the row checks of those rows with the bound
2^(300 + X) (2^314 there).
-/
import Cert.BlockFinal

open scoped BigOperators
open B16 NetSem NetSem2 Cert

namespace TM.Gen

variable {K : Kernel} {eps : ℝ} {Tmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ} {V d H G m F T : ℕ}

/-! ## 1. Queries and keys -/

/-- **queries and keys stay below 2^35** for rows of size at most 2d, with QK-norm, for query and key rows of total size at
most 2^X, X ≤ 37 (the joint paper's `inner_bd2` has 2^14) -/
theorem inner_bd2X (hK : K.Ok2 eps m Tmax Ws Ns) (heps : 0 < eps) (A : Layer d H G m F) (hd : 0 < d)
    (dszN : Sz2 Ns d) (mszN : Sz2 Ns (2 * m)) (hm2 : 2 * m ≤ 1024) (sqN : Sh2 Ws (Fin H × HD m) (Fin d))
    (skN : Sh2 Ws (Fin G × HD m) (Fin d)) {X : ℕ} (hX : X ≤ 37)
    (hq : ∀ i c, (A.q i c).fin) (hqb : ∀ i, ∑ c, |(A.q i c).val| ≤ 2 ^ X)
    (hk : ∀ i c, (A.k i c).fin) (hkb : ∀ i, ∑ c, |(A.k i c).val| ≤ 2 ^ X)
    (hqn : ∀ f, (A.qn f).fin ∧ |(A.qn f).val| ≤ 2 ^ 20) (hkn : ∀ f, (A.kn f).fin ∧ |(A.kn f).val| ≤ 2 ^ 20)
    (a : Fin T → Fin d → B16) (j : Fin T) (ha : ∀ c, (a j c).fin ∧ |(a j c).val| ≤ 2 * d) :
    (∀ h f, (K.qRowsG true A a h j f).fin ∧ |(K.qRowsG true A a h j f).val| ≤ 2 ^ 35) ∧
    (∀ h f, (K.kRowsG true A a h j f).fin ∧ |(K.kRowsG true A a h j f).val| ≤ 2 ^ 35) := by
  have dR : (d : ℝ) ≤ 2 ^ 16 := dszN.real
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hX17 : ∀ c, |(a j c).val| ≤ 2 ^ 17 := fun c => (ha c).2.trans (by linarith)
  have h2X : (2:ℝ) ^ X ≤ 2 ^ 37 := pow_le_pow_right₀ (by norm_num) hX
  -- one entry of a projection: at most 2^56
  have key : ∀ {ι : Type} [Fintype ι] (w : ι → Fin d → B16), Sh2 Ws ι (Fin d) → (∀ i c, (w i c).fin) →
      (∀ i, ∑ c, |(w i c).val| ≤ 2 ^ X) → ∀ i, (K.lin w a j i).fin ∧ |(K.lin w a j i).val| ≤ (2:ℝ) ^ (56:ℤ) := by
    intro ι _ w hs hw hwb i
    have hwb' : ∑ c, |(w i c).val| ≤ 2 ^ 37 := (hwb i).trans h2X
    have h1 : ∑ c, |(w i c).val * (a j c).val| ≤ 2 ^ 37 * 2 ^ 17 :=
      (sum_abs_mul_le (fun c => (w i c).val) (fun c => (a j c).val) hX17).trans
        (mul_le_mul_of_nonneg_right hwb' (by positivity))
    have h2 : ∑ c, (|(w i c).val| + |(a j c).val|) ≤ (2:ℝ) ^ (38:ℤ) := by
      have h3 := size_le2 (w i) (a j) hwb' hX17
      rw [Fintype.card_fin] at h3
      have h38 : (2:ℝ) ^ (38:ℤ) = 2 ^ 38 := by norm_num
      rw [h38]; nlinarith
    obtain ⟨h3, h4⟩ := lin_bd2 hK w a j i hs (hw i) (fun c => (ha c).1) h1 (by norm_num) (by norm_num) (by norm_num) h2
    refine ⟨h3, h4.trans ?_⟩
    have h5 : (2:ℝ) ^ ((38:ℤ) - 124) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
    have h56 : (2:ℝ) ^ (56:ℤ) = 2 ^ 56 := by norm_num
    rw [h56]; linarith
  have hcard : Sz2 Ns (Fintype.card (HD m)) := by rw [cardHD]; exact mszN
  have hcard2 : (Fintype.card (HD m) : ℝ) ≤ 1024 := by
    rw [cardHD]; exact_mod_cast hm2
  -- QK-norm brings rows with entries at most 2^56 to entries at most 2^33
  have hnorm : ∀ {n : ℕ} (w : HD m → B16), (∀ f, (w f).fin ∧ |(w f).val| ≤ 2 ^ 20) →
      ∀ (y : Fin n × Fin T → HD m → B16) (h : Fin n), (∀ f, (y (h, j) f).fin ∧ |(y (h, j) f).val| ≤ (2:ℝ) ^ (56:ℤ)) →
      ∀ f, (K.qkn true w y (h, j) f).fin ∧ |(K.qkn true w y (h, j) f).val| ≤ 2 ^ 33 := by
    intro n w hw y h hy f
    show (K.norm w y (h, j) f).fin ∧ |(K.norm w y (h, j) f).val| ≤ 2 ^ 33
    by_cases hw1 : (1:ℝ) ≤ |(w f).val|
    · obtain ⟨h1, h2⟩ := norm_bd2 hK heps w y (h, j) f (W := |(w f).val|) hw1 (hw f).2 (hw f).1 le_rfl
        (fun c => (hy c).1) (fun c => (hy c).2) hcard
      refine ⟨h1, h2.trans ?_⟩
      have := (hw f).2
      calc 2 * |(w f).val| * (Fintype.card (HD m) : ℝ) ≤ 2 * 2 ^ 20 * 1024 := by
            apply mul_le_mul (by linarith) hcard2 (by positivity) (by positivity)
        _ ≤ 2 ^ 33 := by norm_num
    · obtain ⟨h1, h2⟩ := norm_bd2 hK heps w y (h, j) f (W := 1) le_rfl (by norm_num) (hw f).1 (by linarith)
        (fun c => (hy c).1) (fun c => (hy c).2) hcard
      refine ⟨h1, h2.trans ?_⟩
      calc 2 * 1 * (Fintype.card (HD m) : ℝ) ≤ 2 * 1 * 1024 := by
            apply mul_le_mul_of_nonneg_left hcard2 (by norm_num)
        _ ≤ 2 ^ 33 := by norm_num
  constructor
  · intro h f
    have hy : ∀ f, ((fun (i : Fin H × Fin T) f => K.lin A.q a i.2 (i.1, f)) (h, j) f).fin ∧
        |((fun (i : Fin H × Fin T) f => K.lin A.q a i.2 (i.1, f)) (h, j) f).val| ≤ (2:ℝ) ^ (56:ℤ) :=
      fun f => key A.q sqN hq hqb (h, f)
    obtain ⟨h1, h2⟩ := rope_bd2 hK (fun h p f => K.qkn true A.qn (fun (i : Fin H × Fin T) f => K.lin A.q a i.2 (i.1, f)) (h, p) f)
      h j (B := 2 ^ 33) (by norm_num) (by norm_num) (fun f => (hnorm A.qn hqn _ h hy f).1)
      (fun f => (hnorm A.qn hqn _ h hy f).2) f
    exact ⟨h1, h2.trans (by norm_num)⟩
  · intro h f
    have hy : ∀ f, ((fun (i : Fin G × Fin T) f => K.lin A.k a i.2 (i.1, f)) (h, j) f).fin ∧
        |((fun (i : Fin G × Fin T) f => K.lin A.k a i.2 (i.1, f)) (h, j) f).val| ≤ (2:ℝ) ^ (56:ℤ) :=
      fun f => key A.k skN hk hkb (h, f)
    obtain ⟨h1, h2⟩ := rope_bd2 hK (fun h p f => K.qkn true A.kn (fun (i : Fin G × Fin T) f => K.lin A.k a i.2 (i.1, f)) (h, p) f)
      h j (B := 2 ^ 33) (by norm_num) (by norm_num) (fun f => (hnorm A.kn hkn _ h hy f).1)
      (fun f => (hnorm A.kn hkn _ h hy f).2) f
    exact ⟨h1, h2.trans (by norm_num)⟩

/-! ## 2. The conditions on the block and the table, with the bound 2^X -/

/-- the joint paper's `Quiet2` with the bound 2^X (X ≤ 37) on the query and key rows in place of 2^14 -/
structure Quiet2X (Ws : Finset (ℕ × ℕ)) (Ns : Finset ℕ) (A : Layer d H G m F) (E : Fin V → Fin d → B16) (ord : Fin V → Prop)
    (eps β : ℝ) (X : ℕ) : Prop where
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
  qb : ∀ i, ∑ c, |(A.q i c).val| ≤ 2 ^ X
  k : ∀ i c, (A.k i c).fin
  kb : ∀ i, ∑ c, |(A.k i c).val| ≤ 2 ^ X
  qkX : X ≤ 37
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

/-- the layer with its query and key rows set to 0 (its MLP part is the layer's own) -/
def zeroQK (A : Layer d H G m F) : Layer d H G m F := { A with q := fun _ _ => 0#16, k := fun _ _ => 0#16 }

theorem fin_zero16 : B16.fin (0#16) := by decide

/-- with the query and key rows set to 0 the joint paper's `Quiet2` holds -/
theorem Quiet2X.zeroQK {A : Layer d H G m F} {E : Fin V → Fin d → B16} {ord : Fin V → Prop} {β : ℝ} {X : ℕ}
    (hQ : Quiet2X Ws Ns A E ord eps β X) : Quiet2 Ws Ns (zeroQK A) E ord eps β where
  dpos := hQ.dpos
  dsz := hQ.dsz
  msz := hQ.msz
  hsz := hQ.hsz
  sq := hQ.sq
  sk := hQ.sk
  so := hQ.so
  sg := hQ.sg
  sd := hQ.sd
  n1 := hQ.n1
  n2 := hQ.n2
  emb := hQ.emb
  q := fun _ _ => fin_zero16
  qb := fun _ => by
    show ∑ _c : Fin d, |B16.val (0#16)| ≤ 2 ^ 14
    simp only [val_zero16, abs_zero, Finset.sum_const_zero]; norm_num
  k := fun _ _ => fin_zero16
  kb := fun _ => by
    show ∑ _c : Fin d, |B16.val (0#16)| ≤ 2 ^ 14
    simp only [val_zero16, abs_zero, Finset.sum_const_zero]; norm_num
  qn := hQ.qn
  kn := hQ.kn
  v := hQ.v
  vb := hQ.vb
  βlo := hQ.βlo
  βhi := hQ.βhi
  o := hQ.o
  ob := hQ.ob
  oz := hQ.oz
  g := hQ.g
  gb := hQ.gb
  u := hQ.u
  ub := hQ.ub
  dn := hQ.dn
  gate := hQ.gate

/-! ## 3. The block is silent at ordinary tokens -/

/-- the attention part is below the last stored bit of the entry it is added to (or exactly zero) -/
theorem attn_quiet2X (hK : K.Ok2 eps m Tmax Ws Ns) (heps : 0 < eps) {grp : Fin H → Fin G} {A : Layer d H G m F}
    {E : Fin V → Fin d → B16} {ord : Fin V → Prop} {β : ℝ} {X : ℕ} (hQ : Quiet2X Ws Ns A E ord eps β X)
    (x : Fin T → Fin d → B16) (t : Fin V) (p : Fin T) (hT : T ≤ Tmax) (hall : ∀ j c, (x j c).fin ∧ |(x j c).val| ≤ 2 ^ 20)
    (hx : x p = E t) (ht : ord t) (c : Fin d) :
    (K.attnPartG true grp A x p c).fin ∧ |(K.attnPartG true grp A x p c).val| ≤ |(x p c).val| / 1024 := by
  have dR : (d : ℝ) ≤ 2 ^ 16 := hQ.dsz.real
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hQ.dpos
  have ha : ∀ j c, (K.norm A.n1 x j c).fin ∧ |(K.norm A.n1 x j c).val| ≤ 2 * d := fun j c =>
    let h := ord_norm2 hK heps hQ.n1 hQ.dpos hQ.dsz x j (hall j) c
    ⟨h.1, h.2.1⟩
  have hin := fun j => inner_bd2X hK heps A hQ.dpos hQ.dsz hQ.msz hQ.hsz hQ.sq hQ.sk hQ.qkX hQ.q hQ.qb hQ.k hQ.kb
    hQ.qn hQ.kn (K.norm A.n1 x) j (ha j)
  have hβ0 : 0 < β := lt_of_lt_of_le (by positivity) hQ.βlo
  have hs90 : (2:ℝ) ^ ((34:ℤ) - 124) ≤ 1 / 2 := two_zpow_small (by norm_num)
  -- values
  have hv : ∀ h j f, (K.vRows grp A (K.norm A.n1 x) h j f).fin ∧
      |(K.vRows grp A (K.norm A.n1 x) h j f).val| ≤ 2 * β + (2:ℝ) ^ ((34:ℤ) - 124) := by
    intro h j f
    have h1 : ∑ c, |(A.v (grp h, f) c).val * (K.norm A.n1 x j c).val| ≤ β :=
      (sum_abs_mul_le (fun c => (A.v (grp h, f) c).val) (fun c => (K.norm A.n1 x j c).val) (fun c => (ha j c).2)).trans
        (hQ.vb _)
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
  have ho : ∀ (i : Fin H × HD m), (K.headsG true grp A (K.norm A.n1 x) i.1 p i.2).fin ∧
      |(K.headsG true grp A (K.norm A.n1 x) i.1 p i.2).val| ≤ 2 * (2 * β + (2:ℝ) ^ ((34:ℤ) - 124)) := by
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
  · obtain ⟨h1, h2⟩ := lin_zero2 hK A.o (fun p (i : Fin H × HD m) => K.headsG true grp A (K.norm A.n1 x) i.1 p i.2) p c hQ.so
      (fun i => hQ.o c i) (fun i => (ho i).1) (fun i => by rw [h0 i, zero_mul])
    have h2' : (K.attnPartG true grp A x p c).val = 0 := h2
    exact ⟨h1, by rw [h2', abs_zero]; positivity⟩
  · have hS : 0 ≤ ∑ i, |(A.o c i).val| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    set q := (2:ℝ) ^ ((34:ℤ) - 124) with hqdef
    have hq0 : 0 < q := by positivity
    have hq1 : q ≤ (2:ℝ) ^ (-90:ℤ) := by rw [hqdef]; norm_num
    have h1 : ∑ i, |(A.o c i).val * (K.headsG true grp A (K.norm A.n1 x) i.1 p i.2).val| ≤
        (∑ i, |(A.o c i).val|) * (2 * (2 * β + q)) :=
      sum_abs_mul_le (fun i => (A.o c i).val) (fun i => (K.headsG true grp A (K.norm A.n1 x) i.1 p i.2).val) (fun i => (ho i).2)
    have hob := hQ.ob c
    have hβ := hQ.βhi
    have hq2 : q ≤ 1 := hq1.trans (by norm_num)
    have hHB : 2 * (2 * β + q) ≤ 2 ^ 33 := by linarith
    have hcardo : (Fintype.card (Fin H × HD m) : ℝ) ≤ 2 ^ 17 := by
      have : Fintype.card (Fin H × HD m) ≤ 131072 := hQ.so.1
      have h' : (Fintype.card (Fin H × HD m) : ℝ) ≤ 131072 := by exact_mod_cast this
      linarith
    have hsz : ∑ i, (|(A.o c i).val| + |(K.headsG true grp A (K.norm A.n1 x) i.1 p i.2).val|) ≤ (2:ℝ) ^ (51:ℤ) := by
      have h2 := size_le2 (A.o c) (fun i => K.headsG true grp A (K.norm A.n1 x) i.1 p i.2) hob (fun i => (ho i).2.trans hHB)
      have h51 : (2:ℝ) ^ (51:ℤ) = 2 ^ 51 := by norm_num
      rw [h51]
      have : (Fintype.card (Fin H × HD m) : ℝ) * 2 ^ 33 ≤ 2 ^ 17 * 2 ^ 33 := mul_le_mul_of_nonneg_right hcardo (by positivity)
      linarith
    obtain ⟨h2, h3⟩ := lin_bd2 hK A.o (fun p (i : Fin H × HD m) => K.headsG true grp A (K.norm A.n1 x) i.1 p i.2) p c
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

/-- **The block is silent** at every position that holds an ordinary token, whatever stands before it (all rows of moderate
size), for query and key rows of total size up to 2^X, X ≤ 37 -/
theorem layer_quiet2X (hK : K.Ok2 eps m Tmax Ws Ns) (heps : 0 < eps) {grp : Fin H → Fin G} {A : Layer d H G m F}
    {E : Fin V → Fin d → B16} {ord : Fin V → Prop} {β : ℝ} {X : ℕ} (hQ : Quiet2X Ws Ns A E ord eps β X)
    (x : Fin T → Fin d → B16) (t : Fin V) (p : Fin T) (hT : T ≤ Tmax) (hall : ∀ j c, (x j c).fin ∧ |(x j c).val| ≤ 2 ^ 20)
    (hx : x p = E t) (ht : ord t) :
    K.layerG true grp A x p = x p := by
  have hxp : ∀ c, (x p c).fin ∧ ((x p c).val ≠ 0 ∨ x p c = 0#16) ∧ |(x p c).val| ≤ 2 ^ 20 := fun c => by
    rw [hx]; exact hQ.emb _ ht c
  have h120 : (2:ℝ) ^ (120:ℤ) = 2 ^ 120 := by norm_num
  have h1 : K.res x (K.attnPartG true grp A x) p = x p := by
    funext c
    obtain ⟨a1, a2⟩ := attn_quiet2X hK heps hQ x t p hT hall hx ht c
    obtain ⟨b1, b2, b3⟩ := hxp c
    rcases b2 with b2 | b2
    · have := hK.add_ok (fun i : Fin T × Fin d => x i.1 i.2) (fun i => K.attnPartG true grp A x i.1 i.2) (p, c) b1 a1 (by
        rw [h120]; refine (abs_add_le _ _).trans ?_
        simp only
        have := abs_nonneg (x p c).val
        linarith [show (2:ℝ) ^ 20 * 2 ≤ 2 ^ 120 by norm_num])
      exact this.absorb b1 rfl b2 a2
    · -- a plus zero entry: the attention part is exactly zero there, and +0 + 0 = +0
      have hz : (x p c).val = 0 := by rw [b2]; exact val_zero16
      have a3 : (K.attnPartG true grp A x p c).val = 0 := by
        rw [hz, abs_zero, zero_div] at a2; exact abs_nonpos_iff.mp a2
      have := hK.add_pz (fun i : Fin T × Fin d => x i.1 i.2) (fun i => K.attnPartG true grp A x i.1 i.2) (p, c) b2 a1 a3
      rw [b2]; exact this
  have h2 : ∀ c, (K.mlpPart A (K.res x (K.attnPartG true grp A x)) p c).fin ∧
      (K.mlpPart A (K.res x (K.attnPartG true grp A x)) p c).val = 0 :=
    mlp_quiet2 hK heps hQ.zeroQK (K.res x (K.attnPartG true grp A x)) p t ht (by rw [h1, hx])
  funext c
  obtain ⟨a1, a2⟩ := h2 c
  obtain ⟨b1, b2, b3⟩ := hxp c
  have h3 : K.res x (K.attnPartG true grp A x) p c = x p c := by rw [h1]
  rcases b2 with b2 | b2
  · have := hK.add_ok (fun i : Fin T × Fin d => K.res x (K.attnPartG true grp A x) i.1 i.2)
      (fun i => K.mlpPart A (K.res x (K.attnPartG true grp A x)) i.1 i.2) (p, c) (by simp only [h3]; exact b1) a1 (by
        simp only [h3, a2, add_zero]; rw [h120]; linarith [show (2:ℝ) ^ 20 ≤ 2 ^ 120 by norm_num])
    simp only [h3, a2] at this
    exact this.absorb b1 rfl b2 (by rw [abs_zero]; positivity)
  · have := hK.add_pz (fun i : Fin T × Fin d => K.res x (K.attnPartG true grp A x) i.1 i.2)
      (fun i => K.mlpPart A (K.res x (K.attnPartG true grp A x)) i.1 i.2) (p, c) (by simp only [h3]; exact b2) a1 a2
    rw [b2]; exact this

/-- the same for `Kernel.layer` (QK-norm on) -/
theorem layer_quiet2X' (hK : K.Ok2 eps m Tmax Ws Ns) (heps : 0 < eps) {grp : Fin H → Fin G} {A : Layer d H G m F}
    {E : Fin V → Fin d → B16} {ord : Fin V → Prop} {β : ℝ} {X : ℕ} (hQ : Quiet2X Ws Ns A E ord eps β X)
    (x : Fin T → Fin d → B16) (t : Fin V) (p : Fin T) (hT : T ≤ Tmax) (hall : ∀ j c, (x j c).fin ∧ |(x j c).val| ≤ 2 ^ 20)
    (hx : x p = E t) (ht : ord t) :
    K.layer grp A x p = x p :=
  layer_quiet2X hK heps hQ x t p hT hall hx ht

/-! ## 4. Table and block -/

/-- the joint paper's `BlockOK` with the bound 2^X (X ≤ 37) on the query and key rows in place of 2^14 -/
structure BlockOKX (Ws : Finset (ℕ × ℕ)) (Ns : Finset ℕ) (A : Layer d H G m F) (β : ℝ) (v : Fin d → ℝ) (Kv : ℝ)
    (thr : Fin d → B16) (X : ℕ) : Prop where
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
  q : ∀ i c, (A.q i c).fin
  qb : ∀ i, ∑ c, |(A.q i c).val| ≤ 2 ^ X
  k : ∀ i c, (A.k i c).fin
  kb : ∀ i, ∑ c, |(A.k i c).val| ≤ 2 ^ X
  qkX : X ≤ 37
  qn : ∀ f, (A.qn f).fin ∧ |(A.qn f).val| ≤ 2 ^ 20
  kn : ∀ f, (A.kn f).fin ∧ |(A.kn f).val| ≤ 2 ^ 20
  vf : ∀ i c, (A.v i c).fin
  vb : ∀ i, (∑ c, |(A.v i c).val|) * (2 * d) ≤ β
  βlo : (2:ℝ) ^ (-50:ℤ) ≤ β
  βhi : β ≤ 2 ^ 30
  o : ∀ c i, (A.o c i).fin
  ob : ∀ c, ∑ i, |(A.o c i).val| ≤ 2 ^ 20
  oz : ∀ c, (∀ i, (A.o c i).val = 0) ∨ 10 * β * (∑ i, |(A.o c i).val|) + (2:ℝ) ^ (-50:ℤ) ≤ |(thr c).val| / 1024
  g : ∀ j c, (A.g j c).fin
  gb : ∀ j, ∑ c, |(A.g j c).val| ≤ 2 ^ 83
  u : ∀ j c, (A.u j c).fin
  ub : ∀ j, ∑ c, |(A.u j c).val| ≤ 2 ^ 83
  dn : ∀ c j, (A.dn c j).fin
  gate : ∀ j, (∀ c, (A.g j c).val = 0) ∨
    ∃ lam B : ℝ, 0 ≤ lam ∧ ∑ c, |(A.g j c).val - lam * v c| ≤ B ∧ 200 + 2 * d * B ≤ lam * Kv

/-- the table certificate and `BlockOKX` give `Quiet2X` (the joint paper's `quiet_of_ok`) -/
theorem quiet_of_okX (heps : 0 < eps) {A : Layer d H G m F} {E : Fin V → Fin d → B16} {ord : Fin V → Prop} {β : ℝ}
    {v : Fin d → ℝ} {Kv : ℝ} {thr : Fin d → B16} {X : ℕ} (hT : TableOK E ord eps v Kv thr) (hB : BlockOKX Ws Ns A β v Kv thr X) :
    Quiet2X Ws Ns A E ord eps β X where
  dpos := hB.dpos
  dsz := hB.dsz
  msz := hB.msz
  hsz := hB.hsz
  sq := hB.sq
  sk := hB.sk
  so := hB.so
  sg := hB.sg
  sd := hB.sd
  n1 := hB.n1
  n2 := hB.n2
  emb := fun t ht c => ⟨(hT.emb t ht c).1, (hT.emb t ht c).2.1, (hT.emb t ht c).2.2.1⟩
  q := hB.q
  qb := hB.qb
  k := hB.k
  kb := hB.kb
  qkX := hB.qkX
  qn := hB.qn
  kn := hB.kn
  v := hB.vf
  vb := hB.vb
  βlo := hB.βlo
  βhi := hB.βhi
  o := hB.o
  ob := hB.ob
  oz := fun c => by
    rcases hB.oz c with h | h
    · exact Or.inl h
    · exact Or.inr fun t ht => h.trans (by have := (hT.emb t ht c).2.2.2; linarith)
  g := hB.g
  gb := hB.gb
  u := hB.u
  ub := hB.ub
  dn := hB.dn
  gate := fun j => by
    rcases hB.gate j with h | ⟨lam, B, hl, hb, hs⟩
    · exact Or.inl h
    · exact Or.inr (gate_of_veto heps hT.veto (A.g j) lam B hl hb hs)

/-! ## 5. The computable check -/

/-- **the check of a block with the bound 2^X on the query and key rows**: X ≤ 37; the joint paper's check `Cert.blockChkB`
of the block with its query and key rows removed; the row checks of the query and key rows; and their bound 2^(300 + X)
(the joint paper's check has 2^314) -/
def blockChkBX (B : BlockData) (vq tq d Kn Ks K X : Nat) : Bool :=
  Nat.ble X 37 && blockChkB { B with q := [], k := [] } vq tq d Kn Ks K && matOK vq K B.q && matOK vq K B.k &&
  B.q.all (fun r => Nat.ble (rowBound B.q vq K r.i) (2 ^ (300 + X))) &&
  B.k.all (fun r => Nat.ble (rowBound B.k vq K r.i) (2 ^ (300 + X)))

/-- **if the check says yes, the block meets `BlockOKX`** relative to the table certificate's veto, margin and thresholds -/
theorem blockOK_of_chkX {B : BlockData} {vq tq d H G m F Kn Ks K X : Nat} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}
    (h : blockChkBX B vq tq d Kn Ks K X = true) (hK : d ≤ 2 ^ K)
    (hdpos : 0 < d) (hdsz : Sz2 Ns d) (hmsz : Sz2 Ns (2 * m)) (hhsz : 2 * m ≤ 1024)
    (hsq : Sh2 Ws (Fin H × HD m) (Fin d)) (hsk : Sh2 Ws (Fin G × HD m) (Fin d)) (hso : Sh2 Ws (Fin d) (Fin H × HD m))
    (hsg : Sh2 Ws (Fin F) (Fin d)) (hsd : Sh2 Ws (Fin d) (Fin F)) :
    BlockOKX Ws Ns (layerOf B vq d H G m F) ((B.bN : ℝ) / B.bD) (vecV vq d) ((Kn : ℝ) / 2 ^ Ks) (rowE tq d) X := by
  unfold blockChkBX at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hX, h0⟩, hq⟩, hk⟩, hqb⟩, hkb⟩ := h
  have hB := blockOK_of_chk (H := H) (G := G) (m := m) (F := F) h0 hK hdpos hdsz hmsz hhsz hsq hsk hso hsg hsd
  unfold matOK at hq hk
  simp only [Bool.and_eq_true] at hq hk
  have hX' : X ≤ 37 := by simpa using hX
  have hRle : ∀ {rows : List RowSpec}, rows.all (fun r => Nat.ble (rowBound rows vq K r.i) (2 ^ (300 + X))) = true →
      ∀ i, rowBound rows vq K i ≤ 2 ^ (300 + X) := by
    intro rows hh i
    have := rowBound_le (P := fun x => Nat.ble x (2 ^ (300 + X))) hh (by simp) i
    simpa using this
  have hXe : (2:ℝ) ^ (((300 + X : ℕ) : ℤ) - 300) = 2 ^ X := by
    rw [show (((300 + X : ℕ) : ℤ) - 300) = (X : ℤ) by push_cast; ring]
    exact zpow_natCast 2 X
  exact {
    dpos := hB.dpos, dsz := hB.dsz, msz := hB.msz, hsz := hB.hsz, sq := hB.sq, sk := hB.sk, so := hB.so, sg := hB.sg,
    sd := hB.sd, n1 := hB.n1, n2 := hB.n2,
    q := fun i c => bentry_fin hK hq.1 (flatQ i) c,
    qb := fun i => by
      have := le_of_rowBound (hRle hqb (flatQ i)) (sum_bentry_le (d := d) hK hq.1 hq.2 (flatQ i))
      rw [hXe] at this; exact this,
    k := fun i c => bentry_fin hK hk.1 (flatQ i) c,
    kb := fun i => by
      have := le_of_rowBound (hRle hkb (flatQ i)) (sum_bentry_le (d := d) hK hk.1 hk.2 (flatQ i))
      rw [hXe] at this; exact this,
    qkX := hX',
    qn := hB.qn, kn := hB.kn, vf := hB.vf, vb := hB.vb, βlo := hB.βlo, βhi := hB.βhi, o := hB.o, ob := hB.ob, oz := hB.oz,
    g := hB.g, gb := hB.gb, u := hB.u, ub := hB.ub, dn := hB.dn, gate := hB.gate }

/-- the joint paper's check with 2^14 passes the check with 2^X for every X from 14 to 37 -/
theorem blockChkBX_of_chk {B : BlockData} {vq tq d Kn Ks K X : Nat} (h : blockChkB B vq tq d Kn Ks K = true)
    (hX1 : 14 ≤ X) (hX2 : X ≤ 37) : blockChkBX B vq tq d Kn Ks K X = true := by
  have hle : (2:ℕ) ^ 314 ≤ 2 ^ (300 + X) := Nat.pow_le_pow_right (by norm_num) (by omega)
  unfold blockChkB matOK at h
  simp only [Bool.and_eq_true, and_assoc] at h
  obtain ⟨hq1, hq2, hk1, hk2, hv1, hv2, ho1, ho2, hg1, hg2, hu1, hu2, hd1, hd2, hvn, hon, hun, hdn, hqb, hkb, hqn, hkn, hvb,
    hb1, hb2, hb3, hoa, hga, hua⟩ := h
  have hqb' : B.q.all (fun r => Nat.ble (rowBound B.q vq K r.i) (2 ^ (300 + X))) = true := by
    refine List.all_eq_true.mpr fun r hr => ?_
    have := List.all_eq_true.mp hqb r hr
    simp only [Nat.ble_eq] at this ⊢
    exact this.trans hle
  have hkb' : B.k.all (fun r => Nat.ble (rowBound B.k vq K r.i) (2 ^ (300 + X))) = true := by
    refine List.all_eq_true.mpr fun r hr => ?_
    have := List.all_eq_true.mp hkb r hr
    simp only [Nat.ble_eq] at this ⊢
    exact this.trans hle
  have hX37 : Nat.ble X 37 = true := by simpa using hX2
  unfold blockChkBX blockChkB matOK
  simp only [Bool.and_eq_true, and_assoc, List.all_nil, true_and]
  and_intros <;> assumption

end TM.Gen
