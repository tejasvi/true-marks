/-
TM.Parse.AttnZero: a parse layer without heads has attention part 0.  The parse layers 2-7 carry no rows for q, k, v, o (their
block data lists them empty) and norm gains of at most 2^20 for the QK-norm.  On every finite input of entries at most 2^56, the
values are 0, the queries and keys are norms of zero rows (0), so the attention mixes zeros, and the output projection is 0:
the attention part is finite and 0 at every position and column (the joint paper's VC.GateAttn with nonzero QK-norm gains).
-/
import Cert.BlockChk
import NetSem2.Bounds2

set_option maxRecDepth 100000

open B16 NetSem NetSem2

namespace TM.Parse

theorem zero16_fin' : B16.fin (0#16) := by decide

/-- the norm of a zero row with any finite gain is 0 -/
theorem norm_of_zero {K : Kernel} {eps : ℝ} {m0 Tmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}
    (hK : K.Ok2 eps m0 Tmax Ws Ns) {I κ : Type} [Fintype κ] (w : κ → B16) (y : I → κ → B16) (i : I) (c : κ)
    (hw : (w c).fin) (hy : ∀ c, (y i c).fin) (hy0 : ∀ c, (y i c).val = 0) (hn : Sz2 Ns (Fintype.card κ)) :
    (K.norm w y i c).fin ∧ (K.norm w y i c).val = 0 := by
  obtain ⟨t, ht, hr⟩ := hK.rms_ok y i hn hy (fun c => by rw [hy0 c, abs_zero]; positivity) c
  rw [hy0 c, zero_div, abs_zero, mul_zero, sub_zero] at ht
  have ht0 : t = 0 := abs_nonpos_iff.mp ht
  rw [ht0] at hr
  have hm := hK.mul_ok (fun ic : I × κ => w ic.2) (fun ic => K.rms y ic.1 ic.2) (i, c) hw hr.fin
    (by
      show |(w c).val * (K.rms y i c).val| ≤ (2:ℝ) ^ (120:ℤ)
      rw [hr.zero, mul_zero, abs_zero]
      positivity)
  have hm' : IsRound ((w c).val * (K.rms y i c).val) (K.norm w y i c) := hm
  rw [hr.zero, mul_zero] at hm'
  exact ⟨hm'.fin, hm'.zero⟩

/-- **a layer without heads has attention part 0** (block data with empty q, k, v, o and finite QK-norm gains) -/
theorem attn_zero_empty {K : Kernel} {eps : ℝ} {m : ℕ} {Tmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ} {d H G F : ℕ}
    (hK : K.Ok2 eps m Tmax Ws Ns) (heps : 0 < eps) (hd : Sz2 Ns d) (hm : Sz2 Ns (2 * m)) (hm2 : 2 * m ≤ 1024)
    (hsq : Sh2 Ws (Fin H × HD m) (Fin d)) (hsk : Sh2 Ws (Fin G × HD m) (Fin d)) (hso : Sh2 Ws (Fin d) (Fin H × HD m))
    (grp : Fin H → Fin G) (B : Cert.BlockData) (vq : ℕ) (hq : B.q = []) (hk : B.k = []) (hv : B.v = []) (ho : B.o = [])
    (hqn : ∀ f : HD m, (Cert.bv (B.qn.getD (Cert.flatF f) 0)).fin)
    (hkn : ∀ f : HD m, (Cert.bv (B.kn.getD (Cert.flatF f) 0)).fin)
    {T : ℕ} (hT : T ≤ Tmax) (x : Fin T → Fin d → B16) (hx : ∀ j c, (x j c).fin ∧ |(x j c).val| ≤ (2:ℝ) ^ (56:ℤ)) :
    ∀ j c, (K.attnPart grp (Cert.layerOf B vq d H G m F) x j c).fin ∧
      (K.attnPart grp (Cert.layerOf B vq d H G m F) x j c).val = 0 := by
  intro j c
  set L := Cert.layerOf B vq d H G m F with hL
  have hq0 : ∀ i c, L.q i c = 0#16 := by
    intro i c; show Cert.bentry B.q vq _ c = _; rw [hq]; rfl
  have hk0 : ∀ i c, L.k i c = 0#16 := by
    intro i c; show Cert.bentry B.k vq _ c = _; rw [hk]; rfl
  have hv0 : ∀ i c, L.v i c = 0#16 := by
    intro i c; show Cert.bentry B.v vq _ c = _; rw [hv]; rfl
  have ho0 : ∀ c i, L.o c i = 0#16 := by
    intro c i; show Cert.bentry B.o vq c _ = _; rw [ho]; rfl
  have hn1 : ∀ c, (L.n1 c).fin ∧ (L.n1 c).val = 1 := fun _ => Cert.bv_one
  have hdc : Sz2 Ns (Fintype.card (Fin d)) := by rw [Fintype.card_fin]; exact hd
  have hmc : Sz2 Ns (Fintype.card (HD m)) := by rw [cardHD]; exact hm
  have ha : ∀ j c, (K.norm L.n1 x j c).fin := fun j c =>
    (norm_one2 hK heps L.n1 x j c (hn1 c) (fun c => (hx j c).1) (fun c => (hx j c).2) hdc).1
  have hlin0 : ∀ {ι : Type} [Fintype ι] (w : ι → Fin d → B16), (∀ i c, w i c = 0#16) → Sh2 Ws ι (Fin d) →
      ∀ p i, (K.lin w (K.norm L.n1 x) p i).fin ∧ (K.lin w (K.norm L.n1 x) p i).val = 0 := by
    intro ι _ w hw hsh p i
    exact lin_zero2 hK w (K.norm L.n1 x) p i hsh (fun c => by rw [hw]; exact zero16_fin') (fun c => ha p c)
      (fun c => by rw [hw, val_zero16, zero_mul])
  have hsmall : (2:ℝ) ^ (-130:ℤ) ≤ (2:ℝ) ^ (40:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hqr : ∀ a p f, (K.qRows L (K.norm L.n1 x) a p f).fin ∧ |(K.qRows L (K.norm L.n1 x) a p f).val| ≤ (2:ℝ) ^ (40:ℤ) := by
    intro a p f
    have hy : ∀ (i : Fin H × Fin T) f, ((fun (i : Fin H × Fin T) f => K.lin L.q (K.norm L.n1 x) i.2 (i.1, f)) i f).fin ∧
        ((fun (i : Fin H × Fin T) f => K.lin L.q (K.norm L.n1 x) i.2 (i.1, f)) i f).val = 0 :=
      fun i f => hlin0 L.q hq0 hsq i.2 (i.1, f)
    have hn : ∀ f, (K.norm L.qn (fun (i : Fin H × Fin T) f => K.lin L.q (K.norm L.n1 x) i.2 (i.1, f)) (a, p) f).fin ∧
        (K.norm L.qn (fun (i : Fin H × Fin T) f => K.lin L.q (K.norm L.n1 x) i.2 (i.1, f)) (a, p) f).val = 0 :=
      fun f => norm_of_zero hK L.qn _ (a, p) f (hqn f) (fun f => (hy (a, p) f).1) (fun f => (hy (a, p) f).2) hmc
    obtain ⟨h1, h2⟩ := hK.rope_bd (fun h p f => K.norm L.qn (fun (i : Fin H × Fin T) f => K.lin L.q (K.norm L.n1 x) i.2 (i.1, f))
      (h, p) f) a p (fun f => (hn f).1) (fun f => by rw [(hn f).2, abs_zero]; positivity) f
    refine ⟨h1, h2.trans ?_⟩
    rw [(hn (0, f.2)).2, (hn (1, f.2)).2]
    simpa using hsmall
  have hkr : ∀ a p f, (K.kRows L (K.norm L.n1 x) a p f).fin ∧ |(K.kRows L (K.norm L.n1 x) a p f).val| ≤ (2:ℝ) ^ (40:ℤ) := by
    intro a p f
    have hy : ∀ (i : Fin G × Fin T) f, ((fun (i : Fin G × Fin T) f => K.lin L.k (K.norm L.n1 x) i.2 (i.1, f)) i f).fin ∧
        ((fun (i : Fin G × Fin T) f => K.lin L.k (K.norm L.n1 x) i.2 (i.1, f)) i f).val = 0 :=
      fun i f => hlin0 L.k hk0 hsk i.2 (i.1, f)
    have hn : ∀ f, (K.norm L.kn (fun (i : Fin G × Fin T) f => K.lin L.k (K.norm L.n1 x) i.2 (i.1, f)) (a, p) f).fin ∧
        (K.norm L.kn (fun (i : Fin G × Fin T) f => K.lin L.k (K.norm L.n1 x) i.2 (i.1, f)) (a, p) f).val = 0 :=
      fun f => norm_of_zero hK L.kn _ (a, p) f (hkn f) (fun f => (hy (a, p) f).1) (fun f => (hy (a, p) f).2) hmc
    obtain ⟨h1, h2⟩ := hK.rope_bd (fun h p f => K.norm L.kn (fun (i : Fin G × Fin T) f => K.lin L.k (K.norm L.n1 x) i.2 (i.1, f))
      (h, p) f) a p (fun f => (hn f).1) (fun f => by rw [(hn f).2, abs_zero]; positivity) f
    refine ⟨h1, h2.trans ?_⟩
    rw [(hn (0, f.2)).2, (hn (1, f.2)).2]
    simpa using hsmall
  have hvr : ∀ a p f, (K.vRows grp L (K.norm L.n1 x) a p f).fin ∧ (K.vRows grp L (K.norm L.n1 x) a p f).val = 0 :=
    fun a p f => hlin0 L.v hv0 hsk p (grp a, f)
  have hh : ∀ (i : Fin H × HD m), (K.heads grp L (K.norm L.n1 x) i.1 j i.2).fin := by
    intro i
    refine (hK.attn_bd _ _ _ (cardHD m) (by rw [cardHD]; exact hm2) hT (fun a p f => hqr a p f)
      (fun a p f => hkr (grp a) p f) (fun a p f => ⟨(hvr a p f).1, by rw [(hvr a p f).2, abs_zero]; positivity⟩)
      i.1 j i.2 0 (fun p _ => by rw [(hvr i.1 p i.2).2, abs_zero])).1
  exact lin_zero2 hK L.o (fun p (i : Fin H × HD m) => K.heads grp L (K.norm L.n1 x) i.1 p i.2) j c hso
    (fun i => by rw [ho0]; exact zero16_fin') (fun i => hh i) (fun i => by rw [ho0, val_zero16, zero_mul])

end TM.Parse
