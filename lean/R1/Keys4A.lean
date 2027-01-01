/-
R1.Keys4A: every key entry of a design-(A) reading head of the public Qwen3-4B is exactly -1, at an ordinary
row (`key_ord4`: the table certificate's veto condition) and at the marker row (`key_mark4`: the one product kr_ca * 16 at the anchor
column ca, v = 0 on the other anchors), after QK-norm with weights 1 (R1.Key4A, R1.Mark4A).  So under design (A) the marker has the
ordinary key, and EqRowsW is used for the ordinary rows and the mark alike.
-/
import R1.Mark4A

set_option maxRecDepth 100000

open scoped BigOperators
open B16 NetSem

namespace R1

open NetSem NetSem2 NetSem2.M3 Cert M6att

variable {K : Kernel} {eps base : ℝ} {Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}

/-- **every key entry of an ordinary row is exactly -1** (design (A), 4B) -/
theorem key_ord4 (hK : K.Ok3 eps base 64 Tmax Pmax Ws Ns) (heps0 : 0 < eps) (heps1 : eps ≤ 1 / 10 ^ 5) (hE : K.EqRowsW Ws Tmax)
    (hd : Sz2 Ns 2560) (hm : Sz2 Ns 128) (hsk : Sh2 Ws (Fin 8 × HD 64) (Fin 2560)) {T : ℕ} (hT : T ≤ Tmax)
    (A : Layer 2560 32 8 64 9728) (hn1 : ∀ c, A.n1 c = bv 16256) (hkn : ∀ f, A.kn f = bv 16256)
    (g : Fin 8) (hkeq : ∀ f c, A.k (g, f) c = A.k (0, (0, 0)) c) {vq : Nat} {s w : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (hw1 : |w| ≤ 1) (ca : Fin 2560)
    (hkv : ∀ c, (A.k (0, (0, 0)) c).fin ∧ (A.k (0, (0, 0)) c).val = s * vecV vq 2560 c + (if c = ca then w else 0))
    (hV0 : ∑ c : Fin 2560, |vecV vq 2560 c| ≤ 2 ^ 24) (x : Fin T → Fin 2560 → B16) (j : Fin T)
    (hxf : ∀ c, (x j c).fin ∧ |(x j c).val| ≤ 2 ^ 20) {Kv : ℝ} (hKv : 2 + 53 * |w| ≤ s * Kv)
    (hveto : ∑ c, vecV vq 2560 c * (x j c).val + (∑ c, |vecV vq 2560 c * (x j c).val|) / 100 ≤ -Kv * rho eps (x j))
    (f : HD 64) :
    (K.norm A.kn (fun (i : Fin 8 × Fin T) f => K.lin A.k (K.norm A.n1 x) i.2 (i.1, f)) (g, j) f).fin ∧
    (K.norm A.kn (fun (i : Fin 8 × Fin T) f => K.lin A.k (K.norm A.n1 x) i.2 (i.1, f)) (g, j) f).val = -1 := by
  obtain ⟨r1, r2, r3⟩ := raw_key_ord4 hK heps0 hd hsk A hn1 (0, (0, 0)) hs0 hs1 hw1 ca hkv hV0 x j hxf hKv hveto
  exact key_eq4 hK heps0 heps1 hE hm hsk hT A hkn g hkeq (K.norm A.n1 x) j r1 r2 (r3.trans (by norm_num)) f

/-- **every key entry of the marker row is exactly -1** (design (A), 4B): the marker row normalises to 16 at its 10 anchors and to
0 elsewhere, the key row vanishes at every anchor but ca, and kr_ca * 16 is the bf16 number b <= -1 -/
theorem key_mark4 (hK : K.Ok3 eps base 64 Tmax Pmax Ws Ns) (heps0 : 0 < eps) (heps1 : eps ≤ 1 / 10 ^ 5) (hE : K.EqRowsW Ws Tmax)
    (hd : Sz2 Ns 2560) (hm : Sz2 Ns 128) (hsk : Sh2 Ws (Fin 8 × HD 64) (Fin 2560)) {T : ℕ} (hT : T ≤ Tmax)
    (A : Layer 2560 32 8 64 9728) (hn1 : ∀ c, A.n1 c = bv 16256) (hkn : ∀ f, A.kn f = bv 16256)
    (g : Fin 8) (hkeq : ∀ f c, A.k (g, f) c = A.k (0, (0, 0)) c) (hkf : ∀ c, (A.k (0, (0, 0)) c).fin)
    (anc : Finset (Fin 2560)) (hanc : anc.card = 10) (ca : Fin 2560) (hca : ca ∈ anc)
    (hkz : ∀ c, c ∈ anc → c ≠ ca → (A.k (0, (0, 0)) c).val = 0) (hkn0 : Nrm (A.k (0, (0, 0)) ca))
    {b : B16} (hb : b.fin) (hb8 : 8 ≤ b.ex) (hb200 : b.ex ≤ 200) (hbv : (A.k (0, (0, 0)) ca).val * 16 = b.val)
    (hbneg : b.val ≤ -1) (hbbig : |b.val| ≤ 2 ^ 56)
    (x : Fin T → Fin 2560 → B16) (j : Fin T) (hx : ∀ c, x j c = if c ∈ anc then bv 16256 else 0#16) (f : HD 64) :
    (K.norm A.kn (fun (i : Fin 8 × Fin T) f => K.lin A.k (K.norm A.n1 x) i.2 (i.1, f)) (g, j) f).fin ∧
    (K.norm A.kn (fun (i : Fin 8 × Fin T) f => K.lin A.k (K.norm A.n1 x) i.2 (i.1, f)) (g, j) f).val = -1 := by
  have hmk := fun c => mark_norm16 hK heps0 heps1 hd A.n1 hn1 x j anc hanc hx c
  have haf : ∀ c, (K.norm A.n1 x j c).fin := fun c => (hmk c).1
  have hz : ∀ c, c ≠ ca → (A.k (0, (0, 0)) c).val * (K.norm A.n1 x j c).val = 0 := by
    intro c hc
    by_cases h : c ∈ anc
    · rw [hkz c h hc, zero_mul]
    · rw [(hmk c).2, if_neg h, mul_zero]
  have hca16 : (K.norm A.n1 x j ca).val = 16 := by rw [(hmk ca).2, if_pos hca]
  have hprod : (A.k (0, (0, 0)) ca).val * (K.norm A.n1 x j ca).val = b.val := by rw [hca16]; exact hbv
  have hnrm : Nrm (A.k (0, (0, 0)) ca) ∧ Nrm (K.norm A.n1 x j ca) := by
    refine ⟨hkn0, Or.inr ?_⟩
    rw [hca16]; norm_num [zpow_neg]
  obtain ⟨r1, r2⟩ := raw_key_one4 hK hsk A (K.norm A.n1 x) j (0, (0, 0)) hkf haf ca hz hb hb8 hb200 hprod hnrm
  exact key_eq4 hK heps0 heps1 hE hm hsk hT A hkn g hkeq (K.norm A.n1 x) j r1 (by rw [r2]; exact hbneg)
    (by rw [r2]; exact hbbig) f

end R1
