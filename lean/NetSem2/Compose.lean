/-
NetSem2.Compose: the conditions split into what the table certificate proves about one checkpoint (`TableOK`) and what is checked on the
block alone (`BlockOK`).  Together they give `Quiet2`, hence unchanged logits for every rest of the model.
-/
import NetSem2.Veto

open scoped BigOperators
open B16 NetSem

namespace NetSem2

variable {K : Kernel} {eps : ℝ} {Tmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ} {V d H G m F T : ℕ}

/-- What the certificate of one checkpoint proves about its embedding table `E`: every entry of an ordinary token is finite, not zero,
below 2^20 and at least the column's threshold `thr`; an entry may be plus zero, and the veto `v` has margin `Kv` on every ordinary token. -/
structure TableOK (E : Fin V → Fin d → B16) (ord : Fin V → Prop) (eps : ℝ) (v : Fin d → ℝ) (Kv : ℝ) (thr : Fin d → B16) : Prop where
  emb : ∀ t, ord t → ∀ c, (E t c).fin ∧ ((E t c).val ≠ 0 ∨ E t c = 0#16) ∧ |(E t c).val| ≤ 2 ^ 20 ∧ |(thr c).val| ≤ |(E t c).val|
  veto : VetoOK E ord eps v Kv

/-- The conditions on the block alone, relative to the veto `v`, its margin `Kv` and the thresholds `thr` of the table. -/
structure BlockOK (Ws : Finset (ℕ × ℕ)) (Ns : Finset ℕ) (A : Layer d H G m F) (β : ℝ) (v : Fin d → ℝ) (Kv : ℝ) (thr : Fin d → B16) :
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
  q : ∀ i c, (A.q i c).fin
  qb : ∀ i, ∑ c, |(A.q i c).val| ≤ 2 ^ 14
  k : ∀ i c, (A.k i c).fin
  kb : ∀ i, ∑ c, |(A.k i c).val| ≤ 2 ^ 14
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

theorem quiet_of_ok (heps : 0 < eps) {A : Layer d H G m F} {E : Fin V → Fin d → B16} {ord : Fin V → Prop} {β : ℝ} {v : Fin d → ℝ}
    {Kv : ℝ} {thr : Fin d → B16} (hT : TableOK E ord eps v Kv thr) (hB : BlockOK Ws Ns A β v Kv thr) : Quiet2 Ws Ns A E ord eps β where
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

/-- **Nothing else changes, for one checkpoint.**  If the table certificate holds for the embedding table `E`, then for EVERY model
with that embedding table (any weights, any architecture after the embedding) and every block that meets `BlockOK`, all logits of every
sequence of ordinary tokens (at most `Tmax`) stay bit for bit the same, on every machine that meets contract v2. -/
theorem unchanged_of_ok (hK : K.Ok2 eps m Tmax Ws Ns) (heps : 0 < eps) {E : Fin V → Fin d → B16} {ord : Fin V → Prop}
    [DecidablePred ord] {v : Fin d → ℝ} {Kv : ℝ} {thr : Fin d → B16} (hT : TableOK E ord eps v Kv thr)
    (N : Model V d) (hN : N.emb = E) (qk : Bool) (grp : Fin H → Fin G) {A : Layer d H G m F} {β : ℝ}
    (hB : BlockOK Ws Ns A β v Kv thr) (rows : Fin V → Fin d → B16) (ts : Fin T → Fin V) (hTT : T ≤ Tmax) (hord : ∀ p, ord (ts p)) :
    (N.patch (fun x => K.layerG qk grp A x) ord rows).logits ts = N.logits ts := by
  subst hN
  exact patched_logits2 hK heps N qk grp rows (quiet_of_ok heps hT hB) ts hTT hord

end NetSem2
