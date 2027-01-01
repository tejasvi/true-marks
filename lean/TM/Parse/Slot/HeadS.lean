/-
TM.Parse.Slot.HeadS: **lemma S** for the slot heads of layers 8 and 9: at a MARK p of a stream with the invariant
(TM.Parse.StreamInv), the head h < 7 of a slot layer, whose slot h + b0 has one-hot selection codes, returns the value row of
the position at the selected distance d = selPlace exactly.
* the query: the library's normalised query of distance d (TM.Parse.Slot.query_slot);
* the keys: -1 at every position up to p in the head's group h / 4 < 2 (key_ordS at the rows of other tokens, by the table's veto
  margin; key_markS at the MARK rows, in integer form with codes 0 on the veto's support);
* the profile numbers of the library head of distance d (`LibNums`, a hypothesis here; the certificates H0..H31 discharge it);
* the head: TM.Parse.Slot.head4AX (BlockOKX, ending in the pick lemma TM.Look.attn_pick_of_levels).
-/
import TM.Parse.Slot.HeadAll

set_option maxRecDepth 100000

open scoped BigOperators
open B16 NetSem

namespace TM.Parse.Slot

open NetSem NetSem2 NetSem2.M3 Cert M6att R1 Models.Qwen3_4B TM.Gen

variable {K : Kernel} {eps : ℝ} {Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}

/-- the library's normalised query of distance k + 1 (the bits Q1.qy[k]), as real numbers -/
noncomputable def QvL (k : ℕ) : HD 64 → ℝ := fun f => (bv ((Q1.qy.getD k []).getD (flatF f) 0)).val

/-- **the profile numbers of the 32 library heads** (R1.HeadNums4A of the query QvL k at the distance k + 1) -/
def LibNums : Prop := ∀ k < 32, ∃ (NX : Fin 64 → ℝ) (Ptgt Poth SK : ℝ), HeadNums4A (QvL k) NX (k + 1) Ptgt Poth SK

/-- the selected place of a slot is between 1 and 32 -/
theorem selPlace_range (z : ℕ → ℤ) (s : ℕ) (hlen : (selCols.getD s []).length = 32) :
    1 ≤ selPlace z s ∧ selPlace z s ≤ 32 := by
  unfold selPlace
  cases h : (selCols.getD s []).findIdx? (fun c => z c == 1) with
  | none => simp
  | some k =>
    have hk : k < (selCols.getD s []).length := by
      obtain ⟨hk, -⟩ := List.findIdx?_eq_some_iff_findIdx_eq.mp h
      exact hk
    simp only [Option.map_some, Option.getD_some]
    omega

set_option maxHeartbeats 4000000 in
/-- **lemma S: the slot head at a MARK copies the value row at the selected distance** -/
theorem head_slot (hK : K.Ok3 eps 1000000 64 Tmax Pmax Ws Ns) (heps : eps = ((1:ℕ):ℝ) / ((1000000:ℕ):ℝ))
    (hE : K.EqRowsW Ws Tmax) {B : BlockData} {b0 : ℕ} (hD : KeyData B) (hQ : QueryData B b0)
    (cqhat : (List.range 32).all (fun j => chkNorm1 (Q1.qraw.getD j []) (Q1.qhat.getD j []) (Q1.Rq.getD j 0)) = true)
    (cqy : (List.range 32).all (fun j => chkKey1 Q1.qnL (Q1.qhat.getD j []) (Q1.qy.getD j [])) = true) (hN : LibNums)
    {β Kv0 : ℝ} {thr0 : Fin 2560 → B16} (hB : BlockOKX Ws Ns (AL B) β (vecV vq 2560) Kv0 thr0 24) (hβ : β ≤ 2 ^ 20)
    (grp : Fin 32 → Fin 8) (hgrp : ∀ h : Fin 32, (grp h).val = h.val / 4)
    {V : ℕ} {E : Fin V → Fin 2560 → B16} {isM : Fin V → Prop} {Kv : ℝ} {thr : Fin 2560 → B16}
    (hT : TableOK E (fun t => ¬ isM t) eps (vecV vq 2560) Kv thr) (hKv : 456 ≤ Kv)
    {T : ℕ} (hT4 : T ≤ 4096) (hTm : T ≤ Tmax) (hPm : 4096 ≤ Pmax) {ts : Fin T → Fin V}
    {Zr : Fin T → ℕ → ℤ} {x : Fin T → Fin 2560 → B16} (hx : StreamInv vq E isM ts Zr x)
    (p : Fin T) (hp : isM (ts p)) (h : Fin 32) (hh : h.val < 7) (hsel : SelOK (Zr p) (h.val + b0))
    (js : Fin T) (hjs : js.val + selPlace (Zr p) (h.val + b0) = p.val) (f : HD 64)
    (hn : Nrm (K.vRows grp (AL B) (K.norm (AL B).n1 x) h js f)) :
    (K.heads grp (AL B) (K.norm (AL B).n1 x) h p f).fin ∧
      (K.heads grp (AL B) (K.norm (AL B).n1 x) h p f).val = (K.vRows grp (AL B) (K.norm (AL B).n1 x) h js f).val := by
  have heps0 : 0 < eps := by rw [heps]; norm_num
  have heps1 : eps ≤ 1 / 10 ^ 5 := by rw [heps]; norm_num
  have heps2 : eps = 1 / 1000000 := by rw [heps]; norm_num
  have hxb : ∀ j c, (x j c).fin ∧ |(x j c).val| ≤ 2 ^ 20 := fun j c => hx.bound hT j c
  have hzN := zN_eq (hx.wide p hp)
  have hg2 : (grp h).val < 2 := by rw [hgrp]; omega
  -- the query
  have hqs := all_chk hQ.qs hh
  simp only [Bool.and_eq_true, beq_iff_eq] at hqs
  have hlen : (selCols.getD (h.val + b0) []).length = 32 := hqs.1
  obtain ⟨hd1, hd32⟩ := selPlace_range (Zr p) (h.val + b0) hlen
  set d := selPlace (Zr p) (h.val + b0) with hd
  have hsel' : SelOK (zN (fun c : Fin 2560 => Zr p c.val)) (h.val + b0) := by rw [hzN]; exact hsel
  have hQv : ∀ f', (K.norm (AL B).qn (fun (i : Fin 32 × Fin T) f => K.lin (AL B).q (K.norm (AL B).n1 x) i.2 (i.1, f))
      (h, p) f').fin ∧
      (K.norm (AL B).qn (fun (i : Fin 32 × Fin T) f => K.lin (AL B).q (K.norm (AL B).n1 x) i.2 (i.1, f)) (h, p) f').val =
        QvL (d - 1) f' := by
    intro f'
    have hq := query_slot hK heps hB.dsz hB.msz hB.sq hQ cqhat cqy x p (hx.marks p hp) h hh hsel' f'
    rw [hzN] at hq
    exact hq
  -- the keys
  have hkey : ∀ j : Fin T, j ≤ p → ∀ f',
      (K.norm (AL B).kn (fun (i : Fin 8 × Fin T) f => K.lin (AL B).k (K.norm (AL B).n1 x) i.2 (i.1, f)) (grp h, j) f').fin ∧
      (K.norm (AL B).kn (fun (i : Fin 8 × Fin T) f => K.lin (AL B).k (K.norm (AL B).n1 x) i.2 (i.1, f)) (grp h, j) f').val =
        -1 := by
    intro j _ f'
    by_cases hm : isM (ts j)
    · exact key_markS hK heps2 hE hB.dsz hB.msz hB.sk hTm hD (grp h) hg2 x j (hx.marks j hm)
        (fun c hc => hx.veto j hm c hc) f'
    · have hxj := hx.others j hm
      exact key_ordS hK heps0 heps1 hE hB.dsz hB.msz hB.sk hTm hD (grp h) hg2 x j (hxb j) hKv
        (by rw [hxj]; exact hT.veto (ts j) hm) f'
  -- the profile numbers of distance d
  obtain ⟨NX, Ptgt, Poth, SK, N⟩ := hN (d - 1) (by omega)
  rw [show d - 1 + 1 = d by omega] at N
  exact head4AX hK heps hB hβ (AL_n1 B) grp hT4 hTm hPm x p hxb h hkey hQv N hd1 js hjs f hn

end TM.Parse.Slot

#print axioms TM.Parse.Slot.head_slot
