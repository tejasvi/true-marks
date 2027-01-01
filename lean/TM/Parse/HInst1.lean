/-
TM.Parse.HInst1: the 32 reading heads of layer 1 (TM.Parse.Lay1.A) at a MARK, as instances of R1.HeadG4A.head4Ag (as the joint
paper's R1.HInst4B does for its 17 heads).  At a MARK p of a text whose rows up to p are a MARK's input rows or ordinary rows with
the veto condition (margin Kv >= 456), the output of every head h at p is exactly its value at distance h + 1, if that value is
normal or 0:
* keys: TM.Parse.KeyInst1.key_ord (ordinary rows) and key_mark (a MARK's input rows), every key entry exactly -1;
* query: TM.Parse.Query1.query_mk1 (the bits Q1.qy[h]);
* profile numbers: the hypothesis `NumsAll` (the certificates R1.H4B.H0..H31 of heads_4b.json, distances 1..32).
-/
import TM.Parse.Query1
import R1.HeadG4A

set_option maxRecDepth 100000

open scoped BigOperators
open B16 NetSem

namespace TM.Parse.HInst1

open NetSem NetSem2 NetSem2.M3 Cert M6att R1 TM.Parse.Lay1 Models.Qwen3_4B

variable {K : Kernel} {eps : ℝ} {Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}

/-- **the profile numbers of the 32 reading heads** (distances 1..32), for the queries Q1.qy: what the certificates
R1.H4B.H0..H31 give -/
def NumsAll : Prop := ∀ n < 32, ∃ (NX : Fin 64 → ℝ) (Ptgt Poth SK : ℝ),
    HeadNums4A (fun f => (bv ((Q1.qy.getD n []).getD (flatF f) 0)).val) NX (n + 1) Ptgt Poth SK

set_option maxHeartbeats 4000000 in
/-- **a reading head of layer 1 at a MARK: exact copy of the value at distance h + 1** -/
theorem head_mk1 (hK : K.Ok3 eps 1000000 64 Tmax Pmax Ws Ns) (heps : eps = ((1:ℕ):ℝ) / ((1000000:ℕ):ℝ))
    (hE : K.EqRowsW Ws Tmax) (hd : Sz2 Ns 2560) (hm : Sz2 Ns 128) (hsq : Sh2 Ws (Fin 32 × HD 64) (Fin 2560))
    (hsk : Sh2 Ws (Fin 8 × HD 64) (Fin 2560))
    {β Kv0 : ℝ} {thr : Fin 2560 → B16} (hB : BlockOK Ws Ns A β (vecV vq 2560) Kv0 thr) (hβ : β ≤ 2 ^ 20)
    (hN : NumsAll)
    (grp : Fin 32 → Fin 8) {T : ℕ} (hT4 : T ≤ 4096) (hTm : T ≤ Tmax) (hPm : 4096 ≤ Pmax)
    (x : Fin T → Fin 2560 → B16) (p : Fin T)
    (hxb : ∀ j c, (x j c).fin ∧ |(x j c).val| ≤ 2 ^ 20)
    {Kv : ℝ} (hKv : 456 ≤ Kv)
    (hrow : ∀ j : Fin T, j ≤ p → (∀ c, x j c = if c ∈ KeyInst1.ancF then bv 16256 else 0#16) ∨
      ∑ c, vecV vq 2560 c * (x j c).val + (∑ c, |vecV vq 2560 c * (x j c).val|) / 100 ≤ -Kv * rho eps (x j))
    (hxp : ∀ c, x p c = if c ∈ KeyInst1.ancF then bv 16256 else 0#16)
    (h : Fin 32) (js : Fin T) (hjs : js.val + (h.val + 1) = p.val) (f : HD 64)
    (hn : Nrm (K.vRows grp A (K.norm A.n1 x) h js f)) :
    (K.heads grp A (K.norm A.n1 x) h p f).fin ∧
      (K.heads grp A (K.norm A.n1 x) h p f).val = (K.vRows grp A (K.norm A.n1 x) h js f).val := by
  have heps0 : 0 < eps := by rw [heps]; norm_num
  have heps1 : eps ≤ 1 / 10 ^ 5 := by rw [heps]; norm_num
  obtain ⟨NX, Ptgt, Poth, SK, N⟩ := hN h.val h.isLt
  have hkeyall : ∀ j : Fin T, j ≤ p → ∀ f,
      (K.norm A.kn (fun (i : Fin 8 × Fin T) f => K.lin A.k (K.norm A.n1 x) i.2 (i.1, f)) (grp h, j) f).fin ∧
      (K.norm A.kn (fun (i : Fin 8 × Fin T) f => K.lin A.k (K.norm A.n1 x) i.2 (i.1, f)) (grp h, j) f).val = -1 := by
    intro j hj f
    rcases hrow j hj with hmk | hveto
    · exact KeyInst1.key_mark hK heps0 heps1 hE hd hm hsk hTm (grp h) x j hmk f
    · exact KeyInst1.key_ord hK heps0 heps1 hE hd hm hsk hTm (grp h) x j (hxb j) hKv hveto f
  exact head4Ag hK heps hd hm hsq hsk (A := A) hB hβ A_n1 grp hT4 hTm hPm x p hxb h hkeyall
    (fun f => Query1.query_mk1 hK heps hd hm hsq hB x p hxp h f) N (by omega) js hjs f hn

end TM.Parse.HInst1
