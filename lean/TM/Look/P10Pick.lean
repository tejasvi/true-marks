/-
TM.Look.P10Pick: the distance-1 head of layer 10 picks the position before a MARK, YES or GIVEN row (`head0_pick`).
The keys of every position up to p are exactly -1 (TM.Look.P10K, by the kind of the position's token: MARK after the parse,
YES and GIVEN with the row PYES, every other token with the host fact v40), the query at p has the bits of the verified
compiler's distance-1 reading head (TM.Look.P10Q), and R1.HeadG4A.head4Ag with the profile certificate R1.H4B.H0.nums gives
the exact copy of the value at p - 1 in every dimension whose value is normal or 0.
-/
import TM.Look.P10Att

set_option maxRecDepth 100000

open scoped BigOperators
open B16 NetSem NetSem2 TM.System1

namespace TM.Look.P10A

open Cert NetSem2.M3 TM.Look.P10C Models.Qwen3_4B TM.Look.Data.PY

/-- the normalised value of a zero entry is 0 -/
theorem norm_zero_entry {K : Kernel} {eps : ℝ} {m0 Tmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}
    (hK : K.Ok2 eps m0 Tmax Ws Ns) (heps : 0 < eps) (hd : Sz2 Ns 2560) {T : ℕ} (x : Fin T → Fin 2560 → B16) (j : Fin T)
    (hxb : ∀ c, (x j c).fin ∧ |(x j c).val| ≤ 2 ^ 20) (c : Fin 2560) (h0 : (x j c).val = 0) :
    (K.norm TM.Look.A10.n1 x j c).val = 0 := by
  have hcard : Sz2 Ns (Fintype.card (Fin 2560)) := by rw [Fintype.card_fin]; exact hd
  have h56 : ∀ c, |(x j c).val| ≤ (2:ℝ) ^ (56:ℤ) := fun c => (hxb c).2.trans (by norm_num)
  have hone := norm_one2 hK heps TM.Look.A10.n1 x j c (Cert.bv_one) (fun c => (hxb c).1) h56 hcard
  rw [hone.2.1]
  exact (rms_zero hK x j c hcard (fun c => (hxb c).1) h56 h0).2

theorem v40_vetoSupport (c : Fin 2560) (h : fld vq40 c.val % 32768 ≠ 0) : c.val ∈ Q4.vetoSupport := by
  have := List.all_eq_true.mp v40_in c.val (List.mem_range.mpr c.isLt)
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this
  rcases this with h1 | h1
  · exact absurd h1 h
  · exact h1

theorem at'_eq (r : Fin dq → B16) (c : Fin dq) : at' r c.val = (r c).val := by
  unfold at'; rw [dite_eq_left c.isLt]

/-- the normalised MARK row after the parse: finite, 16 at the anchors, 0 where the row is 0 -/
theorem norm_mark {K : Kernel} {base : ℝ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}
    (hK : K.Ok3 (1 / 1000000) base 64 4096 4096 Ws Ns) (hd : Sz2 Ns 2560) {pl : Option (Line Nm)} {T : ℕ}
    (x : Fin T → Fin 2560 → B16) (j : Fin T) (hr : ParseRow pl (x j)) :
    (∀ c : Fin 2560, c.val ∈ Q4.anchors → (K.norm TM.Look.A10.n1 x j c).val = 16) ∧
    (∀ c : Fin 2560, (x j c).val = 0 → (K.norm TM.Look.A10.n1 x j c).val = 0) ∧
    (∀ c : Fin 2560, (x j c).val = (2:ℝ) ^ (-6:ℤ) → (K.norm TM.Look.A10.n1 x j c).val = 1 / 4) := by
  have hanc : ∀ c : Fin 2560, c.val ∈ TM.Parse.anc → (x j c).val = 1 := by
    intro c hc
    have := hr.anchors c.val hc
    rwa [at'_eq] at this
  have hS : TM.Parse.restSq (x j) ≤ 356 / 10000 := hr.budget
  have hn := fun c => TM.Parse.norm16 hK rfl hd (w := TM.Look.A10.n1) (fun c => Cert.bv_one) x j hr.fin hanc hS c
  refine ⟨fun c hc => ?_, fun c h0 => (hn c).2.1 h0, fun c h6 => ?_⟩
  · have hb : (bv 16768).fin ∧ 2 ≤ (bv 16768).ex := ⟨by decide, by decide⟩
    rw [(hn c).2.2 (bv 16768) hb.1 hb.2 (by rw [hanc c hc, TM.Look.P10Q.v16768']; norm_num), TM.Look.P10Q.v16768']
  · have hv : (bv 16000).val = 1 / 4 := by
      rw [val_iv, show iv 16000 = 2 ^ 131 by decide]; norm_num [zpow_neg]
    have hb : (bv 16000).fin ∧ 2 ≤ (bv 16000).ex := ⟨by decide, by decide⟩
    rw [(hn c).2.2 (bv 16000) hb.1 hb.2 (by rw [h6, hv]; norm_num [zpow_neg]), hv]

/-- the normalised row PYES (at YES and GIVEN): finite, within 1/200 of x / rho, and the entries outside `pyesBad` known -/
theorem norm_yes {K : Kernel} {base : ℝ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}
    (hK : K.Ok3 (1 / 1000000) base 64 4096 4096 Ws Ns) (hd : Sz2 Ns 2560) {T : ℕ}
    (x : Fin T → Fin 2560 → B16) (j : Fin T) (hx : x j = Cert.rowE TM.Parse.PYES 2560) :
    (∀ c : Fin 2560, c.val ∉ pyesBad → (K.norm TM.Look.A10.n1 x j c).val = (bv (pyesHat.getD c.val 0)).val) ∧
    (∀ c : Fin 2560, (x j c).val = (bv (pyesBits.getD c.val 0)).val) := by
  have hxc : ∀ c : Fin 2560, x j c = bv (pyesBits.getD c.val 0) := fun c => by rw [hx, TM.Look.P10Y.pyes_row]
  obtain ⟨-, hk, -, -⟩ := TM.Look.P10Y.norm_known hK (by norm_num) hd TM.Look.P10Y.pyes_chk TM.Look.A10.n1
    (fun c => Cert.bv_one) x j hxc
  exact ⟨fun c hc => (hk c hc).2, fun c => by rw [hxc c]⟩

set_option maxHeartbeats 4000000 in
/-- **the distance-1 head of layer 10 picks the position before a MARK, YES or GIVEN row**: its output at p in a dimension
f is exactly the value of p - 1 there, if that value is normal or 0 -/
theorem head0_pick (host : Net Vq dq Hq Gq mq Fq) (rowE : Fin Vq → Fin dq → B16) (hH : HostFacts host rowE)
    (hY : YesRows rowE) (K : Kernel) (hK : KernelRules K 1000000 host) (parse : List (Fin Vq) → Option (Line Nm)) {T : ℕ}
    (ts : Fin T → Fin Vq) (hsh : Shape q4 ts) (x : Fin T → Fin dq → B16) (hx : ParseOK host parse rowE ts x)
    (p : Fin T) (hp : ts p = q4.MARK ∨ ts p = q4.YES ∨ ts p = q4.GIVEN) (js : Fin T) (hjs : js.val + 1 = p.val)
    (f : HD 64) (hn : Nrm (K.vRows host.grp TM.Look.A10 (K.norm TM.Look.A10.n1 x) 0 js f)) :
    (K.heads host.grp TM.Look.A10 (K.norm TM.Look.A10.n1 x) 0 p f).fin ∧
      (K.heads host.grp TM.Look.A10 (K.norm TM.Look.A10.n1 x) 0 p f).val =
        (K.vRows host.grp TM.Look.A10 (K.norm TM.Look.A10.n1 x) 0 js f).val := by
  have hK3 : K.Ok3 (1 / 1000000) 1000000 64 4096 4096 (shapes Vq dq Hq Gq mq Fq) (normLens dq mq) := hK.1
  have hE : K.EqRowsW (shapes Vq dq Hq Gq mq Fq) 4096 := hK.2
  have hd : Sz2 (normLens dq mq) 2560 := by unfold Sz2 normLens; decide
  have hm : Sz2 (normLens dq mq) 128 := by unfold Sz2 normLens; decide
  have hsq := sh2_of (ι := Fin 32 × HD 64) (κ := Fin 2560) (a := 4096) (b := 2560) (by simp [HD]) (by simp) (by norm_num) (by decide)
  have hsk := sh2_of (ι := Fin 8 × HD 64) (κ := Fin 2560) (a := 1024) (b := 2560) (by simp [HD]) (by simp) (by norm_num) (by decide)
  have hso := sh2_of (ι := Fin 2560) (κ := Fin 32 × HD 64) (a := 2560) (b := 4096) (by simp) (by simp [HD]) (by norm_num) (by decide)
  have hsg := sh2_of (ι := Fin 9728) (κ := Fin 2560) (a := 9728) (b := 2560) (by simp) (by simp) (by norm_num) (by decide)
  have hsd := sh2_of (ι := Fin 2560) (κ := Fin 9728) (a := 2560) (b := 9728) (by simp) (by simp) (by norm_num) (by decide)
  have hB := TM.Look.Chk.L10.block_ok hd hm hsq hsk hso hsg hsd
  have heps0 : (0:ℝ) < 1 / 1000000 := by norm_num
  have heps1 : (1:ℝ) / 1000000 ≤ 1 / 10 ^ 5 := by norm_num
  have hxb : ∀ j c, (x j c).fin ∧ |(x j c).val| ≤ 2 ^ 20 := fun j c => parseOK_small hH hx j c
  have hT : T ≤ 4096 := hsh.1
  have hg0 : host.grp 0 = (0 : Fin 8) := by rw [hH.grp]; rfl
  have hwf : ∀ c, (TM.Look.A10.n1 c).fin ∧ (TM.Look.A10.n1 c).val = 1 := fun c => Cert.bv_one
  have hab : ∀ j c, (K.norm TM.Look.A10.n1 x j c).fin ∧ |(K.norm TM.Look.A10.n1 x j c).val| ≤ 2 * 2560 := by
    intro j c
    have h := ord_norm2 hK3.toOk2 heps0 hwf (by norm_num) hd x j (hxb j) c
    exact ⟨h.1, by simpa using h.2.1⟩
  have hyes : ∀ j, (ts j = q4.YES ∨ ts j = q4.GIVEN) → x j = Cert.rowE TM.Parse.PYES 2560 := by
    intro j hj
    have hnm : ts j ≠ q4.MARK := by rcases hj with h | h <;> rw [h] <;> decide
    rw [hx.others j hnm]
    unfold inRow
    rcases hj with h | h
    · rw [h, if_pos (by decide)]; exact hY.1
    · rw [h, if_pos (by decide)]; exact hY.2
  -- the keys
  have hkeyall : ∀ j : Fin T, j ≤ p → ∀ f : HD 64,
      (K.norm TM.Look.A10.kn (fun (i : Fin 8 × Fin T) f => K.lin TM.Look.A10.k (K.norm TM.Look.A10.n1 x) i.2 (i.1, f))
        (host.grp 0, j) f).fin ∧
      (K.norm TM.Look.A10.kn (fun (i : Fin 8 × Fin T) f => K.lin TM.Look.A10.k (K.norm TM.Look.A10.n1 x) i.2 (i.1, f))
        (host.grp 0, j) f).val = -1 := by
    intro j _ f
    rw [hg0]
    by_cases hjm : ts j = q4.MARK
    · have hr := hx.marks j hjm
      obtain ⟨hanc, hzero, -⟩ := norm_mark hK3 hd x j hr
      have hav : ∀ c : Fin 2560, fld vq40 c.val % 32768 ≠ 0 → (K.norm TM.Look.A10.n1 x j c).val = 0 := by
        intro c hc
        apply hzero c
        have := hr.veto c.val (v40_vetoSupport c hc)
        rwa [at'_eq] at this
      have h16 : (K.norm TM.Look.A10.n1 x j TM.Look.P10K.ca1).val = 16 := hanc _ (by decide)
      have hb : (bv 49408).val = -8 := by rw [val_iv, show iv 49408 = -(2 ^ 136) by decide]; norm_num [zpow_neg]
      exact TM.Look.P10K.key_one10 hK3 heps0 heps1 hE hm hsk hT x j (fun c => (hab j c).1) hav (b := bv 49408)
        (by decide) (by decide) (by decide) (by rw [h16, hb]; norm_num) (by rw [hb]; norm_num) (by rw [hb]; norm_num)
        (Or.inr (by rw [h16]; norm_num [zpow_neg])) f
    · by_cases hjy : ts j = q4.YES ∨ ts j = q4.GIVEN
      · have hxj := hyes j hjy
        obtain ⟨hk, hv⟩ := norm_yes hK3 hd x j hxj
        obtain ⟨h1, -, -, hv40, hb1, -⟩ := TM.Look.P10Y.pyes_hat_chk
        have hav : ∀ c : Fin 2560, fld vq40 c.val % 32768 ≠ 0 → (K.norm TM.Look.A10.n1 x j c).val = 0 := by
          intro c hc
          apply norm_zero_entry hK3.toOk2 heps0 hd x j (hxb j) c
          have := List.all_eq_true.mp hv40 c.val (List.mem_range.mpr c.isLt)
          simp only [Bool.or_eq_true, beq_iff_eq] at this
          rcases this with h | h
          · exact absurd h hc
          · rw [hv c, h, bv_zero, NetSem2.val_zero16]
        have h98 : (K.norm TM.Look.A10.n1 x j TM.Look.P10K.ca1).val = 9 / 8 := by
          rw [hk TM.Look.P10K.ca1 hb1]
          show (bv (pyesHat.getD 1 0)).val = 9 / 8
          rw [h1, val_iv, show iv 16272 = 9 * 2 ^ 130 by decide]; norm_num [zpow_neg]
        have hb : (bv 48912).val = -(9 / 16) := by
          rw [val_iv, show iv 48912 = -(9 * 2 ^ 129) by decide]; norm_num [zpow_neg]
        exact TM.Look.P10K.key_one10 hK3 heps0 heps1 hE hm hsk hT x j (fun c => (hab j c).1) hav (b := bv 48912)
          (by decide) (by decide) (by decide) (by rw [h98, hb]; norm_num) (by rw [hb]; norm_num) (by rw [hb]; norm_num)
          (Or.inr (by rw [h98]; norm_num [zpow_neg])) f
      · push_neg at hjy
        have hxj := hx.others j hjm
        have hv40 := hH.v40 (ts j) hjm hjy.1 hjy.2
        unfold VetoMargin at hv40
        have hveq : ∀ c : Fin 2560, veto40 c = vecV TM.Look.vq40 2560 c := fun c => (TM.Look.V40.vecV_vq40 c).symm
        simp only [hveq] at hv40
        rw [← hxj] at hv40
        exact TM.Look.P10K.key_ord10 hK3 heps0 heps1 hE hd hm hsk hT x j (hxb j) (Kv := K40) (by unfold K40; norm_num)
          hv40 f
  -- the query
  have hmode : ((K.norm TM.Look.A10.n1 x p 17).val = 16 ∧ (K.norm TM.Look.A10.n1 x p 966).val = 0) ∨
      ((K.norm TM.Look.A10.n1 x p 17).val = 0 ∧ (K.norm TM.Look.A10.n1 x p 966).val = 2) := by
    rcases hp with hpm | hpy
    · left
      have hr := hx.marks p hpm
      obtain ⟨hanc, hzero, -⟩ := norm_mark hK3 hd x p hr
      refine ⟨hanc 17 (by decide), hzero 966 ?_⟩
      have := hr.veto 966 (by decide)
      unfold at' at this
      rw [dif_pos (by decide : (966:ℕ) < dq)] at this
      exact this
    · right
      have hxp := hyes p hpy
      obtain ⟨hk, hv⟩ := norm_yes hK3 hd x p hxp
      obtain ⟨-, h966, h17, -, -, hb966⟩ := TM.Look.P10Y.pyes_hat_chk
      have hx17 : (x p 17).val = 0 := by
        rw [hv 17]
        show (bv (pyesBits.getD 17 0)).val = 0
        rw [h17, bv_zero, NetSem2.val_zero16]
      refine ⟨norm_zero_entry hK3.toOk2 heps0 hd x p (hxb p) 17 hx17, ?_⟩
      rw [hk 966 hb966]
      show (bv (pyesHat.getD 966 0)).val = 2
      rw [h966]; exact TM.Look.P10Q.v16384
  have hQ := fun f => TM.Look.P10Q.query10 hK3 (by norm_num) hm hsq hB.q hB.qb x p (hab p) hmode f
  exact R1.head4Ag hK3 (by norm_num) hd hm hsq hsk hB (by show ((5120 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) ≤ 2 ^ 20; norm_num)
    TM.Look.P10K.A_n1 host.grp hT hT le_rfl x p hxb 0 hkeyall hQ R1.H4B.H0.nums le_rfl js hjs f hn

end TM.Look.P10A
