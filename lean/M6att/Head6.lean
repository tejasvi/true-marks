/-
M6att.Head6: one attention head of an M6 kit-v1 block at the marker.
* `head6`: exact copy of the value at distance δ (M3.HeadGen.head_pick), from the exact query of the head at the marker, the keys -1
  of every ordinary row (Gen.key_ord), the keys 0 of the marker row (Gen.key_zero) and the profile numbers of the head (HeadNums6);
* `head6_bd`: every head is finite and at most 2^28 at the marker (head_bd).
The layer is any layer with the block certificate BlockOK, key rows 2^-4 * veto (all equal) and weights 1 for n1 and kn.
-/
import M6att.Gen
import M3.HeadNumsGen

set_option maxRecDepth 100000

open scoped BigOperators
open B16 NetSem

namespace M6att

open NetSem NetSem2 NetSem2.M3 Cert

variable {K : Kernel} {eps : ℝ} {Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}

/-- the profile numbers of one head: the exactly rotated dot product with the key -1 reaches Ptgt at distance δ and stays below Poth
at every other distance 1..4095; slack, size and margins -/
structure HeadNums6 (Qv : HD 64 → ℝ) (NX : Fin 64 → ℝ) (δ : ℕ) (Ptgt Poth SK : ℝ) : Prop where
  pk : Ptgt ≤ exDot 1000000 Qv (fun _ => -1) δ
  po : ∀ n : ℕ, n < 4096 → n ≠ 0 → n ≠ δ → exDot 1000000 Qv (fun _ => -1) n ≤ Poth
  nx0 : ∀ i, 0 ≤ NX i
  nx : ∀ i, Qv (0, i) ^ 2 + Qv (1, i) ^ 2 ≤ NX i ^ 2
  sk : sig * ∑ i, psz Qv i * 2 + 64 * (2:ℝ) ^ (-80:ℤ) ≤ SK
  sz : ∑ i, NX i * (99 / 70) + SK ≤ 46340
  mg : Poth + SK + 2262.76 ≤ Ptgt - SK
  m0 : 64 * (2:ℝ) ^ (-80:ℤ) + 2262.76 ≤ Ptgt - SK
  qb : ∀ f, |Qv f| ≤ 2 ^ 40

theorem card_HD64 : (Fintype.card (HD 64) : ℝ) = 128 := by simp [HD]

set_option maxHeartbeats 4000000 in
/-- **one head of an M6 kit-v1 block at the marker: exact copy of the value at distance δ** -/
theorem head6 (hK : K.Ok3 eps 1000000 64 Tmax Pmax Ws Ns) (heps : eps = ((1:ℕ):ℝ) / ((1000000:ℕ):ℝ)) (hE : K.EqRowsW Ws Tmax)
    (hd : Sz2 Ns 1024) (hm : Sz2 Ns 128) (hsq : Sh2 Ws (Fin 16 × HD 64) (Fin 1024)) (hsk : Sh2 Ws (Fin 8 × HD 64) (Fin 1024))
    {A : Layer 1024 16 8 64 3072} {β Kv0 : ℝ} {vq : Nat} {thr : Fin 1024 → B16}
    (hB : BlockOK Ws Ns A β (vecV vq 1024) Kv0 thr) (hβ : β ≤ 2 ^ 20)
    (hAn1 : ∀ c, A.n1 c = bv 16256) (hkn : ∀ f, A.kn f = bv 16256)
    (hkeq : ∀ i c, A.k i c = A.k (0, (0, 0)) c)
    (hkv : ∀ c, (A.k (0, (0, 0)) c).fin ∧ (A.k (0, (0, 0)) c).val = (2:ℝ) ^ (-4:ℤ) * vecV vq 1024 c)
    (hV0 : ∑ c : Fin 1024, |vecV vq 1024 c| ≤ 200000)
    (grp : Fin 16 → Fin 8) {T : ℕ} (hT4 : T ≤ 4096) (hTm : T ≤ Tmax) (hPm : 4096 ≤ Pmax)
    (x : Fin T → Fin 1024 → B16) (p : Fin T)
    (hxb : ∀ j c, (x j c).fin ∧ |(x j c).val| ≤ 2 ^ 20)
    (hordv : ∀ j, j ≠ p → ∃ Kv : ℝ, 18000 ≤ Kv ∧
      ∑ c, vecV vq 1024 c * (x j c).val + (∑ c, |vecV vq 1024 c * (x j c).val|) / 100 ≤ -Kv * rho eps (x j))
    (hzp : ∀ i c, (A.k i c).val = 0 ∨ (x p c).val = 0)
    (h : Fin 16) {Qv : HD 64 → ℝ}
    (hQ : ∀ f, (K.norm A.qn (fun (i : Fin 16 × Fin T) f => K.lin A.q (K.norm A.n1 x) i.2 (i.1, f)) (h, p) f).fin ∧
      (K.norm A.qn (fun (i : Fin 16 × Fin T) f => K.lin A.q (K.norm A.n1 x) i.2 (i.1, f)) (h, p) f).val = Qv f)
    {NX : Fin 64 → ℝ} {δ : ℕ} {Ptgt Poth SK : ℝ} (N : HeadNums6 Qv NX δ Ptgt Poth SK) (hδ : 1 ≤ δ)
    (js : Fin T) (hjs : js.val + δ = p.val) (f : HD 64) (hn : Nrm (K.vRows grp A (K.norm A.n1 x) h js f)) :
    (K.heads grp A (K.norm A.n1 x) h p f).fin ∧
      (K.heads grp A (K.norm A.n1 x) h p f).val = (K.vRows grp A (K.norm A.n1 x) h js f).val := by
  have heps0 : 0 < eps := by rw [heps]; norm_num
  have heps1 : eps ≤ 1 / 10 ^ 5 := by rw [heps]; norm_num
  have hw1 : ∀ c, (A.n1 c).fin ∧ (A.n1 c).val = 1 := fun c => by rw [hAn1]; exact bv_one
  set a := K.norm A.n1 x with ha
  have hab : ∀ j c, (a j c).fin ∧ |(a j c).val| ≤ 2 * 1024 := by
    intro j c
    have h := ord_norm2 hK.toOk2 heps0 hw1 (by norm_num) hd x j (hxb j) c
    exact ⟨h.1, h.2.1⟩
  have hm2 : Sz2 Ns (2 * 64) := hm
  have hin := fun j => inner_bd2 hK.toOk2 heps0 true A (by norm_num) hd hm2 (by norm_num) hsq hsk hB.q hB.qb
    hB.k hB.kb hB.qn hB.kn a j (hab j)
  have hqa : ∀ a' j f, (K.qRows A a a' j f).fin ∧ |(K.qRows A a a' j f).val| ≤ (2:ℝ) ^ (40:ℤ) :=
    fun a' j f => ⟨((hin j).1 a' f).1, ((hin j).1 a' f).2.trans (by norm_num)⟩
  have hka : ∀ a' j f, (K.kRows A a (grp a') j f).fin ∧ |(K.kRows A a (grp a') j f).val| ≤ (2:ℝ) ^ (40:ℤ) :=
    fun a' j f => ⟨((hin j).2 (grp a') f).1, ((hin j).2 (grp a') f).2.trans (by norm_num)⟩
  have hvb' : ∀ i, ∑ c, |(A.v i c).val| ≤ 2 ^ 14 := by
    intro i
    have h1 := hB.vb i
    have h2 : (0:ℝ) ≤ ∑ c, |(A.v i c).val| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    push_cast at h1
    nlinarith
  have hvbd : ∀ a' j f, (K.vRows grp A a a' j f).fin ∧ |(K.vRows grp A a a' j f).val| ≤ 2 ^ 27 := by
    intro a' j f
    have := lin_bd2 hK.toOk2 A.v a j (grp a', f) hsk (fun c => hB.vf _ c) (fun c => (hab j c).1)
      (sum_prod_le _ _ (hvb' (grp a', f)) (fun c => (hab j c).2) (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
      (s := 24) (by
        rw [Finset.sum_add_distrib]
        have h2 : ∑ c : Fin 1024, |(a j c).val| ≤ ∑ _c : Fin 1024, (2 * 1024 : ℝ) :=
          Finset.sum_le_sum fun c _ => (hab j c).2
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
        have h1 := hvb' (grp a', f)
        have : (2:ℝ) ^ (24:ℤ) = 16777216 := by norm_num
        push_cast at h2
        linarith)
    refine ⟨this.1, this.2.trans ?_⟩
    have : (2:ℝ) ^ ((24:ℤ) - 124) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
    linarith
  have hva : ∀ a' j f, (K.vRows grp A a a' j f).fin ∧ |(K.vRows grp A a a' j f).val| ≤ (2:ℝ) ^ (100:ℤ) :=
    fun a' j f => ⟨(hvbd a' j f).1, (hvbd a' j f).2.trans (by norm_num)⟩
  -- positions
  have hpT : p.val < 4096 := lt_of_lt_of_le p.isLt hT4
  have hpP : p.val < Pmax := lt_of_lt_of_le hpT hPm
  have hjP : ∀ j : Fin T, j ≤ p → j.val < Pmax := fun j hj => lt_of_le_of_lt (Fin.le_def.mp hj) hpP
  have hjsp : js ≤ p := Fin.le_def.mpr (by omega)
  have hjsne : js ≠ p := fun e => by rw [e] at hjs; omega
  -- query and keys
  set Xq : Fin 16 → Fin T → HD 64 → B16 := fun h j f =>
    K.norm A.qn (fun (i : Fin 16 × Fin T) f => K.lin A.q a i.2 (i.1, f)) (h, j) f with hXq
  set Xk : Fin 8 → Fin T → HD 64 → B16 := fun g j f =>
    K.norm A.kn (fun (i : Fin 8 × Fin T) f => K.lin A.k a i.2 (i.1, f)) (g, j) f with hXk
  have hkey : ∀ j, j ≠ p → ∀ g f, (Xk g j f).fin ∧ (Xk g j f).val = -1 := by
    intro j hj g f
    obtain ⟨Kv, hKv, hveto⟩ := hordv j hj
    exact key_ord hK heps0 heps1 hE hd hm hsk hTm A hAn1 hkn hkeq hkv hV0 x j (hxb j) hKv hveto g f
  have hkeyp : ∀ g f, (Xk g p f).fin ∧ (Xk g p f).val = 0 := fun g f =>
    key_zero hK heps0 hd hm hsk A hAn1 hkn hB.k x p (hxb p) hzp g f
  have hxq : ∀ f, (Xq h p f).fin ∧ |(Xq h p f).val| ≤ (2:ℝ) ^ (40:ℤ) :=
    fun f => ⟨(hQ f).1, by rw [(hQ f).2]; exact (N.qb f).trans (by norm_num)⟩
  have hxk : ∀ j ≤ p, ∀ f, (Xk (grp h) j f).fin ∧ |(Xk (grp h) j f).val| ≤ (2:ℝ) ^ (40:ℤ) := by
    intro j _ f
    by_cases hj : j = p
    · rw [hj]; exact ⟨(hkeyp _ f).1, by rw [(hkeyp _ f).2, abs_zero]; positivity⟩
    · exact ⟨(hkey j hj _ f).1, by rw [(hkey j hj _ f).2]; norm_num⟩
  have hsq128 : Real.sqrt (Fintype.card (HD 64)) = Real.sqrt 128 := by rw [card_HD64]
  have hlo := sqrt128_lo
  have hhi := sqrt128_hi
  -- size
  have hsz : ∀ j ≤ p, ∑ f, |(K.rope Xq h p f).val * (K.rope Xk (grp h) j f).val| ≤ 4096 * Real.sqrt (Fintype.card (HD 64)) := by
    intro j hj
    rw [hsq128]
    by_cases hjp : j = p
    · rw [hjp]
      have hz := size_class hK Xq Xk h (grp h) p p hpP hpP hxq (hxk p le_rfl) Qv (fun _ => 0) (fun f => (hQ f).2)
        (fun f => (hkeyp _ f).2) NX (fun _ => 0) N.nx0 (fun _ => le_rfl) N.nx (fun i => by simp) (64 * (2:ℝ) ^ (-80:ℤ))
        (by simp [psz])
      simp only [mul_zero, Finset.sum_const_zero, zero_add] at hz
      have : 64 * (2:ℝ) ^ (-80:ℤ) ≤ 1 := by norm_num [zpow_neg]
      linarith
    · have hz := size_class hK Xq Xk h (grp h) p j hpP (hjP j hj) hxq (hxk j hj) Qv (fun _ => -1) (fun f => (hQ f).2)
        (fun f => (hkey j hjp _ f).2) NX (fun _ => 99 / 70) N.nx0 (fun _ => by norm_num) N.nx (fun i => by norm_num) SK
        (by
          have e : ∀ i, psz (fun _ : HD 64 => (-1:ℝ)) i = 2 := fun i => by norm_num [psz]
          simp only [e]
          exact N.sk)
      have e : ∑ i, NX i * (99 / 70) = ∑ i : Fin 64, NX i * (99 / 70) := rfl
      linarith [N.sz]
  -- exD and slack
  have hexd : ∀ j ≤ p, j ≠ p → exD 1000000 (Xq h p) (Xk (grp h) j) p j = exDot 1000000 Qv (fun _ => -1) ((p.val - j.val : ℕ) : ℝ) ∧
      slk (Xq h p) (Xk (grp h) j) ≤ SK := by
    intro j hj hjp
    obtain ⟨e1, e2⟩ := exd_class (Xq h p) (Xk (grp h) j) p j hj Qv (fun _ => -1) (fun f => (hQ f).2) (fun f => (hkey j hjp _ f).2)
    refine ⟨e1, ?_⟩
    rw [e2]
    have e : ∀ i, psz (fun _ : HD 64 => (-1:ℝ)) i = 2 := fun i => by norm_num [psz]
    simp only [e]
    exact N.sk
  have hexdp : exD 1000000 (Xq h p) (Xk (grp h) p) p p = 0 ∧ slk (Xq h p) (Xk (grp h) p) = 64 * (2:ℝ) ^ (-80:ℤ) := by
    obtain ⟨e1, e2⟩ := exd_class (Xq h p) (Xk (grp h) p) p p le_rfl Qv (fun _ => 0) (fun f => (hQ f).2) (fun f => (hkeyp _ f).2)
    refine ⟨?_, ?_⟩
    · rw [e1]; unfold exDot; simp
    · rw [e2]; simp [psz]
  -- head_pick
  have hpick := head_pick hK (by norm_num) Xq Xk (K.vRows grp A a) grp (by norm_num) hTm hqa hka hva h p js hjsp hpP hxq hxk hsz
    (Ptgt - SK) (by
      obtain ⟨e1, e2⟩ := hexd js hjsp hjsne
      rw [e1, show ((p.val - js.val : ℕ) : ℝ) = (δ : ℝ) by rw [show p.val - js.val = δ by omega]]
      linarith [N.pk])
    (by
      intro j hj hne
      rw [hsq128]
      by_cases hjp : j = p
      · rw [hjp, hexdp.1, hexdp.2]
        have hm0 := N.m0
        calc 0 + 64 * (2:ℝ) ^ (-80:ℤ) + 200 * Real.sqrt 128 = 64 * (2:ℝ) ^ (-80:ℤ) + 200 * Real.sqrt 128 := by ring
          _ ≤ 64 * (2:ℝ) ^ (-80:ℤ) + 2262.76 := add_le_add le_rfl hhi
          _ ≤ Ptgt - SK := hm0
      · obtain ⟨e1, e2⟩ := hexd j hj hjp
        rw [e1]
        have hn0 : p.val - j.val ≠ 0 := by
          intro h0; apply hjp; exact Fin.ext (by have := Fin.le_def.mp hj; omega)
        have hnd : p.val - j.val ≠ δ := by
          intro h0; apply hne; exact Fin.ext (by have := Fin.le_def.mp hj; omega)
        have := N.po (p.val - j.val) (by omega) hn0 hnd
        linarith [N.mg])
    f hn
  exact hpick

/-- **every head of an M6 kit-v1 block is finite and at most 2^28 at the marker** -/
theorem head6_bd (hK : K.Ok3 eps 1000000 64 Tmax Pmax Ws Ns) (heps : eps = ((1:ℕ):ℝ) / ((1000000:ℕ):ℝ))
    (hd : Sz2 Ns 1024) (hm : Sz2 Ns 128) (hsq : Sh2 Ws (Fin 16 × HD 64) (Fin 1024)) (hsk : Sh2 Ws (Fin 8 × HD 64) (Fin 1024))
    {A : Layer 1024 16 8 64 3072} {β Kv0 : ℝ} {vq : Nat} {thr : Fin 1024 → B16}
    (hB : BlockOK Ws Ns A β (vecV vq 1024) Kv0 thr) (hβ : β ≤ 2 ^ 20) (hAn1 : ∀ c, A.n1 c = bv 16256)
    (grp : Fin 16 → Fin 8) {T : ℕ} (hTm : T ≤ Tmax)
    (x : Fin T → Fin 1024 → B16) (p : Fin T) (hxb : ∀ j c, (x j c).fin ∧ |(x j c).val| ≤ 2 ^ 20) (h : Fin 16) (f : HD 64) :
    (K.heads grp A (K.norm A.n1 x) h p f).fin ∧ |(K.heads grp A (K.norm A.n1 x) h p f).val| ≤ 2 ^ 28 := by
  have heps0 : 0 < eps := by rw [heps]; norm_num
  have hw1 : ∀ c, (A.n1 c).fin ∧ (A.n1 c).val = 1 := fun c => by rw [hAn1]; exact bv_one
  set a := K.norm A.n1 x with ha
  have hab : ∀ j c, (a j c).fin ∧ |(a j c).val| ≤ 2 * 1024 := by
    intro j c
    have h := ord_norm2 hK.toOk2 heps0 hw1 (by norm_num) hd x j (hxb j) c
    exact ⟨h.1, h.2.1⟩
  have hm2 : Sz2 Ns (2 * 64) := hm
  have hin := fun j => inner_bd2 hK.toOk2 heps0 true A (by norm_num) hd hm2 (by norm_num) hsq hsk hB.q hB.qb
    hB.k hB.kb hB.qn hB.kn a j (hab j)
  have hqa : ∀ a' j f, (K.qRows A a a' j f).fin ∧ |(K.qRows A a a' j f).val| ≤ (2:ℝ) ^ (40:ℤ) :=
    fun a' j f => ⟨((hin j).1 a' f).1, ((hin j).1 a' f).2.trans (by norm_num)⟩
  have hka : ∀ a' j f, (K.kRows A a (grp a') j f).fin ∧ |(K.kRows A a (grp a') j f).val| ≤ (2:ℝ) ^ (40:ℤ) :=
    fun a' j f => ⟨((hin j).2 (grp a') f).1, ((hin j).2 (grp a') f).2.trans (by norm_num)⟩
  have hvb' : ∀ i, ∑ c, |(A.v i c).val| ≤ 2 ^ 14 := by
    intro i
    have h1 := hB.vb i
    have h2 : (0:ℝ) ≤ ∑ c, |(A.v i c).val| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    push_cast at h1
    nlinarith
  have hvbd : ∀ a' j f, (K.vRows grp A a a' j f).fin ∧ |(K.vRows grp A a a' j f).val| ≤ 2 ^ 27 := by
    intro a' j f
    have := lin_bd2 hK.toOk2 A.v a j (grp a', f) hsk (fun c => hB.vf _ c) (fun c => (hab j c).1)
      (sum_prod_le _ _ (hvb' (grp a', f)) (fun c => (hab j c).2) (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
      (s := 24) (by
        rw [Finset.sum_add_distrib]
        have h2 : ∑ c : Fin 1024, |(a j c).val| ≤ ∑ _c : Fin 1024, (2 * 1024 : ℝ) :=
          Finset.sum_le_sum fun c _ => (hab j c).2
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
        have h1 := hvb' (grp a', f)
        have : (2:ℝ) ^ (24:ℤ) = 16777216 := by norm_num
        push_cast at h2
        linarith)
    refine ⟨this.1, this.2.trans ?_⟩
    have : (2:ℝ) ^ ((24:ℤ) - 124) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
    linarith
  have hva : ∀ a' j f, (K.vRows grp A a a' j f).fin ∧ |(K.vRows grp A a a' j f).val| ≤ (2:ℝ) ^ (100:ℤ) :=
    fun a' j f => ⟨(hvbd a' j f).1, (hvbd a' j f).2.trans (by norm_num)⟩
  have := head_bd hK (fun h j f => K.norm A.qn (fun (i : Fin 16 × Fin T) f => K.lin A.q a i.2 (i.1, f)) (h, j) f)
    (fun g j f => K.norm A.kn (fun (i : Fin 8 × Fin T) f => K.lin A.k a i.2 (i.1, f)) (g, j) f)
    (K.vRows grp A a) grp (by norm_num) hTm hqa hka hva h p f (2 ^ 27) (fun j _ => (hvbd h j f).2)
  exact ⟨this.1, this.2.trans (by norm_num)⟩

end M6att
