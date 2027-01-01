/-
NetSem.Write: the whole added layer at the marker.  The residual stream leaves it as anchor + sum + answer vector, all exact.
-/
import NetSem.Circuit

open scoped BigOperators
open B16

namespace NetSem

variable {K : Kernel} {eps base : ℝ} {Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ} {V d H G m F T N : ℕ}

/-- The conditions on the value rows: on the channels that they use (`sup`), the normalised embedding of every table token is known bit
for bit (`bh`), and the exact sum lies very close to a whole number `fv` of units `2^eτ`. -/
structure ValSpec (grp : Fin H → Fin G) (A : Layer d H G m F) (E : Fin V → Fin d → B16) (eps : ℝ) (eτ : ℤ) (rd : Fin N → Fin H)
    (sl : Fin N → HD m) (dom : Fin V → Prop) (fv : Fin N → Fin V → ℤ) (bh : Fin V → Fin d → B16) (sup : Fin d → Prop) : Prop where
  known : ∀ t, dom t → ∀ c, sup c → ∀ s r, |s - (E t c).val / rho eps (E t)| ≤ |(E t c).val / rho eps (E t)| / 16384 → IsRound s r →
    r.val = (bh t c).val
  vz : ∀ j c, ¬ sup c → (A.v (grp (rd j), sl j) c).val = 0
  val : ∀ j t, dom t → |∑ c, (A.v (grp (rd j), sl j) c).val * (bh t c).val - fv j t * (2:ℝ) ^ eτ| +
    (d:ℝ) / 8388608 * ∑ c, |(A.v (grp (rd j), sl j) c).val * (bh t c).val| + (2:ℝ) ^ (-90:ℤ) ≤ |fv j t * (2:ℝ) ^ eτ| / 1024
  vsz : ∀ j t, dom t → ∑ c, |(A.v (grp (rd j), sl j) c).val * (bh t c).val| ≤ 2 ^ 100
  f1 : ∀ j t, dom t → 1 ≤ fv j t ∧ fv j t ≤ 256
  eτ1 : -120 ≤ eτ
  eτ2 : eτ ≤ 90

/-- a table token contributes exactly its whole number of units -/
theorem value_read (hK : K.Ok eps base m Pmax Ws Ns) (heps : 0 < eps) {grp : Fin H → Fin G} {A : Layer d H G m F} {E : Fin V → Fin d → B16} {M : Fin V}
    {β : ℝ} (hQ : Quiet Ws Ns grp A E M eps β) {eτ : ℤ} {rd : Fin N → Fin H} {sl : Fin N → HD m} {dom : Fin V → Prop} {fv : Fin N → Fin V → ℤ}
    {bh : Fin V → Fin d → B16} {sup : Fin d → Prop} (hV : ValSpec grp A E eps eτ rd sl dom fv bh sup) (x : Fin T → Fin d → B16)
    (q : Fin T) (t : Fin V) (ht : t ≠ M) (hd : dom t) (hx : x q = E t) (j : Fin N) :
    (K.vRows grp A (K.norm A.n1 x) (rd j) q (sl j)).val = fv j t * (2:ℝ) ^ eτ := by
  have hxf : ∀ c, (x q c).fin := fun c => by rw [hx]; exact (hQ.emb t ht c).1
  have hxb : ∀ c, |(x q c).val| ≤ (2:ℝ) ^ (56:ℤ) := fun c => by
    rw [hx, h60]; exact (hQ.emb t ht c).2.2.trans (by norm_num)
  have dR : (d:ℝ) ≤ 1024 := by exact_mod_cast hQ.dsz.1
  have hN := fun c => norm_one hK heps A.n1 x q c (hQ.n1 c) hxf hxb (by rw [Fintype.card_fin]; exact hQ.dsz)
  have hprod : ∀ c, (A.v (grp (rd j), sl j) c).val * (K.norm A.n1 x q c).val = (A.v (grp (rd j), sl j) c).val * (bh t c).val := by
    intro c
    by_cases hc : sup c
    · obtain ⟨_, s, r, h1, h2, h3⟩ := hN c
      rw [hx] at h1
      rw [h3, hV.known t hd c hc s r h1 h2]
    · rw [hV.vz j c hc, zero_mul, zero_mul]
  obtain ⟨f1, f2⟩ := hV.f1 j t hd
  have h1 : ∑ c, (A.v (grp (rd j), sl j) c).val * (K.norm A.n1 x q c).val = ∑ c, (A.v (grp (rd j), sl j) c).val * (bh t c).val :=
    Finset.sum_congr rfl fun c _ => hprod c
  have h2 : ∑ c, |(A.v (grp (rd j), sl j) c).val * (K.norm A.n1 x q c).val| = ∑ c, |(A.v (grp (rd j), sl j) c).val * (bh t c).val| :=
    Finset.sum_congr rfl fun c _ => by rw [hprod c]
  exact (lin_snap hK A.v (K.norm A.n1 x) q (grp (rd j), sl j) hQ.sk (fun c => hQ.v _ c) (fun c => (hN c).1)
    (fv j t) eτ (by rw [abs_of_nonneg (by omega)]; exact f2) (by omega) hV.eτ1 hV.eτ2 h1 (by rw [h2, Fintype.card_fin]; exact hV.val j t hd)
    (by rw [h2]; exact hV.vsz j t hd)
    (hQ.vsize (grp (rd j), sl j) (K.norm A.n1 x q) (fun c => (ord_norm hK heps hQ.n1 hQ.dsz x q
      (fun c => by rw [hx]; exact ⟨(hQ.emb t ht c).1, (hQ.emb t ht c).2.2⟩) c).2.1))).2

/-- if `p` is the last position, there are `p + 1` positions -/
theorem last_card {T : ℕ} {p : Fin T} (h : ∀ j : Fin T, j ≤ p) : T ≤ p.val + 1 := by
  have h1 := p.isLt
  have := Fin.le_def.mp (h ⟨T - 1, by omega⟩)
  simp only at this; omega

/-- every head output is finite -/
theorem heads_fin (hK : K.Ok eps base m Pmax Ws Ns) (heps : 0 < eps) {grp : Fin H → Fin G} {A : Layer d H G m F} {E : Fin V → Fin d → B16} {M : Fin V}
    {β : ℝ} (hQ : Quiet Ws Ns grp A E M eps β) (a : Fin T → Fin d → B16) (p : Fin T) (hT : T ≤ 262144) (ha : ∀ j c, (a j c).fin ∧ |(a j c).val| ≤ 2 * d)
    (h : Fin H) (f : HD m) : (K.heads grp A a h p f).fin := by
  have dR : (d:ℝ) ≤ 1024 := by exact_mod_cast hQ.dsz.1
  have hin := fun j => inner_bd hK heps A hQ.dsz hQ.msz hQ.sq hQ.sk (W := 2 ^ 20) (by norm_num) le_rfl hQ.q hQ.k hQ.qn hQ.kn
    a j (fun c => ⟨(ha j c).1, (ha j c).2.trans (by norm_num; linarith)⟩)
  have hv : ∀ h j f, (K.vRows grp A a h j f).fin ∧ |(K.vRows grp A a h j f).val| ≤ 2 * β + (2:ℝ) ^ (34 - 124 : ℤ) := by
    intro h j f
    have h1 : ∑ c, |(A.v (grp h, f) c).val * (a j c).val| ≤ β :=
      (sum_abs_mul_le (fun c => (A.v (grp h, f) c).val) (fun c => (a j c).val) (fun c => (ha j c).2)).trans (hQ.vb _)
    exact lin_bd hK A.v a j (grp h, f) (fun c => hQ.v _ c) (fun c => (ha j c).1) h1
      (by have := hQ.βhi; linarith [show (2:ℝ) ^ 30 ≤ 2 ^ 100 by norm_num]) hQ.sk (s := 34) (by norm_num)
      (by norm_num) (hQ.vsize (grp h, f) (a j) (fun c => (ha j c).2))
  refine (hK.attn_bd (K.qRows A a) (fun h => K.kRows A a (grp h)) (K.vRows grp A a) (cardHD m) (by rw [cardHD]; exact hQ.msz.1) hT
    (fun a' j f => ⟨((hin j).1 a' f).1, ((hin j).1 a' f).2.trans (by rw [h40]; norm_num)⟩)
    (fun a' j f => ⟨((hin j).2 (grp a') f).1, ((hin j).2 (grp a') f).2.trans (by rw [h40]; norm_num)⟩)
    (fun a' j f => ⟨(hv a' j f).1, (hv a' j f).2.trans ?_⟩) h p f (2 * β + (2:ℝ) ^ (34 - 124 : ℤ)) (fun j _ => (hv h j f).2)).1
  have h100 : (2:ℝ) ^ (100:ℤ) = 2 ^ 100 := by norm_num
  have : ∀ q : ℝ, q ≤ 1 / 2 → 2 * β + q ≤ (2:ℝ) ^ 100 := by
    intro q hq; have := hQ.βhi; norm_num at this ⊢; linarith
  rw [h100]; exact this _ (two_zpow_small (by norm_num))

/-- **The added layer at the marker.**  After any ordinary text whose last `N` tokens are table tokens, the residual stream at the marker
leaves the added layer as: anchor `8*2^k` in channel `c0`, the sum `s` in channel `c1`, and `U s * 2^eZ` everywhere else. -/
theorem marker_write (hK : K.Ok eps base m Pmax Ws Ns) (heps : 0 < eps) (heps2 : eps ≤ 1 / 10 ^ 5) {grp : Fin H → Fin G} {A : Layer d H G m F}
    {E : Fin V → Fin d → B16} {M : Fin V} {β : ℝ} (hQ : Quiet Ws Ns grp A E M eps β) {c0 c1 : Fin d} {gn μ : ℝ} {nf Tmax : ℕ} {w : Fin d → ℝ}
    (hS : KeySpec A E M c0 eps gn μ nf w) {k eτ eR eU eZ : ℤ} {rd : Fin N → Fin H} {sl : Fin N → HD m} {act : Fin F → Prop}
    [DecidablePred act] {θ : Fin F → ℤ} {dz : Fin d → Fin F → ℤ} {U : ℤ → Fin d → ℤ} {lo hi : ℤ}
    (hC : CalcSpec A c0 c1 k eτ eR eU eZ rd sl act θ dz U lo hi)
    (hR : ∀ j : Fin N, ∃ slo shi, ReadSpec A c0 ((2:ℝ) ^ k) base gn μ nf Tmax (rd j) (j.val + 1) slo shi)
    {dom : Fin V → Prop} {fv : Fin N → Fin V → ℤ} {bh : Fin V → Fin d → B16} {sup : Fin d → Prop}
    (hV : ValSpec grp A E eps eτ rd sl dom fv bh sup)
    (x : Fin T → Fin d → B16) (ts : Fin T → Fin V) (p : Fin T) (hlast : ∀ j : Fin T, j ≤ p) (hT : p.val < Tmax) (hTm : Tmax ≤ Pmax) (hTm2 : Tmax ≤ 262144)
    (hord : ∀ j < p, x j = E (ts j) ∧ ts j ≠ M) (hbf : ∀ c, (x p c).fin) (hb0 : (x p c0).val = 8 * (2:ℝ) ^ k)
    (hbz : ∀ c, c ≠ c0 → (x p c).val = 0) (js : Fin N → Fin T) (hjs : ∀ j, (js j).val + (j.val + 1) = p.val) (hdom : ∀ j, dom (ts (js j)))
    (hs1 : lo ≤ ∑ j, fv j (ts (js j))) (hs2 : ∑ j, fv j (ts (js j)) ≤ hi) (c : Fin d) :
    (K.layer grp A x p c).fin ∧ (K.layer grp A x p c).val =
      if c = c0 then 8 * (2:ℝ) ^ k else if c = c1 then ((∑ j, fv j (ts (js j)) : ℤ) : ℝ) * (2:ℝ) ^ eτ
      else (U (∑ j, fv j (ts (js j))) c : ℝ) * (2:ℝ) ^ eZ := by
  set s := ∑ j, fv j (ts (js j)) with hs
  have dR : (d:ℝ) ≤ 1024 := by exact_mod_cast hQ.dsz.1
  have hsb : |s| ≤ 256 := by
    have := hC.lo0; have := hC.hi0; rw [abs_le]; constructor <;> omega
  have hk1 : (1:ℝ) ≤ (2:ℝ) ^ k := one_le_zpow₀ (by norm_num) hC.k0
  have hkd : (2:ℝ) ^ k ≤ d := by have := hC.dk; nlinarith
  have hk10 : k ≤ 10 := by
    have : (2:ℝ) ^ k ≤ (2:ℝ) ^ (10:ℤ) := by rw [show (2:ℝ) ^ (10:ℤ) = 1024 by norm_num]; linarith
    exact (zpow_le_zpow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp this
  -- the first norm
  obtain ⟨n1f, n10, n11, n1z⟩ := blank_norm hK heps heps2 A.n1 x p c0 c1 hC.c01 hQ.n1 hbf hQ.dsz k hC.k0 hC.dk hb0 0 0
    (by norm_num) (by norm_num) (by norm_num) (by rw [hbz c1 hC.c01.symm]; simp) (by rw [hbz c1 hC.c01.symm]; norm_num)
    (fun c h0 _ => hbz c h0)
  have n1z' : ∀ c, c ≠ c0 → (K.norm A.n1 x p c).val = 0 := by
    intro c h0
    by_cases h1 : c = c1
    · rw [h1, n11]; simp
    · exact n1z c h0 h1
  have hord' : ∀ j < p, ts j ≠ M ∧ ∀ c, (K.norm A.n1 x j c).fin ∧ |(K.norm A.n1 x j c).val| ≤ 2 * d ∧
      |(K.norm A.n1 x j c).val - (E (ts j) c).val / rho eps (E (ts j))| ≤ |(E (ts j) c).val / rho eps (E (ts j))| / 125 + (2:ℝ) ^ (-110:ℤ) := by
    intro j hj
    obtain ⟨h1, h2⟩ := hord j hj
    refine ⟨h2, fun c => ?_⟩
    have := ord_norm hK heps hQ.n1 hQ.dsz x j (fun c => by rw [h1]; exact ⟨(hQ.emb _ h2 c).1, (hQ.emb _ h2 c).2.2⟩) c
    rw [h1] at this; exact this
  have hrow : ∀ j ≤ p, ∀ c, (K.norm A.n1 x j c).fin ∧ |(K.norm A.n1 x j c).val| ≤ 2 * d := by
    intro j hj c
    rcases lt_or_eq_of_le hj with h1 | h1
    · exact ⟨((hord' j h1).2 c).1, ((hord' j h1).2 c).2.1⟩
    · rw [h1]; refine ⟨n1f c, ?_⟩
      by_cases hc : c = c0
      · rw [hc, n10, abs_of_nonneg (by linarith)]; linarith
      · rw [n1z' c hc, abs_zero]; positivity
  -- attention
  have hjp : ∀ j, js j < p := fun j => by rw [Fin.lt_def]; have := hjs j; omega
  have hread : ∀ j, (K.heads grp A (K.norm A.n1 x) (rd j) p (sl j)).val = fv j (ts (js j)) * (2:ℝ) ^ eτ := by
    intro j
    obtain ⟨slo, shi, hRj⟩ := hR j
    have h0 := value_read hK heps hQ hV x (js j) (ts (js j)) (hord _ (hjp j)).2 (hdom j) (hord _ (hjp j)).1 j
    have h1 := (pick hK heps heps2 hQ hS hRj (K.norm A.n1 x) ts p (js j) (by omega) (hjs j) hlast hT hTm hTm2 hord' hk1 hkd n1f n10 n1z' (sl j)
      (nrm_int _ eτ (by have := hC.eτ1; omega) h0)).2
    rw [h1]; exact h0
  have hat := attn_sum hK hQ hC (K.norm A.n1 x) p (fun h f => heads_fin hK heps hQ (K.norm A.n1 x) p ((last_card hlast).trans (by omega)) (fun j c => hrow j (hlast j) c) h f)
    (fun j => fv j (ts (js j))) hread (fun j => by have := (hV.f1 j _ (hdom j)).1; omega) (by have := hC.hi0; omega)
  -- first residual addition
  have h120 : (2:ℝ) ^ (120:ℤ) = 2 ^ 120 := by norm_num
  have hτs : (2:ℝ) ^ eτ ≤ 1 / 2 ^ 20 := by
    calc (2:ℝ) ^ eτ ≤ (2:ℝ) ^ (-20:ℤ) := zpow_le_zpow_right₀ (by norm_num) hC.eτ2
      _ = 1 / 2 ^ 20 := by norm_num [zpow_neg]
  have hτ0 : (0:ℝ) < (2:ℝ) ^ eτ := by positivity
  have hsR : |(s:ℝ)| ≤ 256 := by exact_mod_cast hsb
  have hsτ : |(s:ℝ) * (2:ℝ) ^ eτ| ≤ 1 / 1024 := by
    rw [abs_mul, abs_of_pos hτ0]
    calc |(s:ℝ)| * (2:ℝ) ^ eτ ≤ 256 * (1 / 2 ^ 20) := mul_le_mul hsR hτs hτ0.le (by norm_num)
      _ ≤ _ := by norm_num
  have hy : ∀ c, (K.res x (K.attnPart grp A x) p c).fin ∧ (K.res x (K.attnPart grp A x) p c).val =
      if c = c0 then 8 * (2:ℝ) ^ k else if c = c1 then (s:ℝ) * (2:ℝ) ^ eτ else 0 := by
    intro c
    obtain ⟨a1, a2⟩ := hat c
    have a2' : (K.attnPart grp A x p c).val = if c = c1 then (s:ℝ) * (2:ℝ) ^ eτ else 0 := a2
    have hadd := hK.add_ok (fun i : Fin T × Fin d => x i.1 i.2) (fun i => K.attnPart grp A x i.1 i.2) (p, c) (hbf c) a1
    simp only [a2'] at hadd
    by_cases h0 : c = c0
    · subst h0
      rw [if_neg hC.c01, add_zero] at hadd
      have := hadd (by rw [hb0, h120, abs_of_pos (by positivity)]; norm_num; linarith)
      rw [if_pos rfl]
      exact ⟨this.fin, by rw [show (K.res x (K.attnPart grp A x) p c) = _ from rfl]; rw [← hb0]; exact this.exact (hbf c) rfl⟩
    · rw [hbz c h0, zero_add] at hadd
      rw [if_neg h0]
      by_cases h1 : c = c1
      · rw [if_pos h1] at hadd ⊢
        have := hadd (by rw [h120]; exact hsτ.trans (by norm_num))
        exact ⟨this.fin, this.of_int s eτ hsb (by have := hC.eτ1; omega) (by have := hC.eτ2; omega) rfl⟩
      · rw [if_neg h1] at hadd ⊢
        have := hadd (by rw [abs_zero]; positivity)
        exact ⟨this.fin, this.zero⟩
  -- the second norm
  set y := K.res x (K.attnPart grp A x) with hydef
  have hy0 : (y p c0).val = 8 * (2:ℝ) ^ k := by rw [(hy c0).2, if_pos rfl]
  have hy1 : (y p c1).val = (s:ℝ) * (2:ℝ) ^ eτ := by rw [(hy c1).2, if_neg hC.c01.symm, if_pos rfl]
  have hyz : ∀ c, c ≠ c0 → c ≠ c1 → (y p c).val = 0 := fun c h0 h1 => by rw [(hy c).2, if_neg h0, if_neg h1]
  obtain ⟨n2f, n20, n21, n2z⟩ := blank_norm hK heps heps2 A.n2 y p c0 c1 hC.c01 hQ.n2 (fun c => (hy c).1) hQ.dsz k hC.k0 hC.dk hy0 s eτ
    hsb (by have := hC.eτ1; omega) (by have := hC.eτ2; omega) hy1 (by rw [hy1]; exact hsτ) hyz
  -- the MLP and the second residual addition
  obtain ⟨m1, m2⟩ := mlp_write hK hQ hC (K.norm A.n2 y) p s hs1 hs2 n2f n20 n21 n2z c
  have m2' : (K.mlpPart A y p c).val = (U s c : ℝ) * (2:ℝ) ^ eZ := m2
  have hadd := hK.add_ok (fun i : Fin T × Fin d => y i.1 i.2) (fun i => K.mlpPart A y i.1 i.2) (p, c) (hy c).1 m1
  simp only [m2', (hy c).2] at hadd
  by_cases h0 : c = c0
  · subst h0
    rw [hC.U0 s hs1 hs2, if_pos rfl] at hadd
    simp only [Int.cast_zero, zero_mul, add_zero] at hadd
    have := hadd (by rw [h120, abs_of_pos (by positivity)]; norm_num; linarith)
    rw [if_pos rfl]
    exact ⟨this.fin, by rw [← hy0]; exact this.exact (hy c).1 hy0.symm⟩
  · by_cases h1 : c = c1
    · subst h1
      rw [hC.U1 s hs1 hs2, if_neg h0, if_pos rfl] at hadd
      simp only [Int.cast_zero, zero_mul, add_zero] at hadd
      have := hadd (by rw [h120]; exact hsτ.trans (by norm_num))
      rw [if_neg h0, if_pos rfl]
      exact ⟨this.fin, this.of_int s eτ hsb (by have := hC.eτ1; omega) (by have := hC.eτ2; omega) rfl⟩
    · rw [if_neg h0, if_neg h1, zero_add] at hadd
      have hUb := hC.U_bd s hs1 hs2 c
      have := hadd (by
        rw [abs_mul, abs_of_pos (show (0:ℝ) < (2:ℝ) ^ eZ by positivity)]
        have e1 : |(U s c : ℝ)| ≤ 256 := by exact_mod_cast hUb
        have e2 : (2:ℝ) ^ eZ ≤ (2:ℝ) ^ (80:ℤ) := zpow_le_zpow_right₀ (by norm_num) hC.eZ2
        calc _ ≤ 256 * (2:ℝ) ^ (80:ℤ) := mul_le_mul e1 e2 (by positivity) (by norm_num)
          _ ≤ (2:ℝ) ^ (120:ℤ) := by norm_num)
      rw [if_neg h0, if_neg h1]
      exact ⟨this.fin, this.of_int (U s c) eZ hUb (by have := hC.eZ1; omega) (by have := hC.eZ2; omega) rfl⟩

end NetSem
