/-
M3.OrdKey: the keys of an ordinary row (any finite row of size at most 2^20 that passes the veto condition of the table certificate),
at any position: entry (0,63) of every key group lies in [-18300, -17600], every other entry is at most 68 in size.
The key rows (g, (0,63)) are 2^-3 times the veto, the other key rows read at most 2^-2 in total (finite checks `chkOrdK`).
-/
import M3.DesThm
import Cert.BlockSum
import Cert.BlockChk

open scoped BigOperators
open B16 NetSem

namespace NetSem2.M3

open Cert

variable {K : Kernel} {eps base : ℝ} {Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}

/-- |x_c| <= 32 rho for a row of 1024 entries -/
theorem abs_div_rho_le32 (heps : 0 < eps) (x : Fin 1024 → B16) (c : Fin 1024) : |(x c).val / rho eps x| ≤ 32 := by
  have hr := rho_pos heps x
  rw [abs_div, abs_of_pos hr, div_le_iff₀ hr]
  have h1 : (x c).val ^ 2 ≤ ∑ c', (x c').val ^ 2 := Finset.single_le_sum (fun c' _ => sq_nonneg ((x c').val)) (Finset.mem_univ c)
  have h2 := rho_sq heps x
  rw [Fintype.card_fin] at h2
  have h3 : (x c).val ^ 2 ≤ (32 * rho eps x) ^ 2 := by
    have : (∑ c', (x c').val ^ 2) ≤ 1024 * rho eps x ^ 2 := by
      rw [h2]; have : (1024:ℝ) * eps ≥ 0 := by positivity
      push_cast; linarith
    nlinarith
  exact (abs_le_of_sq_le_sq' h3 (by positivity)).2 |> fun h => abs_le.mpr ⟨(abs_le_of_sq_le_sq' h3 (by positivity)).1, h⟩

/-- the data facts about the key rows that the ordinary-key bound needs -/
def chkOrdK (rows : List RowSpec) (vq : Nat) (kn : List Nat) : Bool :=
  (List.range 8).all (fun g => match rows.find? (fun r => r.i == g * 128 + 63) with
     | none => false
     | some r => r.vexp == some (-3) && r.rest.isEmpty) &&
  (List.range 1024).all (fun c => encOk (vInt vq c) (-3)) &&
  (List.range 8).all (fun g => (List.range 128).all fun fi => fi == 63 || decide (rowBound rows vq 10 (g * 128 + fi) ≤ 2 ^ 298)) &&
  (rows.all fun r => rowChkB vq 10 r) &&
  (rows.all fun r => match r.vexp with | none => true | some k => decide (-300 ≤ k)) &&
  (List.range 128).all (fun fi => kn.getD fi 0 == 17605) &&
  decide (vSum vq 10 ≤ 200000)

theorem bv_17605 : (bv 17605).fin ∧ (bv 17605).val = 1576 := by
  refine ⟨by decide, ?_⟩
  unfold bv B16.val B16.ival B16.mag B16.ex B16.fr B16.neg
  norm_num [BitVec.toNat_ofNat]

theorem ordk_facts {rows : List RowSpec} {vq : Nat} {kn : List Nat} (hc : chkOrdK rows vq kn = true) :
    (∀ g < 8, ∀ c : Fin 1024, (bentry rows vq (g * 128 + 63) c).fin ∧
      (bentry rows vq (g * 128 + 63) c).val = (2:ℝ) ^ (-3:ℤ) * vecV vq 1024 c) ∧
    (∀ g < 8, ∀ fi < 128, fi ≠ 63 → ∑ c : Fin 1024, |(bentry rows vq (g * 128 + fi) c).val| ≤ (2:ℝ) ^ (-2:ℤ)) ∧
    (∀ i : Nat, ∀ c : Fin 1024, (bentry rows vq i c).fin) ∧
    (∀ fi < 128, kn.getD fi 0 = 17605) ∧ ∑ c : Fin 1024, |vecV vq 1024 c| ≤ 200000 := by
  simp only [chkOrdK, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨h63, henc⟩, hsum⟩, hrc⟩, hk300⟩, hkn⟩, hvs⟩ := hc
  have hK10 : 1024 ≤ 2 ^ 10 := by norm_num
  refine ⟨fun g hg c => ?_, fun g hg fi hfi hne => ?_, fun i c => ?_, fun fi hfi => ?_, ?_⟩
  · have h1 := all_range h63 g hg
    cases hf : rows.find? (fun r => r.i == g * 128 + 63) with
    | none => rw [hf] at h1; exact absurd h1 (by decide)
    | some r =>
      rw [hf] at h1
      simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h1
      obtain ⟨hv, hre⟩ := h1
      have he := all_range henc c.val c.isLt
      unfold bentry entryBits
      rw [hf]
      simp only [hv, hre]
      by_cases h0 : fld vq c.val % 32768 = 0
      · rw [if_pos h0]
        have hvi : vInt vq c.val = 0 := by unfold vInt; rw [h0]; simp
        have hvv : vecV vq 1024 c = 0 := by unfold vecV; rw [vdec_eq_vInt, hvi]; simp
        refine ⟨by rw [show restAt [] c.val = 0 from rfl, bv_zero]; decide, ?_⟩
        rw [hvv, mul_zero, show restAt [] c.val = 0 from rfl, bv_zero, NetSem2.val_zero16]
      · rw [if_neg h0]
        obtain ⟨hfin, hval⟩ := encode_val (vInt vq c.val) (-3) he
        rw [encB_eq_bv] at hfin hval
        refine ⟨hfin, ?_⟩
        rw [hval]
        unfold vecV; rw [vdec_eq_vInt]; ring
  · have h1 := all_range (all_range hsum g hg) fi hfi
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
    rcases h1 with h1 | h1
    · exact absurd h1 hne
    · have := sum_bentry_le hK10 hrc hk300 (g * 128 + fi) (d := 1024)
      refine this.trans ?_
      have h2 : (rowBound rows vq 10 (g * 128 + fi) : ℝ) ≤ 2 ^ 298 := by exact_mod_cast h1
      calc (rowBound rows vq 10 (g * 128 + fi) : ℝ) * (2:ℝ) ^ (-300:ℤ) ≤ 2 ^ 298 * (2:ℝ) ^ (-300:ℤ) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = (2:ℝ) ^ (-2:ℤ) := by
          rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]; norm_num
  · exact bentry_fin hK10 hrc i c
  · have := all_range hkn fi hfi
    simpa using this
  · have := sum_abs_vInt_le vq 10 1024 hK10
    have e : ∀ c : Fin 1024, |vecV vq 1024 c| = |(vInt vq c : ℝ)| := by intro c; unfold vecV; rw [vdec_eq_vInt]
    simp only [e]
    refine this.trans ?_
    exact_mod_cast hvs

/-- a stored sum is within 1% of the bound on its products (contract v2; `lin_bd2` allows a factor 2) -/
theorem lin_bd3 (hK : K.Ok2 eps m0 Tmax Ws Ns) {T : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] (w : ι → κ → B16) (x : Fin T → κ → B16)
    (p : Fin T) (i : ι) (hn : Sh2 Ws ι κ) (hw : ∀ j, (w i j).fin) (hx : ∀ j, (x p j).fin) {A : ℝ}
    (hA : ∑ j, |(w i j).val * (x p j).val| ≤ A) (hA2 : A ≤ 2 ^ 100) {s : ℤ} (hs : 0 ≤ s) (hs2 : s ≤ 124)
    (hsz : ∑ j, (|(w i j).val| + |(x p j).val|) ≤ (2:ℝ) ^ s) :
    (K.lin w x p i).fin ∧ |(K.lin w x p i).val| ≤ A * (1 + 1 / 100) + (2:ℝ) ^ (s - 124) := by
  have h120 : (2:ℝ) ^ (120:ℤ) = 2 ^ 120 := by norm_num
  obtain ⟨t, hr, ht⟩ := lin_err2 hK w x p i hn hw hx (hA.trans hA2) hs hsz
  refine ⟨hr.fin, ?_⟩
  have h3 : |∑ j, (w i j).val * (x p j).val| ≤ ∑ j, |(w i j).val * (x p j).val| := Finset.abs_sum_le_sum_abs _ _
  have hS : 0 ≤ ∑ j, |(w i j).val * (x p j).val| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h64 : (2:ℝ) ^ (-8:ℤ) = 1 / 256 := by norm_num [zpow_neg]
  rw [h64] at ht
  have hq0 : (0:ℝ) < (2:ℝ) ^ (s - 125) := by positivity
  have hq1 : (2:ℝ) ^ (s - 125) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  have e1 : (2:ℝ) ^ (s - 124) = 2 * (2:ℝ) ^ (s - 125) := by
    rw [show s - 124 = 1 + (s - 125) by ring, zpow_add₀ two_ne']; norm_num
  have h134 : (2:ℝ) ^ (-134:ℤ) ≤ (2:ℝ) ^ (s - 125) / 4 := by
    have : (2:ℝ) ^ (-134:ℤ) ≤ (2:ℝ) ^ (s - 127) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have e : (2:ℝ) ^ (s - 125) = 4 * (2:ℝ) ^ (s - 127) := by
      rw [show s - 125 = 2 + (s - 127) by ring, zpow_add₀ two_ne']; norm_num
    rw [e, mul_div_cancel_left₀ _ (by norm_num : (4:ℝ) ≠ 0)]; exact this
  have hA0 : 0 ≤ A := hS.trans hA
  have h4 : |t| ≤ A * (1 + 1 / 256) + (2:ℝ) ^ (s - 125) := by
    have := abs_le_of_close ht; nlinarith
  have h5 := hr.err (by rw [h120]; nlinarith)
  have h6 := abs_le_of_close h5
  rw [e1]
  clear ht h5 e1 h120 h64
  generalize (2:ℝ) ^ (s - 125) = q at *
  generalize (2:ℝ) ^ (-134:ℤ) = q' at *
  nlinarith

/-- the size of the products of a weight row with a moderate row -/
theorem sum_prod_le {κ : Type} [Fintype κ] (w a : κ → ℝ) {W X : ℝ} (hW : ∑ c, |w c| ≤ W) (ha : ∀ c, |a c| ≤ X) (hX : 0 ≤ X) :
    ∑ c, |w c * a c| ≤ W * X :=
  (sum_abs_mul_le w a ha).trans (mul_le_mul_of_nonneg_right hW hX)

set_option maxHeartbeats 2000000 in
/-- **keys of an ordinary row** -/
theorem ord_key (hK : K.Ok3 eps base 64 Tmax Pmax Ws Ns) (heps0 : 0 < eps) (heps1 : eps ≤ 1 / 10 ^ 5) (hd : Sz2 Ns 1024)
    (hm : Sz2 Ns 128) (hsk : Sh2 Ws (Fin 8 × HD 64) (Fin 1024)) {T : ℕ} (A : Layer 1024 16 8 64 3072)
    (hn1 : ∀ c, A.n1 c = bv 16256) {rows : List RowSpec} {vq : Nat} {kn : List Nat}
    (hAk : ∀ i c, A.k i c = bentry rows vq (flatQ i) c) (hAkn : ∀ f, A.kn f = bv (kn.getD (flatF f) 0))
    (hc : chkOrdK rows vq kn = true) (x : Fin T → Fin 1024 → B16) (j : Fin T)
    (hxf : ∀ c, (x j c).fin ∧ |(x j c).val| ≤ 2 ^ 20) {Kv : ℝ} (hKv : 18000 ≤ Kv)
    (hveto : ∑ c, vecV vq 1024 c * (x j c).val + (∑ c, |vecV vq 1024 c * (x j c).val|) / 100 ≤ -Kv * rho eps (x j)) (g : Fin 8) :
    (∀ f, (K.norm A.kn (fun (i : Fin 8 × Fin T) f => K.lin A.k (K.norm A.n1 x) i.2 (i.1, f)) (g, j) f).fin) ∧
    (K.norm A.kn (fun (i : Fin 8 × Fin T) f => K.lin A.k (K.norm A.n1 x) i.2 (i.1, f)) (g, j) (0, 63)).val ≤ -17600 ∧
    -18300 ≤ (K.norm A.kn (fun (i : Fin 8 × Fin T) f => K.lin A.k (K.norm A.n1 x) i.2 (i.1, f)) (g, j) (0, 63)).val ∧
    (∀ f, f ≠ (0, 63) → |(K.norm A.kn (fun (i : Fin 8 × Fin T) f => K.lin A.k (K.norm A.n1 x) i.2 (i.1, f)) (g, j) f).val| ≤ 68) := by
  obtain ⟨h63, hsml, hfin, hkn, hvs⟩ := ordk_facts hc
  set a := K.norm A.n1 x with ha_def
  set r : Fin 8 × Fin T → HD 64 → B16 := fun (i : Fin 8 × Fin T) f => K.lin A.k a i.2 (i.1, f) with hr_def
  have hw : ∀ c, (A.n1 c).fin ∧ (A.n1 c).val = 1 := fun c => by rw [hn1]; exact bv_one
  have hx56 : ∀ c, |(x j c).val| ≤ (2:ℝ) ^ (56:ℤ) := fun c => (hxf c).2.trans (by norm_num)
  have hcard : Sz2 Ns (Fintype.card (Fin 1024)) := by rw [Fintype.card_fin]; exact hd
  have hcard128 : Sz2 Ns (Fintype.card (HD 64)) := by
    have : Fintype.card (HD 64) = 128 := by simp [HD]
    rw [this]; exact hm
  have hone := fun c => norm_one2 hK.toOk2 heps0 A.n1 x j c (hw c) (fun c => (hxf c).1) hx56 hcard
  set ρ := rho eps (x j) with hρ_def
  have hρ : 0 < ρ := rho_pos heps0 (x j)
  have h134 : (2:ℝ) ^ (-134:ℤ) ≤ 1 / 2 ^ 100 := by norm_num [zpow_neg]
  have h134p : (0:ℝ) < (2:ℝ) ^ (-134:ℤ) := by positivity
  -- the normalised row
  have haerr : ∀ c, |(a j c).val - (x j c).val / ρ| ≤ |(x j c).val / ρ| / 200 + (2:ℝ) ^ (-134:ℤ) := fun c => (hone c).2.2
  have h32 : ∀ c, |(x j c).val / ρ| ≤ 32 := fun c => abs_div_rho_le32 heps0 (x j) c
  have haf : ∀ c, (a j c).fin := fun c => (hone c).1
  have hab : ∀ c, |(a j c).val| ≤ 33 := by
    intro c
    have := abs_le_of_close (haerr c)
    have := h32 c
    have := abs_nonneg ((x j c).val / ρ)
    linarith
  -- the raw key entry (0,63)
  set i63 : Fin 8 × HD 64 := (g, ((0 : Fin 2), (63 : Fin 64))) with hi63
  have hfl : flatQ i63 = g.val * 128 + 63 := by simp [hi63, flatQ]
  have hw63 : ∀ c, (A.k i63 c).fin ∧ (A.k i63 c).val = (2:ℝ) ^ (-3:ℤ) * vecV vq 1024 c := by
    intro c; rw [hAk, hfl]; exact h63 g.val g.isLt c
  have hV0 : ∑ c : Fin 1024, |vecV vq 1024 c| ≤ 200000 := hvs
  have hsum_abs : ∑ c, |(A.k i63 c).val * (a j c).val| ≤ (2:ℝ) ^ (-3:ℤ) * (200000 * 33) := by
    have : ∀ c, |(A.k i63 c).val * (a j c).val| = (2:ℝ) ^ (-3:ℤ) * (|vecV vq 1024 c| * |(a j c).val|) := by
      intro c; rw [(hw63 c).2, abs_mul, abs_mul, abs_of_pos (by positivity : (0:ℝ) < (2:ℝ) ^ (-3:ℤ))]; ring
    rw [Finset.sum_congr rfl fun c _ => this c, ← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc ∑ c, |vecV vq 1024 c| * |(a j c).val| ≤ ∑ c, |vecV vq 1024 c| * 33 :=
          Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hab c) (abs_nonneg _)
      _ = (∑ c, |vecV vq 1024 c|) * 33 := by rw [Finset.sum_mul]
      _ ≤ 200000 * 33 := mul_le_mul_of_nonneg_right hV0 (by norm_num)
  obtain ⟨t, ht, hrt⟩ := hK.lin_ok A.k a j i63 hsk (fun c => (hw63 c).1) haf (hsum_abs.trans (by norm_num))
  -- the veto inequality divided by rho
  have hveto' : ∑ c, vecV vq 1024 c * ((x j c).val / ρ) + (∑ c, |vecV vq 1024 c| * |(x j c).val / ρ|) / 100 ≤ -Kv := by
    have e1 : ∑ c, vecV vq 1024 c * ((x j c).val / ρ) = (∑ c, vecV vq 1024 c * (x j c).val) / ρ := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun c _ => by ring
    have e2 : ∑ c, |vecV vq 1024 c| * |(x j c).val / ρ| = (∑ c, |vecV vq 1024 c * (x j c).val|) / ρ := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun c _ => ?_
      rw [abs_div, abs_of_pos hρ, abs_mul]; ring
    rw [e1, e2]
    have e3 : (∑ c, vecV vq 1024 c * (x j c).val) / ρ + (∑ c, |vecV vq 1024 c * (x j c).val|) / ρ / 100 =
        ((∑ c, vecV vq 1024 c * (x j c).val) + (∑ c, |vecV vq 1024 c * (x j c).val|) / 100) / ρ := by ring
    rw [e3, div_le_iff₀ hρ]
    linarith
  obtain ⟨V1, hV1⟩ : ∃ V1 : ℝ, V1 = ∑ c, |vecV vq 1024 c| * |(x j c).val / ρ| := ⟨_, rfl⟩
  rw [← hV1] at hveto'
  have hV1n : 0 ≤ V1 := by rw [hV1]; exact Finset.sum_nonneg fun c _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hS1 : ∑ c, vecV vq 1024 c * (a j c).val ≤ -Kv - V1 / 200 + (2:ℝ) ^ (-134:ℤ) * 200000 := by
    have : ∀ c, vecV vq 1024 c * (a j c).val ≤ vecV vq 1024 c * ((x j c).val / ρ) +
        |vecV vq 1024 c| * (|(x j c).val / ρ| / 200 + (2:ℝ) ^ (-134:ℤ)) := by
      intro c
      have e : vecV vq 1024 c * (a j c).val = vecV vq 1024 c * ((x j c).val / ρ) + vecV vq 1024 c * ((a j c).val - (x j c).val / ρ) := by ring
      rw [e]
      have : vecV vq 1024 c * ((a j c).val - (x j c).val / ρ) ≤ |vecV vq 1024 c| * (|(x j c).val / ρ| / 200 + (2:ℝ) ^ (-134:ℤ)) := by
        calc _ ≤ |vecV vq 1024 c * ((a j c).val - (x j c).val / ρ)| := le_abs_self _
          _ = |vecV vq 1024 c| * |(a j c).val - (x j c).val / ρ| := abs_mul _ _
          _ ≤ _ := mul_le_mul_of_nonneg_left (haerr c) (abs_nonneg _)
      linarith
    have hs := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) => this c
    rw [Finset.sum_add_distrib] at hs
    have e3 : ∑ c, |vecV vq 1024 c| * (|(x j c).val / ρ| / 200 + (2:ℝ) ^ (-134:ℤ)) = V1 / 200 + (2:ℝ) ^ (-134:ℤ) * ∑ c, |vecV vq 1024 c| := by
      rw [hV1, Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun c _ => by ring
    rw [e3] at hs
    have : (2:ℝ) ^ (-134:ℤ) * ∑ c, |vecV vq 1024 c| ≤ (2:ℝ) ^ (-134:ℤ) * 200000 := mul_le_mul_of_nonneg_left hV0 h134p.le
    linarith
  have hS2 : ∑ c, |vecV vq 1024 c| * |(a j c).val| ≤ V1 * (201 / 200) + (2:ℝ) ^ (-134:ℤ) * 200000 := by
    have : ∀ c, |vecV vq 1024 c| * |(a j c).val| ≤ |vecV vq 1024 c| * |(x j c).val / ρ| * (201 / 200) +
        |vecV vq 1024 c| * (2:ℝ) ^ (-134:ℤ) := by
      intro c
      have h1 := abs_le_of_close (haerr c)
      have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg (vecV vq 1024 c))
      have e : |vecV vq 1024 c| * (|(x j c).val / ρ| + (|(x j c).val / ρ| / 200 + (2:ℝ) ^ (-134:ℤ))) =
          |vecV vq 1024 c| * |(x j c).val / ρ| * (201 / 200) + |vecV vq 1024 c| * (2:ℝ) ^ (-134:ℤ) := by ring
      linarith
    have hs := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) => this c
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul] at hs
    have : (∑ c, |vecV vq 1024 c|) * (2:ℝ) ^ (-134:ℤ) ≤ 200000 * (2:ℝ) ^ (-134:ℤ) := mul_le_mul_of_nonneg_right hV0 h134p.le
    linarith
  -- t is far below zero
  have hsumW : ∑ c, (|(A.k i63 c).val| + |(a j c).val|) ≤ 200000 + 1024 * 33 := by
    rw [Finset.sum_add_distrib]
    have e : ∑ c, |(A.k i63 c).val| = (2:ℝ) ^ (-3:ℤ) * ∑ c, |vecV vq 1024 c| := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_
      rw [(hw63 c).2, abs_mul, abs_of_pos (by positivity : (0:ℝ) < (2:ℝ) ^ (-3:ℤ))]
    rw [e]
    have h1 : (2:ℝ) ^ (-3:ℤ) * ∑ c, |vecV vq 1024 c| ≤ 200000 := by
      have : (2:ℝ) ^ (-3:ℤ) ≤ 1 := by norm_num [zpow_neg]
      nlinarith [Finset.sum_nonneg fun c (_ : c ∈ (Finset.univ : Finset (Fin 1024))) => abs_nonneg (vecV vq 1024 c)]
    have h2 : ∑ c : Fin 1024, |(a j c).val| ≤ ∑ _c : Fin 1024, (33:ℝ) := Finset.sum_le_sum fun c _ => hab c
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    push_cast at h2
    linarith
  have hprod_eq : ∑ c, (A.k i63 c).val * (a j c).val = (2:ℝ) ^ (-3:ℤ) * ∑ c, vecV vq 1024 c * (a j c).val := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by rw [(hw63 c).2]; ring
  have habs_eq : ∑ c, |(A.k i63 c).val * (a j c).val| = (2:ℝ) ^ (-3:ℤ) * ∑ c, |vecV vq 1024 c| * |(a j c).val| := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_
    rw [(hw63 c).2, abs_mul, abs_mul, abs_of_pos (by positivity : (0:ℝ) < (2:ℝ) ^ (-3:ℤ))]; ring
  have hterr := ht.err
  rw [hprod_eq, habs_eq] at hterr
  have ht_le : t ≤ -2249 := by
    have a1 := (abs_le.mp hterr).2
    have h8 : (2:ℝ) ^ (-8:ℤ) = 1 / 256 := by norm_num [zpow_neg]
    have h3 : (2:ℝ) ^ (-3:ℤ) = 1 / 8 := by norm_num [zpow_neg]
    have h126 : (2:ℝ) ^ (-126:ℤ) ≤ 1 / 2 ^ 100 := by norm_num [zpow_neg]
    have h126p : (0:ℝ) < (2:ℝ) ^ (-126:ℤ) := by positivity
    rw [h8, h3] at a1
    have b1 : (2:ℝ) ^ (-126:ℤ) * ∑ c, (|(A.k i63 c).val| + |(a j c).val|) ≤ (2:ℝ) ^ (-126:ℤ) * (200000 + 1024 * 33) :=
      mul_le_mul_of_nonneg_left hsumW h126p.le
    have b2 : (2:ℝ) ^ (-126:ℤ) * (200000 + 1024 * 33) ≤ 1 / 2 ^ 80 := by
      calc (2:ℝ) ^ (-126:ℤ) * (200000 + 1024 * 33) ≤ 1 / 2 ^ 100 * (200000 + 1024 * 33) := mul_le_mul_of_nonneg_right h126 (by norm_num)
        _ ≤ 1 / 2 ^ 80 := by norm_num
    have b3 : (2:ℝ) ^ (-134:ℤ) * 200000 ≤ 1 / 2 ^ 80 := by
      calc (2:ℝ) ^ (-134:ℤ) * 200000 ≤ 1 / 2 ^ 100 * 200000 := mul_le_mul_of_nonneg_right h134 (by norm_num)
        _ ≤ 1 / 2 ^ 80 := by norm_num
    linarith [hS1, hS2, hV1n, b1, b2, b3, hKv]
  -- the stored raw entry (0,63)
  have hS1a : |∑ c, vecV vq 1024 c * (a j c).val| ≤ 200000 * 33 := by
    calc |∑ c, vecV vq 1024 c * (a j c).val| ≤ ∑ c, |vecV vq 1024 c * (a j c).val| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ c, |vecV vq 1024 c| * |(a j c).val| := by simp only [abs_mul]
      _ ≤ ∑ c, |vecV vq 1024 c| * 33 := Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hab c) (abs_nonneg _)
      _ = (∑ c, |vecV vq 1024 c|) * 33 := by rw [Finset.sum_mul]
      _ ≤ 200000 * 33 := mul_le_mul_of_nonneg_right hV0 (by norm_num)
  have hS2a : ∑ c, |vecV vq 1024 c| * |(a j c).val| ≤ 200000 * 33 := by
    calc ∑ c, |vecV vq 1024 c| * |(a j c).val| ≤ ∑ c, |vecV vq 1024 c| * 33 :=
          Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hab c) (abs_nonneg _)
      _ = (∑ c, |vecV vq 1024 c|) * 33 := by rw [Finset.sum_mul]
      _ ≤ 200000 * 33 := mul_le_mul_of_nonneg_right hV0 (by norm_num)
  have htabs : |t| ≤ 2000000 := by
    have a1 := abs_le_of_close hterr
    have h8 : (2:ℝ) ^ (-8:ℤ) = 1 / 256 := by norm_num [zpow_neg]
    have h3 : (2:ℝ) ^ (-3:ℤ) = 1 / 8 := by norm_num [zpow_neg]
    have h126 : (2:ℝ) ^ (-126:ℤ) ≤ 1 / 2 ^ 100 := by norm_num [zpow_neg]
    have h126p : (0:ℝ) < (2:ℝ) ^ (-126:ℤ) := by positivity
    rw [h8, h3] at a1
    have e1 : |(1:ℝ) / 8 * ∑ c, vecV vq 1024 c * (a j c).val| ≤ 1 / 8 * (200000 * 33) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 8)]; exact mul_le_mul_of_nonneg_left hS1a (by norm_num)
    have b1 : (2:ℝ) ^ (-126:ℤ) * ∑ c, (|(A.k i63 c).val| + |(a j c).val|) ≤ 1 := by
      have b0 := mul_le_mul_of_nonneg_left hsumW h126p.le
      have b00 : (2:ℝ) ^ (-126:ℤ) * (200000 + 1024 * 33) ≤ 1 := by norm_num [zpow_neg]
      linarith
    have b2 : (1:ℝ) / 256 * (1 / 8 * ∑ c, |vecV vq 1024 c| * |(a j c).val|) ≤ 1 / 256 * (1 / 8 * (200000 * 33)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num); exact mul_le_mul_of_nonneg_left hS2a (by norm_num)
    linarith
  have hraw63 := hrt.err (htabs.trans (by norm_num))
  have hr63 : (r (g, j) (0, 63)).val ≤ -2239 ∧ |(r (g, j) (0, 63)).val| ≤ 2100000 := by
    have e : r (g, j) (0, 63) = K.lin A.k a j i63 := rfl
    rw [e]
    have ha := abs_le.mp hraw63
    have htn : t < 0 := by linarith
    rw [abs_of_neg htn] at ha
    have h134' : (2:ℝ) ^ (-134:ℤ) ≤ 1 := by norm_num [zpow_neg]
    constructor
    · linarith [ha.2]
    · have := abs_le_of_close hraw63
      linarith
  -- the other raw entries
  have hflat63 : ∀ f : HD 64, f ≠ (0, 63) → flatF f ≠ 63 := by
    intro f hf h
    apply hf
    unfold flatF at h
    have h1 := f.1.isLt; have h2 := f.2.isLt
    have hf1 : f.1.val = 0 := by omega
    have hf2 : f.2.val = 63 := by omega
    exact Prod.ext (Fin.ext hf1) (Fin.ext hf2)
  have hflat : ∀ f : HD 64, flatQ (g, f) = g.val * 128 + flatF f := by
    intro f; simp [flatQ, flatF]; ring
  have hrf : ∀ f : HD 64, f ≠ (0, 63) → (r (g, j) f).fin ∧ |(r (g, j) f).val| ≤ 8.4 := by
    intro f hf
    have hW : ∑ c, |(A.k (g, f) c).val| ≤ (2:ℝ) ^ (-2:ℤ) := by
      have hfi : flatF f < 128 := by unfold flatF; have := f.1.isLt; have := f.2.isLt; omega
      have := hsml g.val g.isLt (flatF f) hfi (hflat63 f hf)
      simp only [hAk, hflat] at this ⊢; exact this
    have hA : ∑ c, |(A.k (g, f) c).val * (a j c).val| ≤ (2:ℝ) ^ (-2:ℤ) * 33 :=
      sum_prod_le _ _ hW hab (by norm_num)
    have hsz : ∑ c, (|(A.k (g, f) c).val| + |(a j c).val|) ≤ (2:ℝ) ^ (16:ℤ) := by
      rw [Finset.sum_add_distrib]
      have h2 : ∑ c : Fin 1024, |(a j c).val| ≤ ∑ _c : Fin 1024, (33:ℝ) := Finset.sum_le_sum fun c _ => hab c
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
      have h6 : (2:ℝ) ^ (-2:ℤ) ≤ 1 := by norm_num [zpow_neg]
      have h16 : (2:ℝ) ^ (16:ℤ) = 65536 := by norm_num
      push_cast at h2
      linarith
    obtain ⟨h1, h2⟩ := lin_bd3 hK.toOk2 A.k a j (g, f) hsk (fun c => by rw [hAk]; exact hfin _ c) haf hA
      (by norm_num [zpow_neg]) (by norm_num) (by norm_num) hsz
    refine ⟨h1, h2.trans ?_⟩
    have h7 : (2:ℝ) ^ ((16:ℤ) - 124) ≤ 1 / 2 ^ 100 := by norm_num [zpow_neg]
    have h8 : (2:ℝ) ^ (-2:ℤ) = 1 / 4 := by norm_num [zpow_neg]
    rw [h8] at h2 ⊢
    linarith
  have hrfin : ∀ f, (r (g, j) f).fin := by
    intro f
    by_cases hf : f = (0, 63)
    · rw [hf]; exact hrt.fin
    · exact (hrf f hf).1
  have hrbig : ∀ f, |(r (g, j) f).val| ≤ (2:ℝ) ^ (56:ℤ) := by
    intro f
    by_cases hf : f = (0, 63)
    · rw [hf]; exact hr63.2.trans (by norm_num)
    · exact (hrf f hf).2.trans (by norm_num)
  -- the scale of the raw key row
  set ρk := rho eps (r (g, j)) with hρkdef
  have hρkp : 0 < ρk := rho_pos heps0 _
  have hρk2 := rho_sq heps0 (r (g, j))
  rw [← hρkdef] at hρk2
  rw [show (Fintype.card (HD 64) : ℝ) = 128 by norm_num [HD]] at hρk2
  set S := ∑ f, (r (g, j) f).val ^ 2 with hS
  have hSlo : (r (g, j) (0, 63)).val ^ 2 ≤ S := Finset.single_le_sum (fun f _ => sq_nonneg ((r (g, j) f).val)) (Finset.mem_univ _)
  have hShi : S ≤ (r (g, j) (0, 63)).val ^ 2 + 128 * 70.56 := by
    have hb : ∀ f, (r (g, j) f).val ^ 2 ≤ (if f = (0, 63) then (r (g, j) (0, 63)).val ^ 2 else 0) + 70.56 := by
      intro f
      by_cases hf : f = (0, 63)
      · rw [if_pos hf, hf]; linarith
      · rw [if_neg hf, zero_add]
        have h1 := pow_le_pow_left₀ (abs_nonneg _) (hrf f hf).2 2
        rw [sq_abs] at h1
        have : (8.4:ℝ) ^ 2 = 70.56 := by norm_num
        linarith
    calc S ≤ ∑ f, ((if f = (0, 63) then (r (g, j) (0, 63)).val ^ 2 else 0) + 70.56) := Finset.sum_le_sum fun f _ => hb f
      _ = (r (g, j) (0, 63)).val ^ 2 + 128 * 70.56 := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ ((0 : Fin 2), (63 : Fin 64)), if_pos (Finset.mem_univ _),
            Finset.sum_const, Finset.card_univ, show Fintype.card (HD 64) = 128 by simp [HD], nsmul_eq_mul]
          push_cast; ring
  set R63 := (r (g, j) (0, 63)).val with hR63
  have hR63sq : 2239 ^ 2 ≤ R63 ^ 2 := by
    have h1 : (2239:ℝ) ≤ -R63 := by linarith [hr63.1]
    have h2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2239) h1 2
    rw [neg_sq] at h2; exact h2
  -- the normalised entries
  have hy63lo : R63 / ρk ≤ -11.30 := by
    rw [div_le_iff₀ hρkp]
    -- R63 <= -11.30 rho_k  <=  R63^2 >= 11.30^2 rho_k^2 with both sides negative
    have h1 : (11.30 * ρk) ^ 2 ≤ R63 ^ 2 := by
      rw [mul_pow, hρk2]
      have : (eps : ℝ) * 127.69 ≤ 1 := by linarith
      have : (11.30:ℝ) ^ 2 = 127.69 := by norm_num
      rw [this]
      linarith [hShi, hR63sq]
    have h2 : 0 ≤ 11.30 * ρk := mul_nonneg (by norm_num) hρkp.le
    have h3 : 11.30 * ρk ≤ |R63| := by
      rw [← sq_abs R63] at h1
      exact (pow_le_pow_iff_left₀ h2 (abs_nonneg _) two_ne_zero).mp h1
    rw [abs_of_neg (by linarith [hr63.1] : R63 < 0)] at h3
    linarith
  have hy63hi : -11.32 ≤ R63 / ρk := by
    rw [le_div_iff₀ hρkp]
    have h1 : R63 ^ 2 ≤ (11.32 * ρk) ^ 2 := by
      rw [mul_pow, hρk2]
      have : 0 ≤ eps := heps0.le
      have : (11.32:ℝ) ^ 2 = 128.1424 := by norm_num
      rw [this]
      linarith [hSlo]
    have h2 : 0 ≤ 11.32 * ρk := mul_nonneg (by norm_num) hρkp.le
    have h3 : |R63| ≤ 11.32 * ρk := by
      rw [← sq_abs R63] at h1
      exact (pow_le_pow_iff_left₀ (abs_nonneg _) h2 two_ne_zero).mp h1
    rw [abs_of_neg (by linarith [hr63.1] : R63 < 0)] at h3
    linarith
  have hyf : ∀ f, f ≠ (0, 63) → |(r (g, j) f).val / ρk| ≤ 0.0425 := by
    intro f hf
    rw [abs_div, abs_of_pos hρkp, div_le_iff₀ hρkp]
    have h1 := (hrf f hf).2
    have h2 : (8.4:ℝ) ^ 2 ≤ (0.0425 * ρk) ^ 2 := by
      rw [mul_pow, hρk2]
      have : 0 ≤ eps := heps0.le
      have : (0.0425:ℝ) ^ 2 = 0.00180625 := by norm_num
      rw [this]
      have : (8.4:ℝ) ^ 2 = 70.56 := by norm_num
      rw [this]
      linarith [hSlo, hR63sq]
    have h3 : 0 ≤ 0.0425 * ρk := mul_nonneg (by norm_num) hρkp.le
    have h4 : (8.4:ℝ) ≤ 0.0425 * ρk := (pow_le_pow_iff_left₀ (by norm_num) h3 two_ne_zero).mp h2
    linarith
  -- the norm (without weight) and the weight 1576
  have hrms := fun f => rms_spec2 hK.toOk2 heps0 r (g, j) f hrfin hrbig hcard128
  have hknf : ∀ f, A.kn f = bv 17605 := by
    intro f
    have hfi : flatF f < 128 := by unfold flatF; have := f.1.isLt; have := f.2.isLt; omega
    rw [hAkn, hkn (flatF f) hfi]
  have hkey : ∀ f, (K.norm A.kn r (g, j) f).fin ∧ |(K.norm A.kn r (g, j) f).val - 1576 * (K.rms r (g, j) f).val| ≤
      |1576 * (K.rms r (g, j) f).val| / 256 + (2:ℝ) ^ (-134:ℤ) := by
    intro f
    obtain ⟨hf1, hf2⟩ := hrms f
    have hb : |(K.rms r (g, j) f).val| ≤ 2 ^ 20 := by
      have := abs_le_of_close hf2
      have := div_rho_le heps0 (r (g, j)) f
      rw [show (Fintype.card (HD 64) : ℝ) = 128 by norm_num [HD]] at this
      have h134' : (2:ℝ) ^ (-134:ℤ) ≤ 1 := by norm_num [zpow_neg]
      have := abs_nonneg ((r (g, j) f).val / rho eps (r (g, j)))
      linarith
    have hprod : |(A.kn f).val * (K.rms r (g, j) f).val| ≤ (2:ℝ) ^ (120:ℤ) := by
      rw [hknf f, bv_17605.2, abs_mul]
      calc |(1576:ℝ)| * |(K.rms r (g, j) f).val| ≤ 1576 * 2 ^ 20 := by
            rw [abs_of_pos (by norm_num : (0:ℝ) < 1576)]; exact mul_le_mul_of_nonneg_left hb (by norm_num)
        _ ≤ (2:ℝ) ^ (120:ℤ) := by norm_num
    have hm := hK.mul_ok (fun ic : (Fin 8 × Fin T) × HD 64 => A.kn ic.2) (fun ic => K.rms r ic.1 ic.2) ((g, j), f)
      (by rw [hknf f]; exact bv_17605.1) hf1 hprod
    have hm' : IsRound ((A.kn f).val * (K.rms r (g, j) f).val) (K.norm A.kn r (g, j) f) := hm
    rw [hknf f, bv_17605.2] at hm'
    exact ⟨hm'.fin, hm'.err (by rw [hknf f, bv_17605.2] at hprod; exact hprod)⟩
  have h134' : (2:ℝ) ^ (-134:ℤ) ≤ 1 / 2 ^ 100 := by norm_num [zpow_neg]
  refine ⟨fun f => (hkey f).1, ?_, ?_, ?_⟩
  · obtain ⟨-, hk⟩ := hkey (0, 63)
    obtain ⟨-, hs⟩ := hrms (0, 63)
    rw [← hR63, ← hρkdef] at hs
    have hs' := abs_le.mp hs
    have hk' := abs_le.mp hk
    have hyneg : R63 / ρk < 0 := by linarith
    rw [abs_of_neg hyneg] at hs'
    have hrm : (K.rms r (g, j) (0, 63)).val ≤ -11.24 := by linarith [hs'.2]
    have hrm2 : -11.38 ≤ (K.rms r (g, j) (0, 63)).val := by linarith [hs'.1]
    rw [abs_of_neg (by linarith : 1576 * (K.rms r (g, j) (0, 63)).val < 0)] at hk'
    linarith [hk'.2]
  · obtain ⟨-, hk⟩ := hkey (0, 63)
    obtain ⟨-, hs⟩ := hrms (0, 63)
    rw [← hR63, ← hρkdef] at hs
    have hs' := abs_le.mp hs
    have hk' := abs_le.mp hk
    have hyneg : R63 / ρk < 0 := by linarith
    rw [abs_of_neg hyneg] at hs'
    have hrm : (K.rms r (g, j) (0, 63)).val ≤ -11.24 := by linarith [hs'.2]
    have hrm2 : -11.38 ≤ (K.rms r (g, j) (0, 63)).val := by linarith [hs'.1]
    rw [abs_of_neg (by linarith : 1576 * (K.rms r (g, j) (0, 63)).val < 0)] at hk'
    linarith [hk'.1]
  · intro f hf
    obtain ⟨-, hk⟩ := hkey f
    obtain ⟨-, hs⟩ := hrms f
    rw [← hρkdef] at hs
    have hyb := hyf f hf
    have hrm : |(K.rms r (g, j) f).val| ≤ 0.0428 := by
      have := abs_le_of_close hs
      linarith
    have := abs_le_of_close hk
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1576)] at this
    linarith

end NetSem2.M3
