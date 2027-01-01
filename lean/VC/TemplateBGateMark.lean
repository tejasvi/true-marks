/-
VC.TemplateBGateMark: the class gates of the 4B read layer at a mark, from the row after the read layer's attention (the hand-over
`MarkIn`: 1 at the ten anchors, 2^o hbar at the feature columns whose source position holds an ordinary token, 0 elsewhere).
* `exists_scale16`: 16 times a bf16 number of size at most 2^100 is a bf16 number.
* `sum_restAt`, `sum_bentry`: a gate row read at a row that is 0 at every column with a veto entry is the sum over its listed
  entries.
* `zmark`: the normed row at the mark (M1, `norm_at_mark_full`): 16 at the anchors, 16 y at the feature columns, 0 elsewhere.
-/
import VC.TemplateBGateVal
import VC.TemplateBNorm

open scoped BigOperators
open B16 NetSem NetSem2

namespace VC.TB

/-! ## The hand-over at a mark -/

/-- a feature column of the read layer: the residual column it writes, the source column it copies, the exponent o of its o entry
(value 2^o), and its reading head h (the token read stands at p - (h + 1)) -/
structure FeatCol where
  col : Nat
  src : Nat
  oe : Int
  head : Nat
  deriving DecidableEq, Repr

/-- the row at a mark after the attention of the read layer -/
structure MarkIn (K : Kernel) {T : ℕ} (x y1 : Fin T → Fin 2560 → B16) (p : Fin T) (anc : List Nat) (feats : List FeatCol)
    (ordAt : Fin T → Prop) : Prop where
  anchor : ∀ c : Fin 2560, c.val ∈ anc → y1 p c = Cert.bv 16256
  feat : ∀ f ∈ feats, ∀ c : Fin 2560, c.val = f.col → ∀ js : Fin T, js.val + f.head + 1 = p.val →
    (ordAt js → ∃ hs : f.src < 2560, (y1 p c).fin ∧
      (y1 p c).val = (2:ℝ) ^ f.oe * (K.norm (fun _ => Cert.bv 16256) x js ⟨f.src, hs⟩).val ∧
      (2:ℝ) ^ (-124:ℤ) ≤ |(y1 p c).val|) ∧
    (¬ ordAt js → y1 p c = 0#16)
  rest : ∀ c : Fin 2560, c.val ∉ anc → (∀ f ∈ feats, f.col ≠ c.val) → y1 p c = 0#16

/-! ## Scaling a bf16 number by 16 -/

theorem exists_scale16 (a : B16) (hsmall : |a.val| ≤ (2:ℝ) ^ (100:ℤ)) : ∃ b : B16, b.fin ∧ b.val = 16 * a.val := by
  obtain ⟨m, k, hmk, hm, hmk2⟩ := mag_shape a
  have hiv : a.ival = (if a.neg then -(m:ℤ) else (m:ℤ)) * 2 ^ k := by
    unfold B16.ival; rw [hmk]; split_ifs <;> push_cast <;> ring
  have hval : a.val = ((if a.neg then -(m:ℤ) else (m:ℤ) : ℤ) : ℝ) * (2:ℝ) ^ ((k:ℤ) - 133) := val_int hiv
  have hk : k ≤ 248 := by
    rcases hmk2 with h128 | hk0
    · by_contra hk
      push_neg at hk
      have habs : |a.val| = (m : ℝ) * (2:ℝ) ^ ((k:ℤ) - 133) := by
        rw [hval, abs_mul, abs_of_pos (by positivity : (0:ℝ) < (2:ℝ) ^ ((k:ℤ) - 133))]
        split_ifs <;> simp
      have h1 : (2:ℝ) ^ (116:ℤ) ≤ (2:ℝ) ^ ((k:ℤ) - 133) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have h2 : (128:ℝ) ≤ (m : ℝ) := by exact_mod_cast h128
      have h3 : (2:ℝ) ^ (100:ℤ) < 128 * (2:ℝ) ^ (116:ℤ) := by norm_num
      have h4 : 128 * (2:ℝ) ^ (116:ℤ) ≤ (m : ℝ) * (2:ℝ) ^ ((k:ℤ) - 133) :=
        mul_le_mul h2 h1 (by positivity) (by positivity)
      linarith
    · omega
  have hz : |(if a.neg then -(m:ℤ) else (m:ℤ))| ≤ 256 := by
    split_ifs <;> simp <;> omega
  obtain ⟨b, hb, hbv⟩ := exists_val (if a.neg then -(m:ℤ) else (m:ℤ)) ((k:ℤ) - 129) hz (by omega) (by omega)
  refine ⟨b, hb, ?_⟩
  rw [hbv, hval]
  have e : (2:ℝ) ^ ((k:ℤ) - 129) = 16 * (2:ℝ) ^ ((k:ℤ) - 133) := by
    rw [show (k:ℤ) - 129 = 4 + ((k:ℤ) - 133) by ring, zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
    norm_num
  rw [e]
  ring

/-! ## A gate row read at a row that lives on veto-zero columns -/

theorem restAt_not_mem : ∀ (rest : List (ℕ × ℕ)) (c : ℕ), c ∉ rest.map (·.1) → Cert.restAt rest c = 0
  | [], _, _ => rfl
  | e :: es, c, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [Cert.restAt]
    rw [if_neg (fun h' => h.1 h'.symm)]
    exact restAt_not_mem es c h.2

/-- a row extended by 0 beyond its length -/
noncomputable def ext {d : ℕ} (z : Fin d → ℝ) (n : ℕ) : ℝ := if h : n < d then z ⟨n, h⟩ else 0

theorem sum_restAt {d : ℕ} (z : Fin d → ℝ) : ∀ (rest : List (ℕ × ℕ)), (rest.map (·.1)).Nodup → (∀ e ∈ rest, e.1 < d) →
    ∑ c : Fin d, (Cert.bv (Cert.restAt rest c.val)).val * z c = (rest.map fun e => (Cert.bv e.2).val * ext z e.1).sum
  | [], _, _ => by simp [Cert.restAt, Cert.bv_zero, NetSem2.val_zero16]
  | e :: es, hnd, hlt => by
    rw [List.map_cons, List.nodup_cons] at hnd
    have ih := sum_restAt z es hnd.2 (fun e' he' => hlt e' (List.mem_cons_of_mem _ he'))
    have he : e.1 < d := hlt e List.mem_cons_self
    have hsplit : ∀ c : Fin d, (Cert.bv (Cert.restAt (e :: es) c.val)).val * z c =
        (if c = ⟨e.1, he⟩ then (Cert.bv e.2).val * z c else 0) + (Cert.bv (Cert.restAt es c.val)).val * z c := by
      intro c
      simp only [Cert.restAt]
      by_cases hc : e.1 = c.val
      · have hc' : c = ⟨e.1, he⟩ := Fin.ext hc.symm
        have hnot : c.val ∉ es.map (·.1) := by rw [← hc]; exact hnd.1
        rw [if_pos hc, if_pos hc', restAt_not_mem es c.val hnot, Cert.bv_zero, NetSem2.val_zero16]
        ring
      · have hc' : c ≠ ⟨e.1, he⟩ := fun h => hc (by rw [h])
        rw [if_neg hc, if_neg hc']
        ring
    rw [Finset.sum_congr rfl (fun c _ => hsplit c), Finset.sum_add_distrib, ih]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, List.map_cons, List.sum_cons]
    unfold ext
    rw [dif_pos he]

theorem sum_bentry {d : ℕ} (rows : List Cert.RowSpec) (vq k : ℕ) (r : Cert.RowSpec)
    (hr : rows.find? (fun r => r.i == k) = some r) (z : Fin d → ℝ) (hz : ∀ c : Fin d, Cert.fld vq c.val % 32768 ≠ 0 → z c = 0) :
    ∑ c : Fin d, (Cert.bentry rows vq k c.val).val * z c = ∑ c : Fin d, (Cert.bv (Cert.restAt r.rest c.val)).val * z c := by
  apply Finset.sum_congr rfl
  intro c _
  by_cases hz0 : z c = 0
  · rw [hz0, mul_zero, mul_zero]
  · have hv : Cert.fld vq c.val % 32768 = 0 := by
      by_contra h
      exact hz0 (hz c h)
    unfold Cert.bentry Cert.entryBits
    rw [hr]
    rcases hvx : r.vexp with _ | e
    · simp [hvx]
    · simp [hvx, hv]

/-! ## The normed row at the mark -/

/-- a norm with weight one stores the rms value itself -/
theorem norm_one_val {K : Kernel} {eps : ℝ} {m0 Tmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}
    (hK : K.Ok2 eps m0 Tmax Ws Ns) {I κ : Type} [Fintype κ] (x : I → κ → B16) (i : I) (c : κ)
    (hrf : (K.rms x i c).fin) (hrv : |(K.rms x i c).val| ≤ (2:ℝ) ^ (120:ℤ)) :
    (K.norm (fun _ => Cert.bv 16256) x i c).fin ∧ (K.norm (fun _ => Cert.bv 16256) x i c).val = (K.rms x i c).val := by
  obtain ⟨h1f, h1v⟩ := Cert.bv_one
  have hm := hK.mul_ok (fun _ : I × κ => Cert.bv 16256) (fun ic => K.rms x ic.1 ic.2) (i, c) h1f hrf
    (by simp only [h1v, one_mul]; exact hrv)
  exact ⟨hm.fin, hm.exact hrf (by simp only [h1v, one_mul])⟩

theorem abs_le_pow120_of_small {v : ℝ} (h : |v| ≤ 16) : |v| ≤ (2:ℝ) ^ (120:ℤ) := by
  have : (16:ℝ) ≤ (2:ℝ) ^ (120:ℤ) := by norm_num
  linarith

/-- **the normed row at a mark** (M1 with the feature columns as the small entries): 16 at the anchors, 16 y1 at the feature
columns whose source position holds an ordinary token, 0 elsewhere -/
theorem zmark {K : Kernel} {eps base : ℝ} {Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}
    (hK : K.Ok3 eps base 64 Tmax Pmax Ws Ns) (heps : eps = 1 / 1000000) (hd : Sz2 Ns 2560)
    {T : ℕ} (x y1 : Fin T → Fin 2560 → B16) (p : Fin T) (anc : List Nat) (feats : List FeatCol) (ordAt : Fin T → Prop)
    (hin : MarkIn K x y1 p anc feats ordAt)
    (hanc : anc = [1, 3, 6, 8, 9, 10, 11, 13, 15, 17])
    (hfeat : ∀ f ∈ feats, f.col ∉ anc ∧ f.oe ≤ -45 ∧ f.head + 1 ≤ p.val)
    (hord : ∀ js, ordAt js → ∀ c, (x js c).fin ∧ |(x js c).val| ≤ (2:ℝ) ^ (56:ℤ)) :
    (∀ c : Fin 2560, c.val ∈ anc → (K.norm (fun _ => Cert.bv 16256) y1 p c).fin ∧
      (K.norm (fun _ => Cert.bv 16256) y1 p c).val = 16) ∧
    (∀ f ∈ feats, ∀ c : Fin 2560, c.val = f.col → ∀ js : Fin T, js.val + f.head + 1 = p.val →
      (ordAt js → (K.norm (fun _ => Cert.bv 16256) y1 p c).fin ∧
        (K.norm (fun _ => Cert.bv 16256) y1 p c).val = 16 * (y1 p c).val) ∧
      (¬ ordAt js → (K.norm (fun _ => Cert.bv 16256) y1 p c).fin ∧ (K.norm (fun _ => Cert.bv 16256) y1 p c).val = 0)) ∧
    (∀ c : Fin 2560, c.val ∉ anc → (∀ f ∈ feats, f.col ≠ c.val) →
      (K.norm (fun _ => Cert.bv 16256) y1 p c).fin ∧ (K.norm (fun _ => Cert.bv 16256) y1 p c).val = 0) ∧
    (∀ c : Fin 2560, (K.norm (fun _ => Cert.bv 16256) y1 p c).fin ∧ |(K.norm (fun _ => Cert.bv 16256) y1 p c).val| ≤ 16) := by
  classical
  have heps0 : 0 < eps := by rw [heps]; norm_num
  -- the anchors and the small columns
  set ancF : Finset (Fin 2560) := {⟨1, by norm_num⟩, ⟨3, by norm_num⟩, ⟨6, by norm_num⟩, ⟨8, by norm_num⟩, ⟨9, by norm_num⟩,
    ⟨10, by norm_num⟩, ⟨11, by norm_num⟩, ⟨13, by norm_num⟩, ⟨15, by norm_num⟩, ⟨17, by norm_num⟩} with hancF
  set S : Finset (Fin 2560) := Finset.univ.filter fun c =>
    ∃ f ∈ feats, f.col = c.val ∧ ∃ js : Fin T, js.val + f.head + 1 = p.val ∧ ordAt js with hSdef
  have hcard : ancF.card = 10 := by rw [hancF]; decide
  have hscale : 2560 = ancF.card * 4 ^ 4 := by rw [hcard]; norm_num
  have hmemA : ∀ c : Fin 2560, c ∈ ancF ↔ c.val ∈ anc := by
    intro c
    rw [hancF, hanc]
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, List.mem_cons, List.mem_nil_iff, or_false]
  have hmemS : ∀ c, c ∈ S ↔ ∃ f ∈ feats, f.col = c.val ∧ ∃ js : Fin T, js.val + f.head + 1 = p.val ∧ ordAt js := by
    intro c
    rw [hSdef, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
  -- the source entry of an ordinary feature is small: |y1| <= 2^-30
  have hsmall : ∀ f ∈ feats, ∀ c : Fin 2560, c.val = f.col → ∀ js : Fin T, js.val + f.head + 1 = p.val → ordAt js →
      (y1 p c).fin ∧ |(y1 p c).val| ≤ (2:ℝ) ^ (-30:ℤ) ∧ (2:ℝ) ^ (-124:ℤ) ≤ |(y1 p c).val| := by
    intro f hf c hc js hjs hjo
    obtain ⟨hs, hyf, hyv, hylo⟩ := (hin.feat f hf c hc js hjs).1 hjo
    refine ⟨hyf, ?_, hylo⟩
    have hrow := hord js hjo
    obtain ⟨-, hn⟩ := norm_ones_err hK.toOk2 heps0 x js (by rw [Fintype.card_fin]; exact hd) (fun c => (hrow c).1)
      (fun c => (hrow c).2) ⟨f.src, hs⟩
    have hq := q_le eps heps0 (x js) ⟨f.src, hs⟩
    rw [Fintype.card_fin] at hq
    push_cast at hq
    set q := (x js ⟨f.src, hs⟩).val / rho eps (x js) with hqdef
    set h := (K.norm (fun _ => Cert.bv 16256) x js ⟨f.src, hs⟩).val with hhdef
    have e7 : (2:ℝ) ^ (-7:ℤ) = 1 / 128 := by norm_num [zpow_neg]
    have e134 : (2:ℝ) ^ (-134:ℤ) ≤ 1 := by norm_num [zpow_neg]
    rw [e7] at hn
    have hh : |h| ≤ 2 * (2560 + 1) + 1 := by
      have h1 := abs_sub_abs_le_abs_sub h q
      have h2 := abs_nonneg q
      linarith
    have hpo : (2:ℝ) ^ f.oe ≤ (2:ℝ) ^ (-45:ℤ) := zpow_le_zpow_right₀ (by norm_num) (hfeat f hf).2.1
    have hp0 : (0:ℝ) < (2:ℝ) ^ f.oe := by positivity
    rw [hyv, abs_mul, abs_of_pos hp0]
    have : (2:ℝ) ^ f.oe * |h| ≤ (2:ℝ) ^ (-45:ℤ) * (2 * (2560 + 1) + 1) :=
      mul_le_mul hpo hh (abs_nonneg _) (by positivity)
    have h45 : (2:ℝ) ^ (-45:ℤ) * (2 * (2560 + 1) + 1) ≤ (2:ℝ) ^ (-30:ℤ) := by norm_num [zpow_neg]
    linarith
  -- the columns outside anchors and S hold 0
  have hzero : ∀ c, c ∉ ancF → c ∉ S → y1 p c = 0#16 := by
    intro c hcA hcS
    rw [hmemA] at hcA
    by_cases hfc : ∃ f ∈ feats, f.col = c.val
    · obtain ⟨f, hf, hfcol⟩ := hfc
      have hp : f.head + 1 ≤ p.val := (hfeat f hf).2.2
      let js : Fin T := ⟨p.val - (f.head + 1), by omega⟩
      have hjs : js.val + f.head + 1 = p.val := by simp only [js]; omega
      have hno : ¬ ordAt js := fun hjo => hcS ((hmemS c).mpr ⟨f, hf, hfcol, js, hjs, hjo⟩)
      exact (hin.feat f hf c hfcol.symm js hjs).2 hno
    · push_neg at hfc
      exact hin.rest c hcA hfc
  have hval0 : B16.fin (0#16) ∧ B16.val (0#16) = 0 := ⟨by decide, NetSem2.val_zero16⟩
  -- M1
  have hM1 := norm_at_mark_full hK heps hd y1 p ancF S 4 hscale (by norm_num) (fun _ => (0:ℤ)) (fun _ => (2:ℝ) ^ (-30:ℤ))
    (fun a ha => hin.anchor a ((hmemA a).mp ha))
    (fun a ha haS => by
      rw [hmemA] at ha
      obtain ⟨f, hf, hfcol, -⟩ := (hmemS a).mp haS
      exact (hfeat f hf).1 (hfcol ▸ ha))
    (fun c hcA hcS => by rw [hzero c hcA hcS]; exact ⟨hval0.1, by rw [hval0.2]; simp⟩)
    (fun _ => by simp) (by simp)
    (fun c hcS => by
      obtain ⟨f, hf, hfcol, js, hjs, hjo⟩ := (hmemS c).mp hcS
      obtain ⟨h1, h2, -⟩ := hsmall f hf c hfcol.symm js hjs hjo
      exact ⟨h1, h2⟩)
    (by
      calc ∑ c ∈ S, ((2:ℝ) ^ (-30:ℤ)) ^ 2 = (S.card : ℝ) * ((2:ℝ) ^ (-30:ℤ)) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 2560 * ((2:ℝ) ^ (-30:ℤ)) ^ 2 := by
            have : (S.card : ℝ) ≤ 2560 := by
              have := Finset.card_le_univ S
              rw [Fintype.card_fin] at this
              exact_mod_cast this
            exact mul_le_mul_of_nonneg_right this (by positivity)
        _ ≤ (2:ℝ) ^ (-20:ℤ) := by norm_num [zpow_neg])
  obtain ⟨hA, hO, hSc⟩ := hM1
  refine ⟨fun c hc => ?_, fun f hf c hc js hjs => ⟨fun hjo => ?_, fun hno => ?_⟩, fun c hcA hcf => ?_, fun c => ?_⟩
  · -- an anchor
    obtain ⟨h1, h2⟩ := hA c ((hmemA c).mpr hc)
    have h16 : (2:ℝ) ^ ((4:ℕ):ℤ) = 16 := by norm_num
    rw [h16] at h2
    obtain ⟨n1, n2⟩ := norm_one_val hK.toOk2 y1 p c h1 (by rw [h2]; norm_num)
    exact ⟨n1, by rw [n2, h2]⟩
  · -- a feature with an ordinary source
    have hcS : c ∈ S := (hmemS c).mpr ⟨f, hf, hc.symm, js, hjs, hjo⟩
    obtain ⟨hyf, hysm, hylo⟩ := hsmall f hf c hc js hjs hjo
    have h100 : |(y1 p c).val| ≤ (2:ℝ) ^ (100:ℤ) := by
      have : (2:ℝ) ^ (-30:ℤ) ≤ (2:ℝ) ^ (100:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      linarith
    obtain ⟨b, hb, hbv⟩ := exists_scale16 (y1 p c) h100
    have hbig : (2:ℝ) ^ (-120:ℤ) ≤ |b.val| := by
      rw [hbv, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 16)]
      have : (2:ℝ) ^ (-120:ℤ) = 16 * (2:ℝ) ^ (-124:ℤ) := by norm_num [zpow_neg]
      linarith
    have hbv' : b.val = (2:ℝ) ^ ((4:ℕ):ℤ) * (y1 p c).val := by rw [hbv]; norm_num
    obtain ⟨h1, h2⟩ := hSc c hcS b hb hbig hbv'
    have hb16 : |b.val| ≤ 16 := by
      rw [hbv, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 16)]
      have : (2:ℝ) ^ (-30:ℤ) ≤ 1 := by norm_num [zpow_neg]
      linarith
    obtain ⟨n1, n2⟩ := norm_one_val hK.toOk2 y1 p c h1 (by rw [h2]; exact abs_le_pow120_of_small hb16)
    exact ⟨n1, by rw [n2, h2, hbv]⟩
  · -- a feature with a mark at its source
    have hcA : c ∉ ancF := by rw [hmemA, hc]; exact (hfeat f hf).1
    have hcS : c ∉ S := by
      intro hcS
      obtain ⟨f', hf', hf'col, js', hjs', hjo'⟩ := (hmemS c).mp hcS
      -- the same column belongs to one feature only: the source position is the same
      have hy0 := (hin.feat f hf c hc js hjs).2 hno
      obtain ⟨-, -, -, hylo⟩ := (hin.feat f' hf' c hf'col.symm js' hjs').1 hjo'
      rw [hy0, NetSem2.val_zero16, abs_zero] at hylo
      have : (0:ℝ) < (2:ℝ) ^ (-124:ℤ) := by positivity
      linarith
    obtain ⟨h1, h2⟩ := hO c hcA hcS
    rw [show ((fun _ => (0:ℤ)) c : ℝ) = 0 by simp, zero_mul] at h2
    obtain ⟨n1, n2⟩ := norm_one_val hK.toOk2 y1 p c h1 (by rw [h2]; norm_num)
    exact ⟨n1, by rw [n2, h2]⟩
  · -- every other column
    have hcA' : c ∉ ancF := by rw [hmemA]; exact hcA
    have hcS : c ∉ S := by
      intro hcS
      obtain ⟨f, hf, hfcol, -⟩ := (hmemS c).mp hcS
      exact hcf f hf hfcol
    obtain ⟨h1, h2⟩ := hO c hcA' hcS
    rw [show ((fun _ => (0:ℤ)) c : ℝ) = 0 by simp, zero_mul] at h2
    obtain ⟨n1, n2⟩ := norm_one_val hK.toOk2 y1 p c h1 (by rw [h2]; norm_num)
    exact ⟨n1, by rw [n2, h2]⟩

  · -- the size of every entry: at most 16
    by_cases hcA : c ∈ ancF
    · obtain ⟨h1, h2⟩ := hA c hcA
      have h16 : (2:ℝ) ^ ((4:ℕ):ℤ) = 16 := by norm_num
      rw [h16] at h2
      obtain ⟨n1, n2⟩ := norm_one_val hK.toOk2 y1 p c h1 (by rw [h2]; norm_num)
      exact ⟨n1, by rw [n2, h2]; norm_num⟩
    · by_cases hcS : c ∈ S
      · obtain ⟨f, hf, hfcol, js, hjs, hjo⟩ := (hmemS c).mp hcS
        obtain ⟨hyf, hysm, hylo⟩ := hsmall f hf c hfcol.symm js hjs hjo
        have h100 : |(y1 p c).val| ≤ (2:ℝ) ^ (100:ℤ) := by
          have : (2:ℝ) ^ (-30:ℤ) ≤ (2:ℝ) ^ (100:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
          linarith
        obtain ⟨b, hb, hbv⟩ := exists_scale16 (y1 p c) h100
        have hbig : (2:ℝ) ^ (-120:ℤ) ≤ |b.val| := by
          rw [hbv, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 16)]
          have : (2:ℝ) ^ (-120:ℤ) = 16 * (2:ℝ) ^ (-124:ℤ) := by norm_num [zpow_neg]
          linarith
        have hbv' : b.val = (2:ℝ) ^ ((4:ℕ):ℤ) * (y1 p c).val := by rw [hbv]; norm_num
        obtain ⟨h1, h2⟩ := hSc c hcS b hb hbig hbv'
        have hb16 : |b.val| ≤ 16 := by
          rw [hbv, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 16)]
          have : (2:ℝ) ^ (-30:ℤ) ≤ 1 := by norm_num [zpow_neg]
          linarith
        obtain ⟨n1, n2⟩ := norm_one_val hK.toOk2 y1 p c h1 (by rw [h2]; exact abs_le_pow120_of_small hb16)
        exact ⟨n1, by rw [n2, h2]; exact hb16⟩
      · obtain ⟨h1, h2⟩ := hO c hcA hcS
        rw [show ((fun _ => (0:ℤ)) c : ℝ) = 0 by simp, zero_mul] at h2
        obtain ⟨n1, n2⟩ := norm_one_val hK.toOk2 y1 p c h1 (by rw [h2]; norm_num)
        exact ⟨n1, by rw [n2, h2]; norm_num⟩

/-! ## Sums over the listed entries, for any function that keeps 0 -/

theorem sum_restAt_phi {d : ℕ} (φ : ℝ → ℝ) (hφ : φ 0 = 0) (z : Fin d → ℝ) : ∀ (rest : List (ℕ × ℕ)),
    (rest.map (·.1)).Nodup → (∀ e ∈ rest, e.1 < d) →
    ∑ c : Fin d, φ ((Cert.bv (Cert.restAt rest c.val)).val * z c) = (rest.map fun e => φ ((Cert.bv e.2).val * ext z e.1)).sum
  | [], _, _ => by simp [Cert.restAt, Cert.bv_zero, NetSem2.val_zero16, hφ]
  | e :: es, hnd, hlt => by
    rw [List.map_cons, List.nodup_cons] at hnd
    have ih := sum_restAt_phi φ hφ z es hnd.2 (fun e' he' => hlt e' (List.mem_cons_of_mem _ he'))
    have he : e.1 < d := hlt e List.mem_cons_self
    have hsplit : ∀ c : Fin d, φ ((Cert.bv (Cert.restAt (e :: es) c.val)).val * z c) =
        (if c = ⟨e.1, he⟩ then φ ((Cert.bv e.2).val * z c) else 0) + φ ((Cert.bv (Cert.restAt es c.val)).val * z c) := by
      intro c
      simp only [Cert.restAt]
      by_cases hc : e.1 = c.val
      · have hc' : c = ⟨e.1, he⟩ := Fin.ext hc.symm
        have hnot : c.val ∉ es.map (·.1) := by rw [← hc]; exact hnd.1
        rw [if_pos hc, if_pos hc', restAt_not_mem es c.val hnot, Cert.bv_zero, NetSem2.val_zero16, zero_mul, hφ]
        ring
      · have hc' : c ≠ ⟨e.1, he⟩ := fun h => hc (by rw [h])
        rw [if_neg hc, if_neg hc']
        ring
    rw [Finset.sum_congr rfl (fun c _ => hsplit c), Finset.sum_add_distrib, ih]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, List.map_cons, List.sum_cons]
    unfold ext
    rw [dif_pos he]

theorem sum_bentry_phi {d : ℕ} (φ : ℝ → ℝ) (hφ : φ 0 = 0) (rows : List Cert.RowSpec) (vq k : ℕ) (r : Cert.RowSpec)
    (hr : rows.find? (fun r => r.i == k) = some r) (z : Fin d → ℝ) (hz : ∀ c : Fin d, Cert.fld vq c.val % 32768 ≠ 0 → z c = 0) :
    ∑ c : Fin d, φ ((Cert.bentry rows vq k c.val).val * z c) = ∑ c : Fin d, φ ((Cert.bv (Cert.restAt r.rest c.val)).val * z c) := by
  apply Finset.sum_congr rfl
  intro c _
  by_cases hz0 : z c = 0
  · rw [hz0, mul_zero, mul_zero]
  · have hv : Cert.fld vq c.val % 32768 = 0 := by
      by_contra h
      exact hz0 (hz c h)
    unfold Cert.bentry Cert.entryBits
    rw [hr]
    rcases hvx : r.vexp with _ | e
    · simp [hvx]
    · simp [hvx, hv]

/-! ## The value of a bit pattern -/

theorem bv_eq_rowE (b : ℕ) : Cert.bv b = Cert.rowE (b % 65536) 1 ⟨0, by norm_num⟩ := by
  unfold Cert.bv Cert.rowE Cert.fld
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ofNat, Nat.mod_mod]

theorem val_bv (b : ℕ) : (Cert.bv b).val = (fval (b % 65536) : ℝ) * (2:ℝ) ^ (-133:ℤ) := by
  rw [bv_eq_rowE, val_rowE]
  unfold colv Cert.fld
  simp [Nat.mod_mod]

/-! ## The whole-number checks of a class unit -/

/-- the entry b of a feature column with exponent o carries the term x: val(b) 16 2^o = Lam_x -/
def termBits (oe : ℤ) (x : GTerm) (b : ℕ) : Bool :=
  Nat.beq ((b % 65536) / 32768) (cond x.jneg 1 0) && Nat.beq (Cert.magOf (b % 65536)) (x.jabs * 2 ^ (x.sh + (129 - oe).toNat))

theorem termBits_sound (oe : ℤ) (x : GTerm) (b : ℕ) (hoe : oe ≤ 129) (h : termBits oe x b = true) :
    (Cert.bv b).val * (16 * (2:ℝ) ^ oe) = (tw x : ℝ) := by
  unfold termBits at h
  simp only [Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨hs, hm⟩ := h
  rw [val_bv]
  unfold fval tw
  have hpow : (2:ℝ) ^ (-133:ℤ) * (16 * (2:ℝ) ^ oe) * (2:ℝ) ^ ((x.sh + (129 - oe).toNat : ℕ) : ℤ) = (2:ℝ) ^ (x.sh : ℤ) := by
    rw [show (16:ℝ) = (2:ℝ) ^ (4:ℤ) by norm_num, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),
      ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
    congr 1
    push_cast
    rw [Int.toNat_of_nonneg (by omega)]
    ring
  cases hj : x.jneg
  · rw [hj] at hs
    simp only [cond_false] at hs
    rw [if_neg (by omega), hm]
    push_cast
    rw [show ((x.jabs : ℝ) * 2 ^ (x.sh + (129 - oe).toNat)) * (2:ℝ) ^ (-133:ℤ) * (16 * (2:ℝ) ^ oe) =
      (x.jabs : ℝ) * ((2:ℝ) ^ (-133:ℤ) * (16 * (2:ℝ) ^ oe) * (2:ℝ) ^ ((x.sh + (129 - oe).toNat : ℕ) : ℤ)) by
        rw [zpow_natCast]; ring, hpow]
    simp [zpow_natCast]
  · rw [hj] at hs
    simp only [cond_true] at hs
    rw [if_pos hs, hm]
    push_cast
    rw [show -((x.jabs : ℝ) * 2 ^ (x.sh + (129 - oe).toNat)) * (2:ℝ) ^ (-133:ℤ) * (16 * (2:ℝ) ^ oe) =
      -((x.jabs : ℝ) * ((2:ℝ) ^ (-133:ℤ) * (16 * (2:ℝ) ^ oe) * (2:ℝ) ^ ((x.sh + (129 - oe).toNat : ℕ) : ℤ))) by
        rw [zpow_natCast]; ring, hpow]
    simp [zpow_natCast]

/-- the class data at the anchors: with A0 = Σ 16 val(a) and A1 = Σ 16 |val(a)|, A0 + A1 / 256 + Bs / 2^40 <= -128 - 2^-40,
checked in whole numbers: 257 pos + (Bs + 1) 2^97 + 2^144 <= 255 neg (pos, neg: the sizes of the positive and negative anchor parts,
units of 2^-133) -/
def hdataChk (g : GSpec) (anch : List (ℕ × ℕ)) : Bool :=
  Nat.ble (257 * (anch.map fun e => if (e.2 % 65536) / 32768 = 1 then 0 else Cert.magOf (e.2 % 65536)).sum +
      (g.bs + 1) * 2 ^ 97 + 2 ^ 144)
    (255 * (anch.map fun e => if (e.2 % 65536) / 32768 = 1 then Cert.magOf (e.2 % 65536) else 0).sum)

theorem anch_sums : ∀ anch : List (ℕ × ℕ),
    (anch.map fun e => (Cert.bv e.2).val * 16).sum =
      (((anch.map fun e => if (e.2 % 65536) / 32768 = 1 then 0 else Cert.magOf (e.2 % 65536)).sum : ℕ) -
        ((anch.map fun e => if (e.2 % 65536) / 32768 = 1 then Cert.magOf (e.2 % 65536) else 0).sum : ℕ) : ℝ) *
        (16 * (2:ℝ) ^ (-133:ℤ)) ∧
    (anch.map fun e => |(Cert.bv e.2).val * 16|).sum =
      (((anch.map fun e => if (e.2 % 65536) / 32768 = 1 then 0 else Cert.magOf (e.2 % 65536)).sum : ℕ) +
        ((anch.map fun e => if (e.2 % 65536) / 32768 = 1 then Cert.magOf (e.2 % 65536) else 0).sum : ℕ) : ℝ) *
        (16 * (2:ℝ) ^ (-133:ℤ))
  | [] => by simp
  | e :: es => by
    obtain ⟨ih1, ih2⟩ := anch_sums es
    simp only [List.map_cons, List.sum_cons]
    rw [ih1, ih2, val_bv]
    unfold fval
    have hp : (0:ℝ) < (2:ℝ) ^ (-133:ℤ) := by positivity
    by_cases hs : (e.2 % 65536) / 32768 = 1
    · simp only [hs, if_true]
      push_cast
      constructor
      · ring
      · rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by positivity : (0:ℝ) ≤ (Cert.magOf (e.2 % 65536) : ℝ)),
          abs_of_pos hp, abs_of_pos (by norm_num : (0:ℝ) < 16)]
        ring
    · simp only [hs, if_false]
      push_cast
      constructor
      · ring
      · rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (Cert.magOf (e.2 % 65536) : ℝ)),
          abs_of_pos hp, abs_of_pos (by norm_num : (0:ℝ) < 16)]
        ring

theorem hdata_sound (g : GSpec) (anch : List (ℕ × ℕ)) (h : hdataChk g anch = true) :
    (anch.map fun e => (Cert.bv e.2).val * 16).sum + (anch.map fun e => |(Cert.bv e.2).val * 16|).sum / 256 +
      (g.bs : ℝ) / 2 ^ 40 ≤ -128 - 1 / 2 ^ 40 := by
  obtain ⟨h1, h2⟩ := anch_sums anch
  rw [h1, h2]
  unfold hdataChk at h
  rw [Nat.ble_eq] at h
  set pos := (anch.map fun e => if (e.2 % 65536) / 32768 = 1 then 0 else Cert.magOf (e.2 % 65536)).sum
  set neg := (anch.map fun e => if (e.2 % 65536) / 32768 = 1 then Cert.magOf (e.2 % 65536) else 0).sum
  have hR : (257 * (pos : ℝ) + ((g.bs : ℝ) + 1) * 2 ^ 97 + 2 ^ 144) ≤ 255 * (neg : ℝ) := by exact_mod_cast h
  have e133 : (2:ℝ) ^ (-133:ℤ) = 1 / 2 ^ 133 := by norm_num [zpow_neg]
  rw [e133]
  have h137 : (0:ℝ) < 2 ^ 137 := by positivity
  rw [← sub_nonneg]
  have key : (-128 - 1 / 2 ^ 40) - (((pos : ℝ) - neg) * (16 * (1 / 2 ^ 133)) + ((pos : ℝ) + neg) * (16 * (1 / 2 ^ 133)) / 256 +
      (g.bs : ℝ) / 2 ^ 40) = (255 * (neg : ℝ) - (257 * (pos : ℝ) + ((g.bs : ℝ) + 1) * 2 ^ 97 + 2 ^ 144)) / 2 ^ 137 := by
    field_simp
    ring
  rw [key]
  exact div_nonneg (by linarith) h137.le

/-- the sizes of the terms of a class gate add up to at most 2^30 -/
def htwChk (g : GSpec) : Bool := Nat.ble (g.terms.map fun x => x.jabs * 2 ^ x.sh).sum (2 ^ 30)

theorem htw_sound (g : GSpec) (h : htwChk g = true) : (g.terms.map fun x => |(tw x : ℝ)|).sum ≤ 2 ^ 30 := by
  unfold htwChk at h
  rw [Nat.ble_eq] at h
  have e : ∀ L : List GTerm, (L.map fun x => |(tw x : ℝ)|).sum = (((L.map fun x => x.jabs * 2 ^ x.sh).sum : ℕ) : ℝ) := by
    intro L
    induction L with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih]
      unfold tw
      push_cast
      split_ifs <;> simp [abs_mul, abs_neg]
  rw [e]
  exact_mod_cast h

/-- a sum over the feature entries, paired with the terms in order -/
theorem sum_zip {α β : Type} (F : β → ℝ) (G : α → ℝ) : ∀ (terms : List α) (feat : List β), feat.length = terms.length →
    (∀ q ∈ terms.zip feat, F q.2 = G q.1) → (feat.map F).sum = (terms.map G).sum
  | [], [], _, _ => by simp
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | x :: xs, e :: es, hlen, h => by
    simp only [List.map_cons, List.sum_cons]
    have h1 := h (x, e) (by simp)
    have h2 := sum_zip F G xs es (by simpa using hlen) (fun q hq => h q (by simp [hq]))
    rw [h1, h2]

/-! ## A class unit of the read layer -/

/-- one class unit of the read layer: its row k of the gate matrix, the reading head of its place, its anchor entries (column, bits)
and, for every term of its class gate in order, the feature column and the bits of its entry -/
structure UnitG where
  k : Nat
  head : Nat
  anch : List (Nat × Nat)
  feat : List (Nat × Nat)

/-- **the check of a class unit against the gate matrix** and the class gate g of its column set `cols`: the row's listed entries are
the anchor entries and the feature entries (in any order, distinct columns below 2560); every feature entry carries its term
(val(b) 16 2^o = Lam) at the feature column of the unit's head that copies the term's source column; the class data at the
anchors and the size of the terms -/
def unitChk (rows : List Cert.RowSpec) (anc : List Nat) (feats : List FeatCol) (cols : List Nat) (g : GSpec) (u : UnitG) : Bool :=
  match rows.find? (fun r => r.i == u.k) with
  | none => false
  | some r =>
    r.rest.isPerm (u.anch ++ u.feat) && decide ((r.rest.map (·.1)).Nodup) && r.rest.all (fun e => decide (e.1 < 2560)) &&
    u.anch.all (fun e => anc.contains e.1) && u.feat.length == g.terms.length &&
    (g.terms.zip u.feat).all (fun q => feats.any fun f => f.col == q.2.1 && f.head == u.head && f.src == cols.getD q.1.idx 0 &&
      decide (f.oe ≤ 129) && termBits f.oe q.1 q.2.2) &&
    hdataChk g u.anch && htwChk g

theorem unitChk_sound {rows : List Cert.RowSpec} {anc : List Nat} {feats : List FeatCol} {cols : List Nat} {g : GSpec}
    {u : UnitG} (h : unitChk rows anc feats cols g u = true) :
    ∃ r, rows.find? (fun r => r.i == u.k) = some r ∧ r.rest.Perm (u.anch ++ u.feat) ∧ (r.rest.map (·.1)).Nodup ∧
      (∀ e ∈ r.rest, e.1 < 2560) ∧ (∀ e ∈ u.anch, e.1 ∈ anc) ∧ u.feat.length = g.terms.length ∧
      (∀ q ∈ g.terms.zip u.feat, ∃ f ∈ feats, f.col = q.2.1 ∧ f.head = u.head ∧ f.src = cols.getD q.1.idx 0 ∧ f.oe ≤ 129 ∧
        termBits f.oe q.1 q.2.2 = true) ∧
      hdataChk g u.anch = true ∧ htwChk g = true := by
  unfold unitChk at h
  cases hf : rows.find? (fun r => r.i == u.k) with
  | none => rw [hf] at h; exact absurd h (by simp)
  | some r =>
    rw [hf] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true, beq_iff_eq, List.contains_iff_mem,
      List.isPerm_iff] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨hp, hnd⟩, hlt⟩, hanc⟩, hlen⟩, hfe⟩, hd⟩, ht⟩ := h
    refine ⟨r, rfl, hp, hnd, hlt, fun e he => ?_, hlen, fun q hq => ?_, hd, ht⟩
    · have := hanc e he
      simpa using this
    · obtain ⟨f, hf, h1⟩ := hfe q hq
      exact ⟨f, hf, by simpa [and_assoc] using h1⟩

/-! ## The stored gate of a class unit at a mark is at most -128 -/

/-- the gate sum of a checked class unit at a row z that lives on veto-zero columns: the anchor part plus Σ Lam hb -/
theorem gate_sums {rows : List Cert.RowSpec} {anc : List Nat} {feats : List FeatCol} {cols : List Nat} {g : GSpec} {u : UnitG}
    (hchk : unitChk rows anc feats cols g u = true) (vq : ℕ) (z : Fin 2560 → ℝ)
    (hz0 : ∀ c : Fin 2560, Cert.fld vq c.val % 32768 ≠ 0 → z c = 0)
    (hzA : ∀ e ∈ u.anch, ext z e.1 = 16) (hb : GTerm → ℝ)
    (hzF : ∀ q ∈ g.terms.zip u.feat, ∀ f ∈ feats, f.col = q.2.1 → f.head = u.head → f.src = cols.getD q.1.idx 0 →
      ext z q.2.1 = 16 * (2:ℝ) ^ f.oe * hb q.1) :
    ∑ c : Fin 2560, (Cert.bentry rows vq u.k c.val).val * z c =
        (u.anch.map fun e => (Cert.bv e.2).val * 16).sum + (g.terms.map fun x => (tw x : ℝ) * hb x).sum ∧
    ∑ c : Fin 2560, |(Cert.bentry rows vq u.k c.val).val * z c| =
        (u.anch.map fun e => |(Cert.bv e.2).val * 16|).sum + (g.terms.map fun x => |(tw x : ℝ) * hb x|).sum := by
  obtain ⟨r, hr, hperm, hnd, hlt, -, hlen, hfe, -, -⟩ := unitChk_sound hchk
  have hfeat_prod : ∀ q ∈ g.terms.zip u.feat, (Cert.bv q.2.2).val * ext z q.2.1 = (tw q.1 : ℝ) * hb q.1 := by
    intro q hq
    obtain ⟨f, hf, h1, h2, h3, h4, h5⟩ := hfe q hq
    rw [hzF q hq f hf h1 h2 h3]
    have := termBits_sound f.oe q.1 q.2.2 h4 h5
    rw [← this]
    ring
  have key : ∀ φ : ℝ → ℝ, φ 0 = 0 →
      ∑ c : Fin 2560, φ ((Cert.bentry rows vq u.k c.val).val * z c) =
        (u.anch.map fun e => φ ((Cert.bv e.2).val * 16)).sum + (g.terms.map fun x => φ ((tw x : ℝ) * hb x)).sum := by
    intro φ hφ
    have hA : (u.anch.map fun e => φ ((Cert.bv e.2).val * ext z e.1)) = (u.anch.map fun e => φ ((Cert.bv e.2).val * 16)) := by
      apply List.map_congr_left
      intro e he
      rw [hzA e he]
    have hfz : ∀ q ∈ g.terms.zip u.feat, (fun e : ℕ × ℕ => φ ((Cert.bv e.2).val * ext z e.1)) q.2 =
        (fun xx : GTerm => φ ((tw xx : ℝ) * hb xx)) q.1 := by
      intro q hq
      show φ ((Cert.bv q.2.2).val * ext z q.2.1) = φ ((tw q.1 : ℝ) * hb q.1)
      rw [hfeat_prod q hq]
    have hF : (u.feat.map fun e : ℕ × ℕ => φ ((Cert.bv e.2).val * ext z e.1)).sum =
        (g.terms.map fun xx : GTerm => φ ((tw xx : ℝ) * hb xx)).sum :=
      sum_zip (α := GTerm) (β := ℕ × ℕ) (fun e : ℕ × ℕ => φ ((Cert.bv e.2).val * ext z e.1))
        (fun xx : GTerm => φ ((tw xx : ℝ) * hb xx)) g.terms u.feat hlen hfz
    have hP : (r.rest.map fun e : ℕ × ℕ => φ ((Cert.bv e.2).val * ext z e.1)).sum =
        ((u.anch ++ u.feat).map fun e : ℕ × ℕ => φ ((Cert.bv e.2).val * ext z e.1)).sum :=
      (hperm.map (fun e : ℕ × ℕ => φ ((Cert.bv e.2).val * ext z e.1))).sum_eq
    rw [sum_bentry_phi φ hφ rows vq u.k r hr z hz0, sum_restAt_phi φ hφ z r.rest hnd hlt, hP, List.map_append,
      List.sum_append, hA, hF]
  exact ⟨key id rfl, key (fun v => |v|) abs_zero⟩

theorem sum_tw_div (L : List GTerm) (c : GTerm → ℝ) (ρ : ℝ) :
    (L.map fun x => (tw x : ℝ) * (c x / ρ)).sum = (L.map fun x => (tw x : ℝ) * c x).sum / ρ ∧
    (L.map fun x => |(tw x : ℝ) * (c x / ρ)|).sum = (L.map fun x => |(tw x : ℝ) * c x|).sum / |ρ| := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih.1, ih.2, abs_mul, abs_mul, abs_div]
    constructor <;> ring

theorem sum_tw_zero (L : List GTerm) :
    (L.map fun xx => (tw xx : ℝ) * 0).sum = 0 ∧ (L.map fun xx => |(tw xx : ℝ) * 0|).sum = 0 := by
  induction L with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, mul_zero, abs_zero, zero_add] at ih ⊢
    exact ih

/-- a feature of the list of one head is a feature of the whole list -/
theorem mem_flatten_getD {α : Type} (Ls : List (List α)) (h : ℕ) (f : α) (hf : f ∈ Ls.getD h []) : f ∈ Ls.flatten := by
  by_cases hh : h < Ls.length
  · rw [List.getD_eq_getElem _ _ hh] at hf
    exact List.mem_flatten.mpr ⟨_, List.getElem_mem hh, hf⟩
  · rw [List.getD_eq_default _ _ (by omega)] at hf
    simp at hf

/-- every term of a class gate is paired with a feature entry -/
theorem mem_zip_of_mem {α β : Type} : ∀ (terms : List α) (feat : List β), feat.length = terms.length →
    ∀ x ∈ terms, ∃ e, (x, e) ∈ terms.zip feat
  | [], _, _, x, hx => absurd hx (by simp)
  | _ :: _, [], h, _, _ => by simp at h
  | t :: ts, e :: es, hlen, x, hx => by
    rcases List.mem_cons.mp hx with h | h
    · exact ⟨e, by rw [h]; simp⟩
    · obtain ⟨e', he'⟩ := mem_zip_of_mem ts es (by simpa using hlen) x h
      exact ⟨e', by simp [he']⟩

/-- **the stored gate of a class unit of the read layer at a mark is at most -128** when the token at the unit's place is another
ordinary token (whose row P meets the gate check of the class) or a mark: the hand-over at the mark, the check of the unit's row of
the gate matrix, the veto 0 at the anchors and the feature columns, and the size of the gate row (from the block check) -/
theorem gate_mark_neg {K : Kernel} {eps base : ℝ} {Tmax Pmax F : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}
    (hK : K.Ok3 eps base 64 Tmax Pmax Ws Ns) (heps : eps = 1 / 1000000) (hd : Sz2 Ns 2560)
    (hsh : Sh2 Ws (Fin F) (Fin 2560))
    {T : ℕ} (x y1 : Fin T → Fin 2560 → B16) (p : Fin T) (anc : List Nat) (feats : List FeatCol) (ordAt : Fin T → Prop)
    (hin : MarkIn K x y1 p anc feats ordAt)
    (hanc : anc = [1, 3, 6, 8, 9, 10, 11, 13, 15, 17])
    (hfeat : ∀ f ∈ feats, f.col ∉ anc ∧ f.oe ≤ -45 ∧ f.head + 1 ≤ p.val)
    (hord : ∀ js, ordAt js → ∀ c, (x js c).fin ∧ |(x js c).val| ≤ (2:ℝ) ^ (56:ℤ))
    (vq : ℕ) (hvA : ∀ a ∈ anc, Cert.fld vq a % 32768 = 0) (hvF : ∀ f ∈ feats, Cert.fld vq f.col % 32768 = 0)
    (rows : List Cert.RowSpec) (u : UnitG) (hk : u.k < F) (cols : List Nat) (g : GSpec)
    (featsU : List FeatCol) (hsubU : ∀ f ∈ featsU, f ∈ feats) (hchk : unitChk rows anc featsU cols g u = true)
    (hwfin : ∀ c : Fin 2560, (Cert.bentry rows vq u.k c.val).fin)
    (hw : ∑ c : Fin 2560, |(Cert.bentry rows vq u.k c.val).val| ≤ (2:ℝ) ^ (83:ℤ))
    (js : Fin T) (hjs : js.val + u.head + 1 = p.val)
    (hcase : (ordAt js ∧ ∃ P : ℕ, (∀ c, x js c = Cert.rowE P 2560 c) ∧
        gsum P cols g / rho eps (Cert.rowE P 2560) ≤ (g.bs : ℝ) / 2 ^ 40) ∨ ¬ ordAt js) :
    (K.lin (fun (j : Fin F) (c : Fin 2560) => Cert.bentry rows vq j.val c.val) (K.norm (fun _ => Cert.bv 16256) y1) p
      ⟨u.k, hk⟩).fin ∧
    (K.lin (fun (j : Fin F) (c : Fin 2560) => Cert.bentry rows vq j.val c.val) (K.norm (fun _ => Cert.bv 16256) y1) p
      ⟨u.k, hk⟩).val ≤ -128 := by
  classical
  have heps0 : 0 < eps := by rw [heps]; norm_num
  obtain ⟨hzA, hzF, hzO, hzB⟩ := zmark hK heps hd x y1 p anc feats ordAt hin hanc hfeat hord
  set z := K.norm (fun _ => Cert.bv 16256) y1 with hzdef
  set w : Fin F → Fin 2560 → B16 := fun j c => Cert.bentry rows vq j.val c.val with hwdef
  -- LinVal8
  have hprod : ∑ c, |(w ⟨u.k, hk⟩ c).val * (z p c).val| ≤ (2:ℝ) ^ (120:ℤ) := by
    calc ∑ c, |(w ⟨u.k, hk⟩ c).val * (z p c).val| ≤ ∑ c, |(w ⟨u.k, hk⟩ c).val| * 16 := by
          apply Finset.sum_le_sum
          intro c _
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hzB c).2 (abs_nonneg _)
      _ = (∑ c, |(w ⟨u.k, hk⟩ c).val|) * 16 := by rw [Finset.sum_mul]
      _ ≤ (2:ℝ) ^ (83:ℤ) * 16 := mul_le_mul_of_nonneg_right hw (by norm_num)
      _ ≤ (2:ℝ) ^ (120:ℤ) := by norm_num
  obtain ⟨t, hL, hR⟩ := hK.lin_ok w z p ⟨u.k, hk⟩ hsh (fun c => hwfin c) (fun c => (hzB c).1) hprod
  -- z lives on the anchors and the feature columns, where the veto is 0
  have hz0 : ∀ c : Fin 2560, Cert.fld vq c.val % 32768 ≠ 0 → (z p c).val = 0 := by
    intro c hc
    have hcA : c.val ∉ anc := fun h => hc (hvA _ h)
    have hcf : ∀ f ∈ feats, f.col ≠ c.val := fun f hf h => hc (h ▸ hvF f hf)
    exact (hzO c hcA hcf).2
  obtain ⟨r, hr, hperm, hnd, hlt, hancE, hlen, hfe, hdat, htw⟩ := unitChk_sound hchk
  have hzA' : ∀ e ∈ u.anch, ext (fun c => (z p c).val) e.1 = 16 := by
    intro e he
    have hea := hancE e he
    have hlt' : e.1 < 2560 := by
      rw [hanc] at hea
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hea
      omega
    unfold ext
    rw [dif_pos hlt']
    exact (hzA ⟨e.1, hlt'⟩ hea).2
  -- a feature column of a checked unit lies below 2560
  have hcolF : ∀ q ∈ g.terms.zip u.feat, q.2.1 < 2560 := by
    intro q hq
    have h1 : q.2 ∈ u.feat := (List.of_mem_zip hq).2
    have h2 : q.2 ∈ r.rest := hperm.symm.subset (List.mem_append_right _ h1)
    exact hlt q.2 h2
  -- the size of z
  have hzsum : ∑ c : Fin 2560, |(z p c).val| ≤ (2:ℝ) ^ (83:ℤ) := by
    calc ∑ c : Fin 2560, |(z p c).val| ≤ ∑ _c : Fin 2560, (16:ℝ) := Finset.sum_le_sum fun c _ => (hzB c).2
      _ = 2560 * 16 := by simp
      _ ≤ (2:ℝ) ^ (83:ℤ) := by norm_num
  have hwz : ∑ c, (|(w ⟨u.k, hk⟩ c).val| + |(z p c).val|) ≤ (2:ℝ) ^ (84:ℤ) := by
    rw [Finset.sum_add_distrib]
    have : (2:ℝ) ^ (83:ℤ) + (2:ℝ) ^ (83:ℤ) = (2:ℝ) ^ (84:ℤ) := by norm_num
    have hw' : ∑ c, |(w ⟨u.k, hk⟩ c).val| ≤ (2:ℝ) ^ (83:ℤ) := hw
    linarith
  rcases hcase with ⟨hjo, P, hxP, hrowP⟩ | hno
  · -- another ordinary token at the place: hb = its stored normalised entries
    set hbF : ℕ → ℝ := fun s => if h : s < 2560 then (K.norm (fun _ => Cert.bv 16256) x js ⟨s, h⟩).val else 0 with hbFdef
    set ρ := rho eps (Cert.rowE P 2560) with hρdef
    have hρpos : 0 < ρ := by
      rw [hρdef]
      unfold rho
      apply Real.sqrt_pos.mpr
      exact add_pos_of_nonneg_of_pos (div_nonneg (Finset.sum_nonneg fun c _ => sq_nonneg _) (Nat.cast_nonneg _)) heps0
    have hxfun : x js = Cert.rowE P 2560 := funext hxP
    have hfeatv : ∀ q ∈ g.terms.zip u.feat, ∀ f ∈ featsU, f.col = q.2.1 → f.head = u.head → f.src = cols.getD q.1.idx 0 →
        ext (fun c => (z p c).val) q.2.1 = 16 * (2:ℝ) ^ f.oe * hbF (cols.getD q.1.idx 0) := by
      intro q hq f hf h1 h2 h3
      have hc := hcolF q hq
      have hjs' : js.val + f.head + 1 = p.val := by rw [h2]; exact hjs
      obtain ⟨hs, -, hyv, -⟩ := (hin.feat f (hsubU f hf) ⟨q.2.1, hc⟩ h1.symm js hjs').1 hjo
      obtain ⟨-, hz16⟩ := (hzF f (hsubU f hf) ⟨q.2.1, hc⟩ h1.symm js hjs').1 hjo
      unfold ext
      rw [dif_pos hc]
      show (z p ⟨q.2.1, hc⟩).val = _
      rw [hz16, hyv, ← h3, hbFdef]
      simp only [dif_pos hs]
      ring
    obtain ⟨hsum, habs⟩ := gate_sums hchk vq (fun c => (z p c).val) hz0 hzA' (fun xx => hbF (cols.getD xx.idx 0)) hfeatv
    have hq : ∀ xx ∈ g.terms, |hbF (cols.getD xx.idx 0) - colv P (cols.getD xx.idx 0) / ρ| ≤
        (2:ℝ) ^ (-7:ℤ) * |colv P (cols.getD xx.idx 0) / ρ| + (2:ℝ) ^ (-134:ℤ) := by
      intro xx hxx
      obtain ⟨e, he⟩ := mem_zip_of_mem g.terms u.feat hlen xx hxx
      obtain ⟨f, hf, h1, h2, h3, -, -⟩ := hfe (xx, e) he
      have hc := hcolF (xx, e) he
      have hjs' : js.val + f.head + 1 = p.val := by rw [h2]; exact hjs
      obtain ⟨hs, -⟩ := (hin.feat f (hsubU f hf) ⟨e.1, hc⟩ h1.symm js hjs').1 hjo
      rw [h3] at hs
      have hrow := hord js hjo
      obtain ⟨-, hn⟩ := norm_ones_err hK.toOk2 heps0 x js (by rw [Fintype.card_fin]; exact hd) (fun c => (hrow c).1)
        (fun c => (hrow c).2) ⟨cols.getD xx.idx 0, hs⟩
      have hv : (x js ⟨cols.getD xx.idx 0, hs⟩).val = colv P (cols.getD xx.idx 0) := by rw [hxP, val_rowE]
      rw [hv, hxfun] at hn
      rw [hbFdef]
      simp only [dif_pos hs]
      exact hn
    have hrow : (g.terms.map fun xx => (tw xx : ℝ) * (colv P (cols.getD xx.idx 0) / ρ)).sum +
        385 / 32768 * (g.terms.map fun xx => |(tw xx : ℝ) * (colv P (cols.getD xx.idx 0) / ρ)|).sum ≤ (g.bs : ℝ) / 2 ^ 40 := by
      obtain ⟨e1, e2⟩ := sum_tw_div g.terms (fun xx => colv P (cols.getD xx.idx 0)) ρ
      rw [e1, e2, abs_of_pos hρpos]
      have : gsum P cols g / ρ = (g.terms.map fun xx => (tw xx : ℝ) * colv P (cols.getD xx.idx 0)).sum / ρ +
          385 / 32768 * ((g.terms.map fun xx => |(tw xx : ℝ) * colv P (cols.getD xx.idx 0)|).sum / ρ) := by
        unfold gsum
        ring
      rw [← this]
      exact hrowP
    have ht := gate_neg (w ⟨u.k, hk⟩) (z p) t hL g.terms (fun xx => hbF (cols.getD xx.idx 0))
      (fun xx => colv P (cols.getD xx.idx 0) / ρ) _ _ g.bs hsum habs hwz hq hrow (htw_sound g htw) (hdata_sound g u.anch hdat)
    exact ⟨hR.fin, gate_neg_round hR ht⟩
  · -- a mark at the place: the copied entries are 0
    have hfeatv : ∀ q ∈ g.terms.zip u.feat, ∀ f ∈ featsU, f.col = q.2.1 → f.head = u.head → f.src = cols.getD q.1.idx 0 →
        ext (fun c => (z p c).val) q.2.1 = 16 * (2:ℝ) ^ f.oe * (fun _ : GTerm => (0:ℝ)) q.1 := by
      intro q hq f hf h1 h2 _
      have hc := hcolF q hq
      have hjs' : js.val + f.head + 1 = p.val := by rw [h2]; exact hjs
      obtain ⟨-, hz0'⟩ := (hzF f (hsubU f hf) ⟨q.2.1, hc⟩ h1.symm js hjs').2 hno
      unfold ext
      rw [dif_pos hc]
      show (z p ⟨q.2.1, hc⟩).val = _
      rw [hz0']
      ring
    obtain ⟨hsum, habs⟩ := gate_sums hchk vq (fun c => (z p c).val) hz0 hzA' (fun _ => 0) hfeatv
    obtain ⟨e1, e2⟩ := sum_tw_zero g.terms
    have hq0 : ∀ xx ∈ g.terms, |(fun _ : GTerm => (0:ℝ)) xx - (fun _ : GTerm => (0:ℝ)) xx| ≤
        (2:ℝ) ^ (-7:ℤ) * |(fun _ : GTerm => (0:ℝ)) xx| + (2:ℝ) ^ (-134:ℤ) := by
      intro xx _
      have : (0:ℝ) ≤ (2:ℝ) ^ (-134:ℤ) := by positivity
      simp only [sub_self, abs_zero, mul_zero, zero_add]
      exact this
    have hb0 : (0:ℝ) ≤ (g.bs : ℝ) / 2 ^ 40 := div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _)
    have hrow0 : (g.terms.map fun xx => (tw xx : ℝ) * (fun _ : GTerm => (0:ℝ)) xx).sum +
        385 / 32768 * (g.terms.map fun xx => |(tw xx : ℝ) * (fun _ : GTerm => (0:ℝ)) xx|).sum ≤ (g.bs : ℝ) / 2 ^ 40 := by
      have h1 : (g.terms.map fun xx => (tw xx : ℝ) * (fun _ : GTerm => (0:ℝ)) xx).sum = 0 := e1
      have h2 : (g.terms.map fun xx => |(tw xx : ℝ) * (fun _ : GTerm => (0:ℝ)) xx|).sum = 0 := e2
      rw [h1, h2]
      linarith
    have ht := gate_neg (w ⟨u.k, hk⟩) (z p) t hL g.terms (fun _ => 0) (fun _ => 0) _ _ g.bs hsum habs hwz
      hq0 hrow0 (htw_sound g htw) (hdata_sound g u.anch hdat)
    exact ⟨hR.fin, gate_neg_round hR ht⟩

end VC.TB
