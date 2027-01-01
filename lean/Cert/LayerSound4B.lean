/-
Cert.LayerSound4B: paper 1's `Cert.LayerSound` for the shapes of Qwen3-4B (width 2560, 32 heads, 8 key/value groups, head size 128,
9728 hidden units; head h uses group h / 4).  If every row of every matrix of a layer passes its check (`Cert.LayerChk`, unchanged),
and the hidden units, the weights of the output rows and the norm weights pass, then the layer built from the stored rows (`layerOf4`)
meets `NetSem2.LayerCertW` with the bound B / 2^K (`layer_sound4`).  The shape-free lemmas are those of `Cert.LayerSound` (namespace
CertL); only the shape-bound part is restated here, line for line, with the 4B numbers:
  query rows 4096 (32 heads x 128), key and value rows 1024 (8 groups x 128), output rows 2560 of 4096 entries (16 chunks of 256),
  gate and up rows 9728 of 2560 entries (10 chunks), down rows 2560 of 9728 entries (38 chunks); Dn^2 >= 2560.
(2026-12-31)
-/
import Cert.LayerSound

open scoped BigOperators
open B16 NetSem NetSem2

namespace CertL4B

open Cert (magOf)
open CertL

/-! ### the layer of the checkpoint -/

/-- head h of Qwen3-4B uses key/value group h / 4 -/
def grp4 : Fin 32 → Fin 8 := fun h => ⟨h.val / 4, by omega⟩

/-- the layer built from the stored norm weights and the chunks of stored rows (128 rows to a chunk, 64 for the output rows, 32 for
the down rows); query row h * 128 + hix f is entry f of head h, as in the checkpoint's q_proj, k_proj, v_proj and o_proj -/
def layerOf4 (n1 n2 qn kn : Nat) (QC KC VC OC GC UC DC : List (List Nat)) : Layer 2560 32 8 64 9728 where
  n1 := fun c => ent n1 c.val
  q := fun i c => ent (tblRow QC 128 (i.1.val * 128 + hix i.2)) c.val
  k := fun i c => ent (tblRow KC 128 (i.1.val * 128 + hix i.2)) c.val
  v := fun i c => ent (tblRow VC 128 (i.1.val * 128 + hix i.2)) c.val
  o := fun c i => ent (tblRow OC 64 c.val) (i.1.val * 128 + hix i.2)
  qn := fun f => ent qn (hix f)
  kn := fun f => ent kn (hix f)
  n2 := fun c => ent n2 c.val
  g := fun j c => ent (tblRow GC 128 j.val) c.val
  u := fun j c => ent (tblRow UC 128 j.val) c.val
  dn := fun c j => ent (tblRow DC 32 c.val) j.val

/-- the positions of the heads' entries are the numbers below 4096 -/
def qe4 : Fin 32 × HD 64 ≃ Fin 4096 where
  toFun i := ⟨i.1.val * 128 + hix i.2, by have := hix_lt i.2; have := i.1.isLt; omega⟩
  invFun t := (⟨t.val / 128, by have := t.isLt; omega⟩, (⟨t.val % 128 / 64, by omega⟩, ⟨t.val % 64, by omega⟩))
  left_inv := by
    rintro ⟨h, s, k⟩
    have := h.isLt; have := s.isLt; have := k.isLt
    refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
    · simp only [hix]; omega
    · simp only [hix]; omega
    · simp only [hix]; omega
  right_inv := by
    intro t
    have := t.isLt
    refine Fin.ext ?_
    simp only [hix]
    omega

theorem sum_heads4 (f : Nat → ℝ) : ∑ i : Fin 32 × HD 64, f (i.1.val * 128 + hix i.2) = ∑ t ∈ Finset.range 4096, f t := by
  rw [← Fin.sum_univ_eq_sum_range f 4096]
  exact Fintype.sum_equiv qe4 _ _ (fun i => rfl)

/-! ### the theorem -/

/-- the certificate numbers of the hidden units, as real numbers -/
noncomputable def rjF4 (K w A : Nat) : Fin 9728 → ℝ := fun j => (fw w A j.val : ℝ) / 2 ^ K

/-- what the kernel checked for one layer -/
structure LayerOK4 (K Dn B n1 n2 qn kn AV GV WE AG GG AU GU HH : Nat) (QC KC VC OC GC UC DC : List (List Nat)) : Prop where
  hQl : 4096 ≤ 128 * QC.length
  hKl : 1024 ≤ 128 * KC.length
  hVl : 1024 ≤ 128 * VC.length
  hOl : 2560 ≤ 64 * OC.length
  hGl : 9728 ≤ 128 * GC.length
  hUl : 9728 ≤ 128 * UC.length
  hDl : 2560 ≤ 32 * DC.length
  hQ : AllIdx (fun k L => allIx (pE 10) (128 * k) L = true ∧ min 128 (4096 - 128 * k) ≤ L.length) 0 QC
  hK : AllIdx (fun k L => allIx (pE 10) (128 * k) L = true ∧ min 128 (1024 - 128 * k) ≤ L.length) 0 KC
  hV : AllIdx (fun k L => allIx (pS K Dn 10 n1 AV GV) (128 * k) L = true ∧ min 128 (1024 - 128 * k) ≤ L.length) 0 VC
  hO : AllIdx (fun k L => allIx (pW K B 66 (2 ^ 173) 64 16 WE) (64 * k) L = true ∧ min 64 (2560 - 64 * k) ≤ L.length) 0 OC
  hG : AllIdx (fun k L => allIx (pS K Dn 10 n2 AG GG) (128 * k) L = true ∧ min 128 (9728 - 128 * k) ≤ L.length) 0 GC
  hU : AllIdx (fun k L => allIx (pS K Dn 10 n2 AU GU) (128 * k) L = true ∧ min 128 (9728 - 128 * k) ≤ L.length) 0 UC
  hD : AllIdx (fun k L => allIx (pW K B 33 (2 ^ 153) 128 38 HH) (32 * k) L = true ∧ min 32 (2560 - 32 * k) ≤ L.length) 0 DC
  hhh : hhOk K GG GU HH 9728 = true
  hwe : weOk 4 128 WE GV 4096 = true
  hn : vecOkC 146 10 n1 = true ∧ vecOkC 146 10 n2 = true ∧ vecOk 146 7 qn = true ∧ vecOk 146 7 kn = true
  hDn : 2560 ≤ Dn * Dn

set_option maxHeartbeats 40000000 in
theorem layer_rowbd4 {K Dn B n1 n2 qn kn AV GV WE AG GG AU GU HH : Nat} {QC KC VC OC GC UC DC : List (List Nat)}
    (hok : LayerOK4 K Dn B n1 n2 qn kn AV GV WE AG GG AU GU HH QC KC VC OC GC UC DC) :
    RowBdW (layerOf4 n1 n2 qn kn QC KC VC OC GC UC DC) (rvF K AV) (rjF4 K 64 AG) (rjF4 K 64 AU) := by
  obtain ⟨hQl, hKl, hVl, hOl, hGl, hUl, hDl, hQ, hK, hV, hO, hG, hU, hD, hhh, hwe, hn, hDn⟩ := hok
  -- every row passes
  have rQ := fun t (ht : t < 4096) => chkE_spec (tblIx_ok (p := pE 10) (by norm_num) hQl hQ t ht)
  have rK := fun t (ht : t < 1024) => chkE_spec (tblIx_ok (p := pE 10) (by norm_num) hKl hK t ht)
  have rV := fun t (ht : t < 1024) => chkS_spec (by norm_num) (tblIx_ok (p := pS K Dn 10 n1 AV GV) (by norm_num) hVl hV t ht)
  have rG := fun t (ht : t < 9728) => chkS_spec (by norm_num) (tblIx_ok (p := pS K Dn 10 n2 AG GG) (by norm_num) hGl hG t ht)
  have rU := fun t (ht : t < 9728) => chkS_spec (by norm_num) (tblIx_ok (p := pS K Dn 10 n2 AU GU) (by norm_num) hUl hU t ht)
  have rO := fun t (ht : t < 2560) => chkW_spec (by norm_num) (by norm_num)
    (tblIx_ok (p := pW K B 66 (2 ^ 173) 64 16 WE) (by norm_num) hOl hO t ht)
  have rD := fun t (ht : t < 2560) => chkW_spec (by norm_num) (by norm_num)
    (tblIx_ok (p := pW K B 33 (2 ^ 153) 128 38 HH) (by norm_num) hDl hD t ht)
  have hH := hhOk_spec 9728 hhh
  have hW := weOk_spec 4096 hwe
  obtain ⟨hn1, hn2, hqn, hkn⟩ := hn
  have en1 := vecOkC_spec hn1; have en2 := vecOkC_spec hn2; have eqn := vecOk_spec hqn; have ekn := vecOk_spec hkn
  have hiq : ∀ i : Fin 32 × HD 64, i.1.val * 128 + hix i.2 < 4096 := fun i => by have := hix_lt i.2; have := i.1.isLt; omega
  have hiv : ∀ i : Fin 8 × HD 64, i.1.val * 128 + hix i.2 < 1024 := fun i => by have := hix_lt i.2; have := i.1.isLt; omega
  have hK0 : (0:ℝ) < 2 ^ K := by positivity
  -- the weights
  refine ⟨fun c => ?_, fun c => ?_, fun f => ?_, fun f => ?_, fun i c => ?_, fun i c => ?_, fun i c => ?_, fun c i => ?_,
    fun j c => ?_, fun j c => ?_, fun c j => ?_, fun i => ?_, fun j => ?_, fun j => ?_⟩
  · have := en1 c.val (by have := c.isLt; omega)
    exact ⟨fin_of_ex this (by norm_num), abs_ent_le this (by norm_num)⟩
  · have := en2 c.val (by have := c.isLt; omega)
    exact ⟨fin_of_ex this (by norm_num), abs_ent_le this (by norm_num)⟩
  · have := eqn (hix f) (by have := hix_lt f; norm_num; omega)
    exact ⟨fin_of_ex this (by norm_num), abs_ent_le this (by norm_num)⟩
  · have := ekn (hix f) (by have := hix_lt f; norm_num; omega)
    exact ⟨fin_of_ex this (by norm_num), abs_ent_le this (by norm_num)⟩
  · have := rQ _ (hiq i) c.val (by have := c.isLt; omega)
    exact ⟨fin_of_ex this (by norm_num), abs_ent_le this (by norm_num)⟩
  · have := rK _ (hiv i) c.val (by have := c.isLt; omega)
    exact ⟨fin_of_ex this (by norm_num), abs_ent_le this (by norm_num)⟩
  · have := (rV _ (hiv i)).1 c.val (by have := c.isLt; omega)
    exact ⟨fin_of_ex this (by norm_num), abs_ent_le this (by norm_num)⟩
  · exact fin_ent ((rO c.val c.isLt).1 _ (by have := hiq i; omega))
  · have := (rG j.val j.isLt).1 c.val (by have := c.isLt; omega)
    exact ⟨fin_of_ex this (by norm_num), abs_ent_le this (by norm_num)⟩
  · have := (rU j.val j.isLt).1 c.val (by have := c.isLt; omega)
    exact ⟨fin_of_ex this (by norm_num), abs_ent_le this (by norm_num)⟩
  · exact fin_ent ((rD c.val c.isLt).1 j.val (by have := j.isLt; omega))
  · -- value rows: the sum of squares
    have h1 := (rV _ (hiv i)).2.1
    show ∑ c : Fin 2560, ((ent (tblRow VC 128 (i.1.val * 128 + hix i.2)) c.val).val * (ent n1 c.val).val) ^ 2 ≤ _
    rw [Finset.sum_congr rfl fun c _ => sq_ent _ _ c.val, ← Finset.sum_mul,
      Fin.sum_univ_eq_sum_range (fun c => ((magOf (fw 16 (tblRow VC 128 (i.1.val * 128 + hix i.2)) c) * magOf (fw 16 n1 c) *
        (magOf (fw 16 (tblRow VC 128 (i.1.val * 128 + hix i.2)) c) * magOf (fw 16 n1 c)) : ℕ) : ℝ)) 2560]
    rw [← Nat.cast_sum]
    exact sq_bound h1
  · have h1 := (rG j.val j.isLt).2.1
    show ∑ c : Fin 2560, ((ent (tblRow GC 128 j.val) c.val).val * (ent n2 c.val).val) ^ 2 ≤ _
    rw [Finset.sum_congr rfl fun c _ => sq_ent _ _ c.val, ← Finset.sum_mul,
      Fin.sum_univ_eq_sum_range (fun c => ((magOf (fw 16 (tblRow GC 128 j.val) c) * magOf (fw 16 n2 c) *
        (magOf (fw 16 (tblRow GC 128 j.val) c) * magOf (fw 16 n2 c)) : ℕ) : ℝ)) 2560]
    rw [← Nat.cast_sum]
    exact sq_bound h1
  · have h1 := (rU j.val j.isLt).2.1
    show ∑ c : Fin 2560, ((ent (tblRow UC 128 j.val) c.val).val * (ent n2 c.val).val) ^ 2 ≤ _
    rw [Finset.sum_congr rfl fun c _ => sq_ent _ _ c.val, ← Finset.sum_mul,
      Fin.sum_univ_eq_sum_range (fun c => ((magOf (fw 16 (tblRow UC 128 j.val) c) * magOf (fw 16 n2 c) *
        (magOf (fw 16 (tblRow UC 128 j.val) c) * magOf (fw 16 n2 c)) : ℕ) : ℝ)) 2560]
    rw [← Nat.cast_sum]
    exact sq_bound h1

set_option maxHeartbeats 40000000 in
theorem layer_rowar4 {K Dn B n1 n2 qn kn AV GV WE AG GG AU GU HH : Nat} {QC KC VC OC GC UC DC : List (List Nat)}
    (hok : LayerOK4 K Dn B n1 n2 qn kn AV GV WE AG GG AU GU HH QC KC VC OC GC UC DC) :
    RowArW grp4 (layerOf4 n1 n2 qn kn QC KC VC OC GC UC DC) Dn (rvF K AV) (rvF K GV) (rjF4 K 64 AG) (rjF4 K 64 AU) (rjF4 K 64 GG)
      (rjF4 K 64 GU) (rjF4 K 128 HH) ((B : ℝ) / 2 ^ K) := by
  obtain ⟨hQl, hKl, hVl, hOl, hGl, hUl, hDl, hQ, hK, hV, hO, hG, hU, hD, hhh, hwe, hn, hDn⟩ := hok
  -- every row passes
  have rQ := fun t (ht : t < 4096) => chkE_spec (tblIx_ok (p := pE 10) (by norm_num) hQl hQ t ht)
  have rK := fun t (ht : t < 1024) => chkE_spec (tblIx_ok (p := pE 10) (by norm_num) hKl hK t ht)
  have rV := fun t (ht : t < 1024) => chkS_spec (by norm_num) (tblIx_ok (p := pS K Dn 10 n1 AV GV) (by norm_num) hVl hV t ht)
  have rG := fun t (ht : t < 9728) => chkS_spec (by norm_num) (tblIx_ok (p := pS K Dn 10 n2 AG GG) (by norm_num) hGl hG t ht)
  have rU := fun t (ht : t < 9728) => chkS_spec (by norm_num) (tblIx_ok (p := pS K Dn 10 n2 AU GU) (by norm_num) hUl hU t ht)
  have rO := fun t (ht : t < 2560) => chkW_spec (by norm_num) (by norm_num)
    (tblIx_ok (p := pW K B 66 (2 ^ 173) 64 16 WE) (by norm_num) hOl hO t ht)
  have rD := fun t (ht : t < 2560) => chkW_spec (by norm_num) (by norm_num)
    (tblIx_ok (p := pW K B 33 (2 ^ 153) 128 38 HH) (by norm_num) hDl hD t ht)
  have hH := hhOk_spec 9728 hhh
  have hW := weOk_spec 4096 hwe
  obtain ⟨hn1, hn2, hqn, hkn⟩ := hn
  have en1 := vecOkC_spec hn1; have en2 := vecOkC_spec hn2; have eqn := vecOk_spec hqn; have ekn := vecOk_spec hkn
  have hiq : ∀ i : Fin 32 × HD 64, i.1.val * 128 + hix i.2 < 4096 := fun i => by have := hix_lt i.2; have := i.1.isLt; omega
  have hiv : ∀ i : Fin 8 × HD 64, i.1.val * 128 + hix i.2 < 1024 := fun i => by have := hix_lt i.2; have := i.1.isLt; omega
  have hK0 : (0:ℝ) < 2 ^ K := by positivity
  -- the arithmetic
  refine ⟨?_, by positivity, fun i => div_nonneg (Nat.cast_nonneg _) (by positivity),
    fun j => div_nonneg (Nat.cast_nonneg _) (by positivity), fun j => div_nonneg (Nat.cast_nonneg _) (by positivity),
    fun i => lin_bound (rV _ (hiv i)).2.2.1, fun j => lin_bound (rG j.val j.isLt).2.2.1,
    fun j => lin_bound (rU j.val j.isLt).2.2.1, fun j => hh_bound (hH j.val j.isLt).1, fun c => ?_, fun c => ?_,
    fun i => cap_bound (rV _ (hiv i)).2.2.2, fun j => cap_bound (rG j.val j.isLt).2.2.2,
    fun j => cap_bound (rU j.val j.isLt).2.2.2, fun j => cap_bound (hH j.val j.isLt).2, fun c => ?_, fun c => ?_⟩
  · show ((2560 : ℕ) : ℝ) ≤ (Dn : ℝ) ^ 2
    rw [sq]; exact_mod_cast hDn
  · -- output rows
    obtain ⟨-, h2, -⟩ := rO c.val c.isLt
    rw [show (256 * 16 : ℕ) = 4096 from rfl] at h2
    have hw : ∀ i : Fin 32 × HD 64, fw 64 WE (i.1.val * 128 + hix i.2) =
        fw 64 GV ((grp4 i.1).val * 128 + hix i.2) := by
      intro i
      rw [hW _ (hiq i)]
      have := hix_lt i.2
      have e1 : (i.1.val * 128 + hix i.2) / 128 = i.1.val := by omega
      have e2 : (i.1.val * 128 + hix i.2) % 128 = hix i.2 := by omega
      have e3 : (i.1.val * 128 + hix i.2) / 128 / 4 * 128 + (i.1.val * 128 + hix i.2) % 128 =
          (grp4 i.1).val * 128 + hix i.2 := by
        rw [e1, e2]; rfl
      rw [e3]
    have e : ∑ i : Fin 32 × HD 64, |((layerOf4 n1 n2 qn kn QC KC VC OC GC UC DC).o c i).val| * (2 * rvF K GV (grp4 i.1, i.2)) =
        2 * (((∑ t ∈ Finset.range 4096, magOf (fw 16 (tblRow OC 64 c.val) t) * fw 64 WE t : ℕ) : ℝ) * (2:ℝ) ^ (-133:ℤ) / 2 ^ K) := by
      have e0 : ∀ i : Fin 32 × HD 64, |((layerOf4 n1 n2 qn kn QC KC VC OC GC UC DC).o c i).val| * (2 * rvF K GV (grp4 i.1, i.2)) =
          (fun t => 2 * (((magOf (fw 16 (tblRow OC 64 c.val) t) * fw 64 WE t : ℕ) : ℝ) * (2:ℝ) ^ (-133:ℤ) / 2 ^ K))
            (i.1.val * 128 + hix i.2) := by
        intro i
        show |(ent (tblRow OC 64 c.val) (i.1.val * 128 + hix i.2)).val| *
          (2 * ((fw 64 GV ((grp4 i.1).val * 128 + hix i.2) : ℝ) / 2 ^ K)) = _
        rw [abs_val_ent, ← hw i]
        push_cast; ring
      rw [Finset.sum_congr rfl fun i _ => e0 i]
      rw [sum_heads4 (fun t => 2 * (((magOf (fw 16 (tblRow OC 64 c.val) t) * fw 64 WE t : ℕ) : ℝ) * (2:ℝ) ^ (-133:ℤ) / 2 ^ K))]
      rw [← Finset.mul_sum, ← Finset.sum_div, ← Finset.sum_mul, Nat.cast_sum]
    rw [e]
    have := w_bound h2
    rw [Nat.cast_ofNat] at this
    linarith
  · -- down rows
    obtain ⟨-, h2, -⟩ := rD c.val c.isLt
    rw [show (256 * 38 : ℕ) = 9728 from rfl] at h2
    have e : ∑ j : Fin 9728, |((layerOf4 n1 n2 qn kn QC KC VC OC GC UC DC).dn c j).val| * rjF4 K 128 HH j =
        ((∑ t ∈ Finset.range 9728, magOf (fw 16 (tblRow DC 32 c.val) t) * fw 128 HH t : ℕ) : ℝ) * (2:ℝ) ^ (-133:ℤ) / 2 ^ K := by
      have e0 : ∀ j : Fin 9728, |((layerOf4 n1 n2 qn kn QC KC VC OC GC UC DC).dn c j).val| * rjF4 K 128 HH j =
          (fun t => (((magOf (fw 16 (tblRow DC 32 c.val) t) * fw 128 HH t : ℕ) : ℝ) * (2:ℝ) ^ (-133:ℤ) / 2 ^ K)) j.val := by
        intro j
        show |(ent (tblRow DC 32 c.val) j.val).val| * ((fw 128 HH j.val : ℝ) / 2 ^ K) = _
        rw [abs_val_ent]; push_cast; ring
      rw [Finset.sum_congr rfl fun j _ => e0 j]
      rw [Fin.sum_univ_eq_sum_range
        (fun t => (((magOf (fw 16 (tblRow DC 32 c.val) t) * fw 128 HH t : ℕ) : ℝ) * (2:ℝ) ^ (-133:ℤ) / 2 ^ K)) 9728]
      rw [← Finset.sum_div, ← Finset.sum_mul, Nat.cast_sum]
    rw [e]
    have := w_bound h2
    rw [Nat.cast_ofNat] at this
    linarith
  · -- sizes of the output rows
    obtain ⟨-, -, h3⟩ := rO c.val c.isLt
    rw [show (256 * 16 : ℕ) = 4096 from rfl] at h3
    have e : ∑ i : Fin 32 × HD 64, |((layerOf4 n1 n2 qn kn QC KC VC OC GC UC DC).o c i).val| =
        (∑ t ∈ Finset.range 4096, magOf (fw 16 (tblRow OC 64 c.val) t) : ℕ) * (2:ℝ) ^ (-133:ℤ) := by
      have e0 : ∀ i : Fin 32 × HD 64, |((layerOf4 n1 n2 qn kn QC KC VC OC GC UC DC).o c i).val| =
          (fun t => (magOf (fw 16 (tblRow OC 64 c.val) t) : ℝ) * (2:ℝ) ^ (-133:ℤ)) (i.1.val * 128 + hix i.2) := by
        intro i; exact abs_val_ent _ _
      rw [Finset.sum_congr rfl fun i _ => e0 i]
      rw [sum_heads4 (fun t => (magOf (fw 16 (tblRow OC 64 c.val) t) : ℝ) * (2:ℝ) ^ (-133:ℤ)), ← Finset.sum_mul, Nat.cast_sum]
    rw [e]
    have h4 : ((∑ t ∈ Finset.range 4096, magOf (fw 16 (tblRow OC 64 c.val) t) : ℕ) : ℝ) ≤ 2 ^ 173 := by exact_mod_cast h3
    have e2 : (2:ℝ) ^ 173 * (2:ℝ) ^ (-133:ℤ) = 2 ^ 40 := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]; norm_num
    rw [← e2]; exact mul_le_mul_of_nonneg_right h4 (by positivity)
  · -- sizes of the down rows
    obtain ⟨-, -, h3⟩ := rD c.val c.isLt
    rw [show (256 * 38 : ℕ) = 9728 from rfl] at h3
    have e : ∑ j : Fin 9728, |((layerOf4 n1 n2 qn kn QC KC VC OC GC UC DC).dn c j).val| =
        (∑ t ∈ Finset.range 9728, magOf (fw 16 (tblRow DC 32 c.val) t) : ℕ) * (2:ℝ) ^ (-133:ℤ) := by
      have e0 : ∀ j : Fin 9728, |((layerOf4 n1 n2 qn kn QC KC VC OC GC UC DC).dn c j).val| =
          (fun t => (magOf (fw 16 (tblRow DC 32 c.val) t) : ℝ) * (2:ℝ) ^ (-133:ℤ)) j.val := by
        intro j; exact abs_val_ent _ _
      rw [Finset.sum_congr rfl fun j _ => e0 j, Fin.sum_univ_eq_sum_range
        (fun t => (magOf (fw 16 (tblRow DC 32 c.val) t) : ℝ) * (2:ℝ) ^ (-133:ℤ)) 9728, ← Finset.sum_mul, Nat.cast_sum]
    rw [e]
    have h4 : ((∑ t ∈ Finset.range 9728, magOf (fw 16 (tblRow DC 32 c.val) t) : ℕ) : ℝ) ≤ 2 ^ 153 := by exact_mod_cast h3
    have e2 : (2:ℝ) ^ 153 * (2:ℝ) ^ (-133:ℤ) = 2 ^ 20 := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]; norm_num
    rw [← e2]; exact mul_le_mul_of_nonneg_right h4 (by positivity)


theorem layer_sound4 {K Dn B n1 n2 qn kn AV GV WE AG GG AU GU HH : Nat} {QC KC VC OC GC UC DC : List (List Nat)}
    (hQl : 4096 ≤ 128 * QC.length) (hKl : 1024 ≤ 128 * KC.length) (hVl : 1024 ≤ 128 * VC.length)
    (hOl : 2560 ≤ 64 * OC.length) (hGl : 9728 ≤ 128 * GC.length) (hUl : 9728 ≤ 128 * UC.length) (hDl : 2560 ≤ 32 * DC.length)
    (hQ : AllIdx (fun k L => allIx (pE 10) (128 * k) L = true ∧ min 128 (4096 - 128 * k) ≤ L.length) 0 QC)
    (hK : AllIdx (fun k L => allIx (pE 10) (128 * k) L = true ∧ min 128 (1024 - 128 * k) ≤ L.length) 0 KC)
    (hV : AllIdx (fun k L => allIx (pS K Dn 10 n1 AV GV) (128 * k) L = true ∧ min 128 (1024 - 128 * k) ≤ L.length) 0 VC)
    (hO : AllIdx (fun k L => allIx (pW K B 66 (2 ^ 173) 64 16 WE) (64 * k) L = true ∧ min 64 (2560 - 64 * k) ≤ L.length) 0 OC)
    (hG : AllIdx (fun k L => allIx (pS K Dn 10 n2 AG GG) (128 * k) L = true ∧ min 128 (9728 - 128 * k) ≤ L.length) 0 GC)
    (hU : AllIdx (fun k L => allIx (pS K Dn 10 n2 AU GU) (128 * k) L = true ∧ min 128 (9728 - 128 * k) ≤ L.length) 0 UC)
    (hD : AllIdx (fun k L => allIx (pW K B 33 (2 ^ 153) 128 38 HH) (32 * k) L = true ∧ min 32 (2560 - 32 * k) ≤ L.length) 0 DC)
    (hhh : hhOk K GG GU HH 9728 = true) (hwe : weOk 4 128 WE GV 4096 = true)
    (hn : vecOkC 146 10 n1 = true ∧ vecOkC 146 10 n2 = true ∧ vecOk 146 7 qn = true ∧ vecOk 146 7 kn = true)
    (hDn : 2560 ≤ Dn * Dn) :
    LayerCertW grp4 (layerOf4 n1 n2 qn kn QC KC VC OC GC UC DC) ((B : ℝ) / 2 ^ K) :=
  ⟨Dn, rvF K AV, rvF K GV, rjF4 K 64 AG, rjF4 K 64 AU, rjF4 K 64 GG, rjF4 K 64 GU, rjF4 K 128 HH,
    layer_rowbd4 ⟨hQl, hKl, hVl, hOl, hGl, hUl, hDl, hQ, hK, hV, hO, hG, hU, hD, hhh, hwe, hn, hDn⟩,
    layer_rowar4 ⟨hQl, hKl, hVl, hOl, hGl, hUl, hDl, hQ, hK, hV, hO, hG, hU, hD, hhh, hwe, hn, hDn⟩⟩

end CertL4B
