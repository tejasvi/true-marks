/-
TM.Parse.MarkLayerInt: **P2 for the parse layers without heads** (layers 2-7).  A layer whose block data passes the data checks
`intLayerOK` and the block conditions (BlockOK, for finite entries), at a MARK row in integer form z that is 0 on the veto's
support, in the regime of the integer model with the new row z': the layer's output at the MARK is the MARK row in integer form
z' (`layer_int`).  The attention part is 0 (TM.Parse.AttnZero), the MLP output is the model's (TM.Parse.MarkOut.mlp_model), and
the two residual additions are exact.
-/
import TM.Parse.MarkOut
import TM.Parse.AttnZero
import TM.Parse.MarkLayer

set_option maxRecDepth 100000

open scoped BigOperators
open B16 NetSem NetSem2

namespace TM.Parse

open Cert

variable {K : Kernel} {eps base : ℝ} {Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}

theorem list_range_sum {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

/-- the squares outside the anchors of a row in integer form z', in units of 2^-28 -/
theorem restSq_int {r : Fin 2560 → B16} {z' : ℕ → ℤ}
    (h : ∀ c : Fin 2560, c.val ∉ anc → (r c).val = (z' c.val : ℝ) * (2:ℝ) ^ (-14:ℤ)) :
    restSq r = (sqI z' : ℝ) * (2:ℝ) ^ (-28:ℤ) := by
  unfold restSq sqI
  have e1 : ∀ c : Fin 2560, (if c.val ∈ anc then (0:ℝ) else (r c).val ^ 2) =
      ((if c.val ∈ anc then (0:ℤ) else z' c.val ^ 2 : ℤ) : ℝ) * (2:ℝ) ^ (-28:ℤ) := by
    intro c
    by_cases hc : c.val ∈ anc
    · simp [hc]
    · rw [if_neg hc, if_neg hc, h c hc]
      have h28 : ((2:ℝ) ^ (-14:ℤ)) ^ 2 = (2:ℝ) ^ (-28:ℤ) := by norm_num
      push_cast
      rw [mul_pow, h28]
  rw [Finset.sum_congr rfl (fun c _ => e1 c), ← Finset.sum_mul, list_range_sum, ← Fin.sum_univ_eq_sum_range, Int.cast_sum]

/-- the MLP output of the integer model is 0 at an anchor: no down row has an anchor as its index -/
theorem outI_anc {B : BlockData} {vq : Nat} (hdok : B.dn.all (dnRowOK B vq) = true) (z : ℕ → ℤ) (fired : ℕ → Bool)
    {c : ℕ} (hc : c ∈ anc) : outI B z fired c = 0 := by
  have hf : B.dn.find? (fun r => r.i == c) = none := by
    rw [List.find?_eq_none]
    intro rd hmem heq
    have hok := List.all_eq_true.mp hdok rd hmem
    unfold dnRowOK at hok
    simp only [Bool.and_eq_true] at hok
    obtain ⟨⟨⟨⟨⟨⟨_, _⟩, hna⟩, _⟩, _⟩, _⟩, _⟩ := hok
    have h1 : rd.i = c := beq_iff_eq.mp heq
    rw [h1] at hna
    have hnc : anc.contains c = false := by
      cases h : anc.contains c
      · rfl
      · rw [h] at hna; exact absurd hna (by decide)
    exact absurd (List.contains_iff_mem.mpr hc) (by rw [hnc]; exact Bool.false_ne_true)
  unfold outI
  rw [restOf_none hf]

/-- **P2, one parse layer without heads.**  The layer's output at the MARK row p is the MARK row in integer form z'. -/
theorem layer_int (hK : K.Ok3 eps base 64 Tmax Pmax Ws Ns) (heps : eps = 1 / 1000000)
    {B : BlockData} {vq : Nat} {β : ℝ} {v : Fin 2560 → ℝ} {Kv : ℝ} {thr : Fin 2560 → B16}
    (hB : BlockOK Ws Ns (layerOf B vq 2560 32 8 64 9728) β v Kv thr)
    (hdata : intLayerOK B vq = true) (hvanc : ∀ a ∈ anc, fld vq a % 32768 = 0) (grp : Fin 32 → Fin 8)
    {T : ℕ} (hT : T ≤ Tmax) (x : Fin T → Fin 2560 → B16)
    (hxall : ∀ j c, (x j c).fin ∧ |(x j c).val| ≤ (2:ℝ) ^ (56:ℤ))
    (p : Fin T) {z : Fin 2560 → ℤ} (hx : IntRow (x p) z)
    (hzv : ∀ c : Fin 2560, fld vq c.val % 32768 ≠ 0 → z c = 0)
    {fired : ℕ → Bool} {z' : ℕ → ℤ} (hreg : Regime B vq (zN z) fired z') :
    IntRow (K.layer grp (layerOf B vq 2560 32 8 64 9728) x p) (fun c => z' c.val) := by
  set A := layerOf B vq 2560 32 8 64 9728 with hA
  -- the data checks
  unfold intLayerOK at hdata
  simp only [Bool.and_eq_true] at hdata
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hq, hk⟩, hv⟩, ho⟩, -⟩, -⟩, -⟩, hgok⟩, hup⟩, hdok⟩ := hdata
  have hdok' : B.dn.all (dnRowOK B vq) = true := hdok
  have hun : B.u.all noVeto = true := List.all_eq_true.mpr fun r hr => by
    have h1 := List.all_eq_true.mp hup r hr
    unfold upOK at h1
    simp only [Bool.and_eq_true] at h1
    exact h1.1
  have hdnv : B.dn.all noVeto = true := List.all_eq_true.mpr fun r hr => by
    have h1 := List.all_eq_true.mp hdok' r hr
    unfold dnRowOK at h1
    simp only [Bool.and_eq_true] at h1
    obtain ⟨⟨⟨⟨⟨⟨h2, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h1
    exact h2
  have hnohead : hcols B = [] := by unfold hcols; rw [List.isEmpty_iff.mp ho]; rfl
  -- the attention part is 0, and the first residual addition keeps the row
  have hatt := attn_zero_empty (F := 9728) hK.toOk2 (by rw [heps]; norm_num) hB.dsz hB.msz hB.hsz hB.sq hB.sk hB.so grp B vq
    (List.isEmpty_iff.mp hq) (List.isEmpty_iff.mp hk) (List.isEmpty_iff.mp hv) (List.isEmpty_iff.mp ho)
    (fun f => (hB.qn f).1) (fun f => (hB.kn f).1) hT x hxall
  set y := K.res x (K.attnPart grp A x) with hy
  have hyv : ∀ c, (y p c).fin ∧ (y p c).val = (x p c).val := by
    intro c
    have hbd : |(x p c).val + (K.attnPart grp A x p c).val| ≤ (2:ℝ) ^ (120:ℤ) := by
      rw [(hatt p c).2, add_zero]
      calc |(x p c).val| ≤ (2:ℝ) ^ (56:ℤ) := (hxall p c).2
        _ ≤ (2:ℝ) ^ (120:ℤ) := by norm_num
    have hr : IsRound ((x p c).val + (K.attnPart grp A x p c).val) (y p c) :=
      hK.add_ok (fun i : Fin T × Fin 2560 => x i.1 i.2) (fun i => K.attnPart grp A x i.1 i.2) (p, c)
        (hxall p c).1 (hatt p c).1 hbd
    refine ⟨hr.fin, ?_⟩
    exact hr.exact (hxall p c).1 (by rw [(hatt p c).2, add_zero])
  have hyI : IntRow (y p) z := by
    refine ⟨fun c => (hyv c).1, fun c hc => by rw [(hyv c).2]; exact hx.at_anc c hc,
      fun c hc => by rw [(hyv c).2]; exact hx.at_code c hc, hx.small, ?_⟩
    have : restSq (y p) = restSq (x p) := by
      unfold restSq
      exact Finset.sum_congr rfl fun c _ => by rw [(hyv c).2]
    rw [this]; exact hx.budget
  -- the MLP part is the model's
  have hmlp := fun c => mlp_model hK heps hB.dsz hB.sg hB.sd hB.g hvanc hgok hun hup hnohead hdnv hdok' hB.dn y p hyI hzv
    hreg c
  -- the second residual addition
  have h14 : (2:ℝ) ^ (-14:ℤ) = 1 / 16384 := by norm_num
  have hout : ∀ c : Fin 2560, (K.layer grp A x p c).fin ∧
      (K.layer grp A x p c).val = (if c.val ∈ anc then 1 else (z' c.val : ℝ) * (2:ℝ) ^ (-14:ℤ)) := by
    intro c
    obtain ⟨hmf, hmv⟩ := hmlp c
    have hsum : (y p c).val + (K.mlpPart A y p c).val =
        (if c.val ∈ anc then 1 else (z' c.val : ℝ) * (2:ℝ) ^ (-14:ℤ)) := by
      rw [hmv]
      by_cases hc : c.val ∈ anc
      · rw [if_pos hc, outI_anc hdok' _ _ hc, hyI.at_anc c hc]; simp
      · rw [if_neg hc, hyI.at_code c hc]
        have hst := hreg.step c.val c.isLt
        unfold stepI at hst
        rw [zN_fin] at hst
        have hq : outI B (zN z) fired c.val = ((z' c.val : ℚ) - (z c : ℚ)) / 2 ^ 14 := by
          rw [hst]; ring
        rw [hq, h14]; push_cast; ring
    have hbd : |(y p c).val + (K.mlpPart A y p c).val| ≤ (2:ℝ) ^ (120:ℤ) := by
      rw [hsum]
      split_ifs with hc
      · rw [abs_one]; norm_num
      · have hzR : |(z' c.val : ℝ)| ≤ 256 := by exact_mod_cast (hreg.small c.val c.isLt).1
        rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < (2:ℝ) ^ (-14:ℤ))]
        calc |(z' c.val : ℝ)| * (2:ℝ) ^ (-14:ℤ) ≤ 256 * (2:ℝ) ^ (-14:ℤ) := by gcongr
          _ ≤ (2:ℝ) ^ (120:ℤ) := by norm_num
    have hr : IsRound ((y p c).val + (K.mlpPart A y p c).val) (K.layer grp A x p c) :=
      hK.add_ok (fun i : Fin T × Fin 2560 => y i.1 i.2) (fun i => K.mlpPart A y i.1 i.2) (p, c) (hyI.fin c) hmf hbd
    refine ⟨hr.fin, ?_⟩
    by_cases hc : c.val ∈ anc
    · rw [if_pos hc]
      have h1 := hr.of_int 1 0 (by norm_num) (by norm_num) (by norm_num) (by rw [hsum, if_pos hc]; norm_num)
      rw [h1]; norm_num
    · rw [if_neg hc]
      exact hr.of_int (z' c.val) (-14) (hreg.small c.val c.isLt).1 (by norm_num) (by norm_num) (by rw [hsum, if_neg hc])
  refine ⟨fun c => (hout c).1, fun c hc => by rw [(hout c).2, if_pos hc], fun c hc => by rw [(hout c).2, if_neg hc],
    fun c => (hreg.small c.val c.isLt).1, ?_⟩
  rw [restSq_int (z' := z') (fun c hc => by rw [(hout c).2, if_neg hc])]
  have hbR : (sqI z' : ℝ) ≤ 9556302 := by exact_mod_cast hreg.budget
  calc (sqI z' : ℝ) * (2:ℝ) ^ (-28:ℤ) ≤ 9556302 * (2:ℝ) ^ (-28:ℤ) := by gcongr
    _ ≤ 356 / 10000 := by norm_num

end TM.Parse
