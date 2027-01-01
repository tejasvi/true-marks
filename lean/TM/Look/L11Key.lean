/-
TM.Look.L11Key: the keys of layer 11's look-up heads at a MARK and at a YES or GIVEN row, where the normalised row is 0 on the
40 columns of v40 (so the veto part of every key row vanishes): each raw key entry is then the single rest product, exact.
At a MARK (after layer 10): 0 at the content dimensions (the copies are erased), 8 at the indicator dimensions (1/2 times 16),
2^-16 in pair 0 (2^-20 times 16), 0 elsewhere.
-/
import TM.Look.L11Query
import TM.Look.P11Facts

set_option maxRecDepth 100000

open scoped BigOperators
open NetSem NetSem2 B16

namespace TM.Look.L11

open Cert TM.Parse

/-- the raw keys of layer 11 on a stream y: (group, position), dimension -/
def rawK (K : Kernel) {T : ℕ} (y : Fin T → Fin dq → B16) : Fin Gq × Fin T → HD mq → B16 :=
  fun i d => K.lin A11.k (K.norm A11.n1 y) i.2 (i.1, d)

theorem keyN_eq (K : Kernel) {T : ℕ} (y : Fin T → Fin dq → B16) : keyN K y = K.norm A11.kn (rawK K y) := rfl

theorem sh_k : Sh2 (shapes Vq dq Hq Gq mq Fq) (Fin Gq × HD mq) (Fin dq) :=
  ⟨by simp [dq], by simp [shapes, Fintype.card_prod, HD, Vq, dq, Hq, Gq, mq, Fq]⟩

theorem kSpec_at (g h i : ℕ) (_hh : h < 2) (hi : i < 64) :
    kSpec (g * 128 + h * 64 + i) =
      if 42 ≤ i then [(cCopy (2 + (i - 42)), 0x4180)] else if 37 ≤ i then [(17, 0x3f00)]
      else if i = 0 then [(10, 0x3580)] else [] := by
  unfold kSpec
  rw [show (g * 128 + h * 64 + i) % 64 = i by omega]

/-- the entries of the key row of group g < 4, dimension d: the veto part 2^6 v40 on the columns of v40, the designed rest
elsewhere -/
theorem k_row (g : Fin Gq) (hg : g.val < 4) (d : HD mq) (c : Fin dq) :
    A11.k (g, d) c = bv (if fld TM.Look.vq40 c.val % 32768 = 0 then restAt (kSpec (g.val * 128 + d.1.val * 64 + d.2.val)) c.val
      else encode (vInt TM.Look.vq40 c.val) 6) := by
  show bv (entryBits B.k TM.Look.vq40 (flatQ (g, d)) c.val) = _
  have hr : flatQ (g, d) < 512 := by
    obtain ⟨h, i⟩ := d
    show g.val * 128 + h.val * 64 + i.val < 512
    have := h.isLt; have : i.val < 64 := i.isLt; omega
  rw [k_entry _ _ hr]; rfl

/-- every key entry is finite -/
theorem k_fin (g : Fin Gq) (hg : g.val < 4) (d : HD mq) (c : Fin dq) : (A11.k (g, d) c).fin := by
  rw [k_row g hg d c]
  split_ifs with h
  · obtain ⟨hh, hi⟩ := d
    rw [kSpec_at g.val hh.val hi.val hh.isLt hi.isLt]
    split_ifs
    · rw [restAt_single]; split_ifs <;> decide
    · rw [restAt_single]; split_ifs <;> decide
    · rw [restAt_single]; split_ifs <;> decide
    · exact (by decide : (bv 0).fin)
  · have hok : encOk (vInt TM.Look.vq40 c.val) 6 = true := by
      have := veto40_ks 6 (by decide)
      have h2 := allBelow_spec _ 12 0 this c.val (by have := c.isLt; simp only [dq] at this; omega)
      simp only [zero_add, Bool.or_eq_true, beq_iff_eq] at h2
      rcases h2 with h2 | h2
      · exact absurd h2 h
      · exact h2
    exact (encode_val _ _ hok).1

/-- the columns of v40 are the veto's support columns of vq40 -/
theorem v40_fld (c : Fin dq) (hc : fld TM.Look.vq40 c.val % 32768 ≠ 0) : c.val ∈ Q4.v40Cols := by
  by_contra h
  rw [V40.fld_vq40 c.val c.isLt, if_neg h] at hc
  exact hc (by norm_num)

/-! ## Raw keys where the normalised row vanishes on v40 -/

variable {K : Kernel}

/-- **one nonzero product**: every product but the one at c0 is 0, the one at c0 is z 2^e with |z| <= 256 -/
theorem lin_one (hK : KR3 K) {T : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (hsh : Sh2 (shapes Vq dq Hq Gq mq Fq) ι κ) (w : ι → κ → B16) (x : Fin T → κ → B16) (p : Fin T) (i : ι) (c0 : κ)
    (hwf : ∀ c, (w i c).fin) (hx : ∀ c, (x p c).fin) (hp : ∀ c, c ≠ c0 → (w i c).val * (x p c).val = 0) (z e : ℤ)
    (hz : |z| ≤ 256) (he : -126 ≤ e) (he2 : e ≤ 90) (hprod : (w i c0).val * (x p c0).val = z * (2:ℝ) ^ e)
    (hnrm : (w i c0).val * (x p c0).val = 0 ∨ (Nrm (w i c0) ∧ Nrm (x p c0))) :
    (K.lin w x p i).fin ∧ (K.lin w x p i).val = z * (2:ℝ) ^ e := by
  have hp' : ∀ c, (w i c).val * (x p c).val = if c = c0 then z * (2:ℝ) ^ e else 0 := fun c => by
    split_ifs with h
    · rw [h, hprod]
    · exact hp c h
  have hsum : ∑ c, (w i c).val * (x p c).val = z * (2:ℝ) ^ e := by
    rw [Finset.sum_congr rfl fun c _ => hp' c, Finset.sum_ite_eq' Finset.univ c0, if_pos (Finset.mem_univ _)]
  have hsabs : ∑ c, |(w i c).val * (x p c).val| = |(z : ℝ)| * (2:ℝ) ^ e := by
    rw [Finset.sum_congr rfl fun c _ => by rw [hp' c, apply_ite (fun t => |t|), abs_zero],
      Finset.sum_ite_eq' Finset.univ c0, if_pos (Finset.mem_univ _), abs_mul,
      abs_of_pos (show (0:ℝ) < (2:ℝ) ^ e by positivity)]
  have hz' : |(z : ℝ)| ≤ (2:ℝ) ^ (24:ℤ) := by
    have h1 : ((|z| : ℤ) : ℝ) ≤ 256 := by exact_mod_cast hz
    rw [Int.cast_abs] at h1
    exact h1.trans (by norm_num)
  have hr := hK.lin_exact24 w x p i hsh hwf hx e he
    (fun c => by
      by_cases h : c = c0
      · subst h; exact hnrm
      · left; exact hp c h)
    (fun c => by
      rw [hp' c]; split_ifs
      · exact ⟨z, rfl⟩
      · exact ⟨0, by simp⟩)
    (by rw [hsabs]; exact mul_le_mul_of_nonneg_right hz' (by positivity))
    (by
      rw [hsabs]
      calc |(z : ℝ)| * (2:ℝ) ^ e ≤ (2:ℝ) ^ (24:ℤ) * (2:ℝ) ^ (90:ℤ) :=
            mul_le_mul hz' (zpow_le_zpow_right₀ (by norm_num) he2) (by positivity) (by positivity)
        _ ≤ (2:ℝ) ^ (120:ℤ) := by rw [← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  rw [hsum] at hr
  exact ⟨hr.fin, hr.of_int z e hz (by omega) (by omega) rfl⟩

/-- **a raw key entry with one rest product**: at a row whose normalised entries vanish on the columns of v40, the key entry of
a dimension whose designed rest is the single entry b at c0 (not a v40 column) is exactly that product -/
theorem rawK_one (hK : KR3 K) {T : ℕ} (y : Fin T → Fin dq → B16) (j : Fin T) (g : Fin Gq) (hg : g.val < 4) (d : HD mq)
    (ha : ∀ c, (K.norm A11.n1 y j c).fin) (hv : ∀ c : Fin dq, c.val ∈ Q4.v40Cols → (K.norm A11.n1 y j c).val = 0)
    (c0 : Fin dq) (b : ℕ) (hs : kSpec (g.val * 128 + d.1.val * 64 + d.2.val) = [(c0.val, b)])
    (hc0 : fld TM.Look.vq40 c0.val % 32768 = 0) (z e : ℤ) (hz : |z| ≤ 256) (he : -126 ≤ e) (he2 : e ≤ 90)
    (hprod : (bv b).val * (K.norm A11.n1 y j c0).val = z * (2:ℝ) ^ e)
    (hnrm : (bv b).val * (K.norm A11.n1 y j c0).val = 0 ∨ (Nrm (bv b) ∧ Nrm (K.norm A11.n1 y j c0))) :
    (rawK K y (g, j) d).fin ∧ (rawK K y (g, j) d).val = z * (2:ℝ) ^ e := by
  have hw0 : A11.k (g, d) c0 = bv b := by
    rw [k_row g hg d c0, if_pos hc0, hs, restAt_single, if_pos rfl]
  exact lin_one hK sh_k A11.k (K.norm A11.n1 y) j (g, d) c0 (k_fin g hg d) ha
    (fun c hc => by
      rw [k_row g hg d c]
      split_ifs with h
      · rw [hs, restAt_single, if_neg (fun h' => hc (Fin.ext h'.symm)), val_zero16, zero_mul]
      · rw [hv c (v40_fld c h), mul_zero])
    z e hz he he2 (by rw [hw0]; exact hprod) (by rw [hw0]; exact hnrm)

/-- **a raw key entry without rest**: 0 at such a row -/
theorem rawK_none (hK : KR3 K) {T : ℕ} (y : Fin T → Fin dq → B16) (j : Fin T) (g : Fin Gq) (hg : g.val < 4) (d : HD mq)
    (ha : ∀ c, (K.norm A11.n1 y j c).fin) (hv : ∀ c : Fin dq, c.val ∈ Q4.v40Cols → (K.norm A11.n1 y j c).val = 0)
    (hs : kSpec (g.val * 128 + d.1.val * 64 + d.2.val) = []) :
    (rawK K y (g, j) d).fin ∧ (rawK K y (g, j) d).val = 0 :=
  lin_zero2 hK.toOk2 A11.k (K.norm A11.n1 y) j (g, d) sh_k (k_fin g hg d) ha
    (fun c => by
      rw [k_row g hg d c]
      split_ifs with h
      · rw [hs, restAt_nil, val_zero16, zero_mul]
      · rw [hv c (v40_fld c h), mul_zero])

end TM.Look.L11
