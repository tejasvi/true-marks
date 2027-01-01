/-
TM.Look.L11Pick: the values of layer 11's look-up heads and the two ways a head ends at a MARK (lemma L, part P11).
* `vrow_val`: the value of head h (its group below 4) at dimension k < 37 of a position is the normalised entry of the value
  column `cV k` there (copy_found for k = 0, the value copy k - 1 for k = 1..36), exactly, when that entry is a whole multiple
  z 2^e (|z| <= 256, -126 <= e <= 90) and 0 or at least 2^-126 in size;
* `vrow_rec`: at a row whose normalised copies are those of the record (n, v) (TM.Look.L11.YesNorm): 127/2048 at k = 0 and at
  the set BCD bits of v, 0 at the others;
* `vrow_zero`: at a row whose value column is 0 after the norm (a MARK row): 0;
* `head_pick11` / `head_zero11`: TM.Look.attn_pick_of_kinds / attn_zero_of_kinds for the heads of layer 11 (hd11).
-/
import TM.Look.L11Kinds

set_option maxRecDepth 100000

open scoped BigOperators
open NetSem NetSem2 B16

namespace TM.Look.L11

open Cert TM.Parse

variable {K : Kernel}

/-! ## The value rows -/

/-- the value column of dimension k (k < 37) of a look-up head: copy_found, then the 36 value copies -/
def cV (k : ℕ) : ℕ := if k = 0 then cCopy 0 else cCopy (24 + (k - 1))

theorem cCopy_lt : ∀ i < 60, cCopy i < 2560 := by decide

theorem cV_lt (k : ℕ) (hk : k < 37) : cV k < dq := by
  unfold cV
  split_ifs
  · exact cCopy_lt 0 (by norm_num)
  · exact cCopy_lt _ (by omega)

theorem vSpec_at (g k : ℕ) (hg : g < 4) (hk : k < 37) : vSpec (g * 128 + k) = [(cV k, 0x3f80)] := by
  unfold vSpec cV
  have h1 : (g * 128 + k) / 128 = g := by omega
  have h2 : (g * 128 + k) % 128 = k := by omega
  rw [h1, h2, if_pos ⟨hg, hk⟩]
  split_ifs <;> rfl

/-- the value row of group g < 4 at dimension k < 37: the single entry 1 at the column cV k -/
theorem v_row11 (g : Fin Gq) (hg : g.val < 4) (k : Fin 37) (c : Fin dq) :
    A11.v (g, dK k) c = if cV k.val = c.val then bv 0x3f80 else 0#16 := by
  show bv (entryBits B.v TM.Look.vq40 (flatQ (g, dK k)) c.val) = _
  rw [v_entry]
  have hf : flatQ (g, dK k) = g.val * 128 + k.val := by
    show g.val * 128 + 0 * 64 + k.val = _
    ring
  rw [hf, vSpec_at g.val k.val hg k.isLt, restAt_single]

theorem bv_one_val : (bv 0x3f80).fin ∧ (bv 0x3f80).val = 1 := Cert.bv_one

/-- **the value of a head at a position**: the normalised entry of its value column, exactly -/
theorem vrow_val (hK : KR3 K) (grp : Fin Hq → Fin Gq) {T : ℕ} (xn : Fin T → Fin dq → B16) (h : Fin Hq)
    (hg : (grp h).val < 4) (j : Fin T) (k : Fin 37) (hx : ∀ c, (xn j c).fin) (z e : ℤ) (hz : |z| ≤ 256) (he : -126 ≤ e)
    (he2 : e ≤ 90) (hval : at' (xn j) (cV k.val) = z * (2:ℝ) ^ e)
    (hnrm : at' (xn j) (cV k.val) = 0 ∨ (2:ℝ) ^ (-126:ℤ) ≤ |at' (xn j) (cV k.val)|) :
    (K.vRows grp A11 xn h j (dK k)).fin ∧ (K.vRows grp A11 xn h j (dK k)).val = z * (2:ℝ) ^ e := by
  have hlt := cV_lt k.val k.isLt
  set c0 : Fin dq := ⟨cV k.val, hlt⟩ with hc0
  have hat : at' (xn j) (cV k.val) = (xn j c0).val := by unfold at'; rw [dif_pos hlt]
  have h1 := bv_one_val
  show (K.lin A11.v xn j (grp h, dK k)).fin ∧ (K.lin A11.v xn j (grp h, dK k)).val = _
  refine lin_single hK sh_k A11.v xn j (grp h, dK k) c0 (wb := bv 0x3f80) (fun c => ?_) h1.1 hx z e hz he he2 ?_ ?_
  · rw [v_row11 (grp h) hg k c]
    by_cases hcc : c = c0
    · rw [if_pos hcc, if_pos (by rw [hcc])]
    · rw [if_neg hcc, if_neg (fun h' => hcc (Fin.ext h'.symm))]
  · rw [h1.2, one_mul, ← hat]; exact hval
  · rcases hnrm with h0 | h0
    · left; rw [h1.2, one_mul, ← hat, h0]
    · right
      refine ⟨Or.inr (by rw [h1.2]; norm_num), Or.inr ?_⟩
      rw [← hat]; exact h0

/-- the value at a record row: 127/2048 at copy_found and at the set BCD bits of v, 0 at the others -/
noncomputable def recV (v : ℕ) (k : ℕ) : ℝ := if k = 0 ∨ bcdN v ((k - 1) / 4) ((k - 1) % 4) = true then 127 / 2048 else 0

/-- **the value of a head at a record row** (the normalised copies of YesNorm) -/
theorem vrow_rec (hK : KR3 K) (grp : Fin Hq → Fin Gq) {T : ℕ} (xn : Fin T → Fin dq → B16) (h : Fin Hq)
    (hg : (grp h).val < 4) (j : Fin T) (k : Fin 37) (hx : ∀ c, (xn j c).fin) (v : ℕ)
    (hfound : at' (xn j) (cCopy 0) = 127 / 2048)
    (hval : ∀ i < 36, at' (xn j) (cCopy (24 + i)) = if bcdN v (i / 4) (i % 4) then 127 / 2048 else 0) :
    (K.vRows grp A11 xn h j (dK k)).fin ∧ (K.vRows grp A11 xn h j (dK k)).val = recV v k.val := by
  have hcv : at' (xn j) (cV k.val) = recV v k.val := by
    unfold cV recV
    by_cases hk0 : k.val = 0
    · rw [if_pos hk0, if_pos (Or.inl hk0), hfound]
    · rw [if_neg hk0, hval (k.val - 1) (by have := k.isLt; omega)]
      by_cases hb : bcdN v ((k.val - 1) / 4) ((k.val - 1) % 4) = true
      · rw [if_pos hb, if_pos (Or.inr hb)]
      · rw [if_neg hb, if_neg (by rintro (h' | h'); exact hk0 h'; exact hb h')]
  unfold recV at hcv ⊢
  split_ifs at hcv ⊢ with hc
  · have := vrow_val hK grp xn h hg j k hx 127 (-11) (by norm_num) (by norm_num) (by norm_num)
      (by rw [hcv]; norm_num) (Or.inr (by rw [hcv]; norm_num))
    refine ⟨this.1, by rw [this.2]; norm_num⟩
  · have := vrow_val hK grp xn h hg j k hx 0 0 (by norm_num) (by norm_num) (by norm_num)
      (by rw [hcv]; norm_num) (Or.inl hcv)
    refine ⟨this.1, by rw [this.2]; norm_num⟩

/-- **the value of a head at a row whose value column is 0 after the norm** (a MARK row) -/
theorem vrow_zero (hK : KR3 K) (grp : Fin Hq → Fin Gq) {T : ℕ} (xn : Fin T → Fin dq → B16) (h : Fin Hq)
    (hg : (grp h).val < 4) (j : Fin T) (k : Fin 37) (hx : ∀ c, (xn j c).fin) (h0 : at' (xn j) (cV k.val) = 0) :
    (K.vRows grp A11 xn h j (dK k)).fin ∧ (K.vRows grp A11 xn h j (dK k)).val = 0 := by
  have := vrow_val hK grp xn h hg j k hx 0 0 (by norm_num) (by norm_num) (by norm_num) (by rw [h0]; norm_num) (Or.inl h0)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

/-! ## The two ways a head of layer 11 ends -/

/-- **a head with a record**: the record js scores at least lo, every other position up to the MARK p at most the level of its
kind, every level 200 below lo: the head returns the record's value -/
theorem head_pick11 (hK : KR3 K) {T : ℕ} (hT : T ≤ 4096) (y : Fin T → Fin dq → B16)
    (hall : ∀ j c, (y j c).fin ∧ |(y j c).val| ≤ 2 ^ 20) (grp : Fin Hq → Fin Gq) (h : Fin Hq) (p js : Fin T) (hjs : js ≤ p)
    (hsize : ∀ j ≤ p, ∑ f, |(K.qRows A11 (K.norm A11.n1 y) h p f).val * (K.kRows A11 (K.norm A11.n1 y) (grp h) j f).val| ≤
      4096 * Real.sqrt (Fintype.card (HD mq)))
    {C : Type} (kind : Fin T → C) (lvl : C → ℝ) {lo : ℝ}
    (hlo : lo ≤ score (K.qRows A11 (K.norm A11.n1 y) h p) (K.kRows A11 (K.norm A11.n1 y) (grp h) js))
    (hup : ∀ j ≤ p, j ≠ js → score (K.qRows A11 (K.norm A11.n1 y) h p) (K.kRows A11 (K.norm A11.n1 y) (grp h) j) ≤
      lvl (kind j))
    (hlead : ∀ c, lvl c + 200 ≤ lo) (f : HD mq) (hv : Nrm (K.vRows grp A11 (K.norm A11.n1 y) h js f)) :
    (hd11 K grp y h p f).fin ∧ (hd11 K grp y h p f).val = (K.vRows grp A11 (K.norm A11.n1 y) h js f).val :=
  attn_pick_of_kinds hK (headOK11 hK hT y hall grp) h p js hjs hsize kind lvl hlo hup hlead f hv

/-- **a head without a record**: the reference p0 up to the MARK p scores at least lo, every position up to p whose kind is
not a zero kind at most the level of its kind, 200 below lo; the positions of a zero kind have the value 0: the head returns 0 -/
theorem head_zero11 (hK : KR3 K) {T : ℕ} (hT : T ≤ 4096) (y : Fin T → Fin dq → B16)
    (hall : ∀ j c, (y j c).fin ∧ |(y j c).val| ≤ 2 ^ 20) (grp : Fin Hq → Fin Gq) (h : Fin Hq) (p p0 : Fin T) (hp0 : p0 ≤ p)
    (hsize : ∀ j ≤ p, ∑ f, |(K.qRows A11 (K.norm A11.n1 y) h p f).val * (K.kRows A11 (K.norm A11.n1 y) (grp h) j f).val| ≤
      4096 * Real.sqrt (Fintype.card (HD mq)))
    (f : HD mq) {C : Type} (kind : Fin T → C) (lvl : C → ℝ) (zeroKind : C → Prop) {lo : ℝ}
    (hlo : lo ≤ score (K.qRows A11 (K.norm A11.n1 y) h p) (K.kRows A11 (K.norm A11.n1 y) (grp h) p0))
    (hzero : ∀ j ≤ p, zeroKind (kind j) → (K.vRows grp A11 (K.norm A11.n1 y) h j f).val = 0)
    (hup : ∀ j ≤ p, ¬ zeroKind (kind j) →
      score (K.qRows A11 (K.norm A11.n1 y) h p) (K.kRows A11 (K.norm A11.n1 y) (grp h) j) ≤ lvl (kind j))
    (hlead : ∀ c, ¬ zeroKind c → lvl c + 200 ≤ lo) :
    (hd11 K grp y h p f).fin ∧ (hd11 K grp y h p f).val = 0 :=
  attn_zero_of_kinds hK (headOK11 hK hT y hall grp) h p p0 hp0 hsize f kind lvl zeroKind hlo hzero hup hlead

end TM.Look.L11
