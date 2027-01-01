/-
TM.Arith.G: **lemma G** of the interface (TM.Interface, version 1.3) for the arithmetic layers of the true-marks file,
`arithL = [layerOf vetoT units13, layerOf vetoT units14, layerOf vetoT units15]`.
* `out15`: layer 15 at a MARK row: u_v 2^49 on the support of u_v (v = verdict1 of the row's line and look-ups), the row
  after layer 14 off it;
* `lemmaG_arith`: on every text of the shape that ends in a MARK p, the three layers turn every stream with LookOK into one
  with DecideOK at p for the verdict of p's line and look-ups.
Rows of tokens other than MARK pass the three layers unchanged (TM.Arith.Quiet); every MARK row goes through
`out13`, `out14`, `out15`.
-/
import TM.Arith.Step15
import TM.Arith.Quiet

set_option maxRecDepth 100000

open scoped BigOperators
open B16 NetSem NetSem2

namespace TM.Arith

open TM TM.System1 TM.Arith.Data

variable {host : Net Vq dq Hq Gq mq Fq} {K : Kernel} {base : ℝ}

theorem uVec_cases (v : Verdict) (c : Fin dq) : uVec v c = 0 ∨ uVec v c = 63 ∨ uVec v c = -63 := by
  unfold uVec
  cases v <;> simp only <;> split_ifs <;> simp

theorem enc63 : encOk 63 49 = true ∧ encOk (-63) 49 = true ∧ 2 ≤ (encB 63 49).ex ∧ 2 ≤ (encB (-63) 49).ex := by
  decide +kernel

/-- **the row after layer 15 at a MARK row** -/
theorem out15 (hK : KernelRules K base host) {T : ℕ} (hT : T ≤ 4096) (x2 : Fin T → Fin dq → B16)
    (hall : ∀ i c, (x2 i c).fin ∧ |(x2 i c).val| ≤ 2 ^ 20) (j : Fin T) {pl : Option (Line Nm)} {lk : Fin 14 → Option ℕ}
    {r : Fin dq → B16} (hr : LookRow pl lk r) (hpl : LineOK pl)
    (h2 : ∀ c, (x2 j c).fin ∧ (x2 j c).val = (r c).val + ((LinZ.coef (a1list (zRow r)) c.val : ℝ) +
      (LinZ.coef (a2list (z1 (zRow r))) c.val : ℝ)) * (2:ℝ) ^ (-14:ℤ)) (c : Fin dq) :
    (K.layer host.grp (layerOf vetoT units15) x2 j c).fin ∧
      (K.layer host.grp (layerOf vetoT units15) x2 j c).val =
        if uVec (verdict1 pl lk) c = 0 then (x2 j c).val else (uVec (verdict1 pl lk) c : ℝ) * (2:ℝ) ^ (49:ℤ) := by
  have hu := units15_ok hr hpl
  have hin := markIn15 hr hpl (x2 j) h2
  have hw : outN 49 units15 (z2 (zRow r)) c.val = uVec (verdict1 pl lk) c := by
    rw [outN_a3, Sem.a3vec_chain hr hpl (zRow_code hr) c]
  obtain ⟨e1, e2, x1, x2'⟩ := enc63
  by_cases h0 : uVec (verdict1 pl lk) c = 0
  · rw [if_pos h0]
    exact mark_exact hK hu hT x2 hall j hin c (hall j c).1 (by rw [hw, h0]; simp) ((hall j c).2.trans (by norm_num))
  · rw [if_neg h0]
    have hsmall : ∀ b : B16, b.val = (uVec (verdict1 pl lk) c : ℝ) * (2:ℝ) ^ (49:ℤ) →
        |(x2 j c).val| < |b.val| / 512 ∧ |b.val| ≤ (2:ℝ) ^ (119:ℤ) := by
      intro b hb
      have hx := (hin.fin c).2
      have hu63 : |(uVec (verdict1 pl lk) c : ℝ)| = 63 := by
        rcases uVec_cases (verdict1 pl lk) c with h | h | h
        · exact absurd h h0
        · rw [h]; norm_num
        · rw [h]; norm_num
      rw [hb, abs_mul, hu63, abs_of_pos (by positivity : (0:ℝ) < (2:ℝ) ^ (49:ℤ))]
      constructor
      · have : (2:ℝ) ^ 20 < 63 * (2:ℝ) ^ (49:ℤ) / 512 := by norm_num
        linarith
      · norm_num
    rcases uVec_cases (verdict1 pl lk) c with h | h | h
    · exact absurd h h0
    · obtain ⟨hb1, hb2⟩ := encode_val 63 49 e1
      rw [h] at hsmall ⊢
      obtain ⟨hs1, hs2⟩ := hsmall _ (by rw [hb2] <;> norm_num)
      have := mark_absorb hK hu hT x2 hall j hin c hb1 x1 (by rw [hw, h, hb2] <;> norm_num) hs1 hs2
      refine ⟨this.1, ?_⟩
      rw [this.2, hb2] <;> norm_num
    · obtain ⟨hb1, hb2⟩ := encode_val (-63) 49 e2
      rw [h] at hsmall ⊢
      obtain ⟨hs1, hs2⟩ := hsmall _ (by rw [hb2] <;> norm_num)
      have := mark_absorb hK hu hT x2 hall j hin c hb1 x2' (by rw [hw, h, hb2] <;> norm_num) hs1 hs2
      refine ⟨this.1, ?_⟩
      rw [this.2, hb2] <;> norm_num

/-- **the arithmetic layers of the true-marks file** -/
def arithL : List (Layer dq Hq Gq mq Fq) := [layerOf vetoT units13, layerOf vetoT units14, layerOf vetoT units15]

theorem okParse_ok (parse : List (Fin Vq) → Option (Line Nm)) (l : List (Fin Vq)) : LineOK (okParse parse l) := by
  intro L h
  unfold okParse at h
  cases hp : parse l with
  | none => rw [hp] at h; simp at h
  | some L' =>
    rw [hp] at h
    simp only [Option.filter] at h
    split_ifs at h with h1
    · cases h; exact h1

/-- **lemma G**: on every text of the shape that ends in a MARK p, the arithmetic layers turn every stream with LookOK
into one with DecideOK at p for the verdict of p's line and its look-ups -/
theorem lemmaG_arith {Env : Type} (host : Net Vq dq Hq Gq mq Fq) (base : ℝ) (parse : List (Fin Vq) → Option (Line Nm))
    (R : RuleSystem Vq Nm ℕ Env) (rowE : Fin Vq → Fin dq → B16) : LemmaG host base parse R arithL rowE := by
  intro _hHF K hK T ts p _hp hsh hpm x hlook
  have hT : T ≤ 4096 := hsh.1
  have hpl : ∀ i : Fin T, LineOK (okParse parse (lineAt q4 ts i.val)) := fun i => okParse_ok parse _
  set x1 := K.layer host.grp (layerOf vetoT units13) x with hx1
  set x2 := K.layer host.grp (layerOf vetoT units14) x1 with hx2
  set x3 := K.layer host.grp (layerOf vetoT units15) x2 with hx3
  have hrun : runLayers host K arithL x = x3 := rfl
  rw [hrun]
  -- the input stream
  have hall0 : ∀ i c, (x i c).fin ∧ |(x i c).val| ≤ 2 ^ 20 := by
    intro i c
    by_cases hm : ts i = q4.MARK
    · have := lr_small (hlook.marks i hm) c
      exact ⟨this.1, this.2.trans (by norm_num)⟩
    · have hp' := hlook.plainRows i hm
      exact ⟨hp'.fin c, hp'.size c⟩
  -- layer 13
  have hq1 : ∀ i, ts i ≠ q4.MARK → x1 i = x i := fun i hm =>
    quiet13 host K hK hT x hall0 i (hlook.plainRows i hm)
  have hm1 : ∀ i (hm : ts i = q4.MARK) (c : Fin dq), (x1 i c).fin ∧
      (x1 i c).val = (x i c).val + (LinZ.coef (a1list (zRow (x i))) c.val : ℝ) * (2:ℝ) ^ (-14:ℤ) :=
    fun i hm c => out13 hK hT x hall0 i (hlook.marks i hm) (hpl i) c
  have hall1 : ∀ i c, (x1 i c).fin ∧ |(x1 i c).val| ≤ 2 ^ 20 := by
    intro i c
    by_cases hm : ts i = q4.MARK
    · exact (markIn14 (hlook.marks i hm) (hpl i) (x1 i) (hm1 i hm)).fin c
    · rw [hq1 i hm]; exact hall0 i c
  -- layer 14
  have hq2 : ∀ i, ts i ≠ q4.MARK → x2 i = x i := fun i hm => by
    have h := quiet14 host K hK hT x1 hall1 i (by rw [hq1 i hm]; exact hlook.plainRows i hm)
    calc x2 i = K.layer host.grp (layerOf vetoT units14) x1 i := rfl
      _ = x1 i := h
      _ = x i := hq1 i hm
  have hm2 : ∀ i (hm : ts i = q4.MARK) (c : Fin dq), (x2 i c).fin ∧
      (x2 i c).val = (x i c).val + ((LinZ.coef (a1list (zRow (x i))) c.val : ℝ) +
        (LinZ.coef (a2list (z1 (zRow (x i)))) c.val : ℝ)) * (2:ℝ) ^ (-14:ℤ) := by
    intro i hm c
    obtain ⟨h1, h2⟩ := out14 hK hT x1 hall1 i (hlook.marks i hm) (hpl i) (hm1 i hm) c
    refine ⟨h1, ?_⟩
    rw [h2, (hm1 i hm c).2]
    ring
  have hall2 : ∀ i c, (x2 i c).fin ∧ |(x2 i c).val| ≤ 2 ^ 20 := by
    intro i c
    by_cases hm : ts i = q4.MARK
    · exact (markIn15 (hlook.marks i hm) (hpl i) (x2 i) (hm2 i hm)).fin c
    · rw [hq2 i hm]; exact hall0 i c
  -- layer 15
  have hq3 : ∀ i, ts i ≠ q4.MARK → x3 i = x i := fun i hm => by
    have h := quiet15 host K hK hT x2 hall2 i (by rw [hq2 i hm]; exact hlook.plainRows i hm)
    calc x3 i = K.layer host.grp (layerOf vetoT units15) x2 i := rfl
      _ = x2 i := h
      _ = x i := hq2 i hm
  have hm3 : ∀ i (hm : ts i = q4.MARK) (c : Fin dq), (x3 i c).fin ∧
      (x3 i c).val = if uVec (verdict1 (okParse parse (lineAt q4 ts i.val)) (lookupsAt parse R ts i.val)) c = 0
        then (x2 i c).val
        else (uVec (verdict1 (okParse parse (lineAt q4 ts i.val)) (lookupsAt parse R ts i.val)) c : ℝ) *
          (2:ℝ) ^ (49:ℤ) :=
    fun i hm c => out15 hK hT x2 hall2 i (hlook.marks i hm) (hpl i) (hm2 i hm) c
  have hexp : (Q4.markExp : ℤ) = 49 := by decide
  refine ⟨?_, ?_, ?_⟩
  · intro i c
    by_cases hm : ts i = q4.MARK
    · obtain ⟨h1, h2⟩ := hm3 i hm c
      refine ⟨h1, ?_⟩
      rw [h2]
      split_ifs with h0
      · exact (hall2 i c).2.trans (by norm_num)
      · rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < (2:ℝ) ^ (49:ℤ))]
        have hu : |(uVec (verdict1 (okParse parse (lineAt q4 ts i.val)) (lookupsAt parse R ts i.val)) c : ℝ)| ≤ 63 := by
          rcases uVec_cases (verdict1 (okParse parse (lineAt q4 ts i.val)) (lookupsAt parse R ts i.val)) c with
            h | h | h <;> rw [h] <;> norm_num
        have h49 : (0:ℝ) < (2:ℝ) ^ (49:ℤ) := by positivity
        have : (2:ℝ) ^ (49:ℤ) = 2 ^ 49 := by norm_num
        rw [this] at h49 ⊢
        nlinarith
    · rw [hq3 i hm]
      exact ⟨(hall0 i c).1, (hall0 i c).2.trans (by norm_num)⟩
  · intro c hc
    obtain ⟨_, h2⟩ := hm3 p hpm c
    rw [h2, if_neg hc, hexp]
  · intro c hc
    obtain ⟨_, h2⟩ := hm3 p hpm c
    rw [h2, if_pos hc]
    exact (hall2 p c).2.trans (by norm_num)

end TM.Arith

#print axioms TM.Arith.lemmaG_arith
