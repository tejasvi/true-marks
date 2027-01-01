/-
TM.Look.L11Stream: layer 11's look-up heads at a MARK of a text, from the stream facts (lemma L, part P11).
* `kind11`: the kind of a position for the keys: a MARK row; a YES or GIVEN row with the record (n, v) that the network writes
  there (`rcd n`) or without one (`norec`); every other row (`ord`);
* `pairs11`: the key pairs of every position by its kind, from ParseOK, Stream10, the host facts, YesRows, YesNorm and OrdKeys;
* `norm1_zero`, `mark_cV_zero`: the value columns of a MARK row are 0 after the norm;
* `head11_rec`, `head11_norec`, `head11_empty`: the head of slot f at a MARK returns the value of the record of its name, or 0
  when the slot's name has no record up to the MARK, or 0 when the slot is empty (the query as `QryOK`, from
  TM.Look.L11.qry_named / qry_empty).
-/
import TM.Look.L11Mark

set_option maxRecDepth 100000

open scoped BigOperators
open NetSem NetSem2 B16

namespace TM.Look.L11

open Cert TM.Parse

variable {K : Kernel}

/-! ## The kinds of the positions of a text -/

/-- the kind of position j of a text for the keys of layer 11 -/
def kind11 (parse : List (Fin Vq) → Option (TM.System1.Line Nm)) {T : ℕ} (ts : Fin T → Fin Vq) (j : Fin T) : KK :=
  if ts j = q4.MARK then .mark
  else if ts j = q4.YES ∨ ts j = q4.GIVEN then
    (match recAt parse ts j with
     | some (n, _) => .rcd n
     | none => .norec)
  else .ord

theorem kind11_mark {parse : List (Fin Vq) → Option (TM.System1.Line Nm)} {T : ℕ} {ts : Fin T → Fin Vq} {j : Fin T}
    (h : kind11 parse ts j = .mark) : ts j = q4.MARK := by
  by_contra hm
  unfold kind11 at h
  rw [if_neg hm] at h
  split_ifs at h with hv
  · cases hr : recAt parse ts j with
    | none => simp [hr] at h
    | some nv =>
      obtain ⟨n', v'⟩ := nv
      simp [hr] at h

theorem kind11_rcd {parse : List (Fin Vq) → Option (TM.System1.Line Nm)} {T : ℕ} {ts : Fin T → Fin Vq} {j : Fin T}
    {n : Nm} (h : kind11 parse ts j = .rcd n) :
    (ts j = q4.YES ∨ ts j = q4.GIVEN) ∧ ∃ v', recAt parse ts j = some (n, v') := by
  unfold kind11 at h
  by_cases hm : ts j = q4.MARK
  · rw [if_pos hm] at h; simp at h
  rw [if_neg hm] at h
  by_cases hv : ts j = q4.YES ∨ ts j = q4.GIVEN
  · rw [if_pos hv] at h
    refine ⟨hv, ?_⟩
    cases hr : recAt parse ts j with
    | none => simp [hr] at h
    | some nv =>
      obtain ⟨n', v'⟩ := nv
      have hn : n' = n := by simpa [hr] using h
      exact ⟨v', by rw [hn]⟩
  · rw [if_neg hv] at h; simp at h

theorem inRow_yes {host : Net Vq dq Hq Gq mq Fq} {rowE : Fin Vq → Fin dq → B16} (hY : YesRows rowE) {t : Fin Vq}
    (ht : t = q4.YES ∨ t = q4.GIVEN) : inRow host rowE t = Cert.rowE TM.Parse.PYES dq := by
  unfold inRow
  rcases ht with rfl | rfl
  · rw [if_pos (by decide)]; exact hY.1
  · rw [if_pos (by decide)]; exact hY.2

/-- **the key pairs of every position of the text by its kind** -/
theorem pairs11 (hOK : OrdKeys) (hYN : YesNorm) (hK : KR3 K) {host : Net Vq dq Hq Gq mq Fq}
    {rowE : Fin Vq → Fin dq → B16} (hHF : HostFacts host rowE) (hY : YesRows rowE)
    {parse : List (Fin Vq) → Option (TM.System1.Line Nm)} {T : ℕ} {ts : Fin T → Fin Vq} {x y : Fin T → Fin dq → B16}
    (hx : ParseOK host parse rowE ts x) (h10 : Stream10 parse ts x y) (j : Fin T) (g : Fin Gq) (hg : g.val < 4) :
    PairsOK K y g j (kkM (kind11 parse ts j)) (kkR (kind11 parse ts j)) := by
  have hall := stream10_bound hHF hx h10
  by_cases hm : ts j = q4.MARK
  · have hk : kind11 parse ts j = .mark := by unfold kind11; rw [if_pos hm]
    rw [hk]
    exact pairs_mark hK x y j (hx.marks j hm) (h10.mark j hm) g hg
  by_cases hv : ts j = q4.YES ∨ ts j = q4.GIVEN
  · have hyes : Yes10 (recAt parse ts j) (Cert.rowE TM.Parse.PYES dq) (y j) := by
      have h := h10.verd j hv
      rwa [hx.others j hm, inRow_yes hY hv] at h
    obtain ⟨hfin, hz, h10', hcp⟩ := hYN K hK y j (recAt parse ts j) hyes
    have hab : ∀ c, |(K.norm A11.n1 y j c).val| ≤ 5120 := fun c => (norm11_bd hK y hall j c).2
    cases hr : recAt parse ts j with
    | none =>
      have hk : kind11 parse ts j = .norec := by simp only [kind11, if_neg hm, if_pos hv, hr]
      rw [hk]
      rw [hr] at hcp
      exact pairs_norec hK y j g hg hfin hab hz h10' hcp
    | some nv =>
      obtain ⟨n, v⟩ := nv
      have hk : kind11 parse ts j = .rcd n := by simp only [kind11, if_neg hm, if_pos hv, hr]
      rw [hk]
      rw [hr] at hcp
      exact pairs_rec hK y j g hg hfin hab hz h10' n hcp.2.1
  · have hk : kind11 parse ts j = .ord := by unfold kind11; rw [if_neg hm, if_neg hv]
    rw [hk]
    have hY1 : ts j ≠ q4.YES := fun h => hv (Or.inl h)
    have hG1 : ts j ≠ q4.GIVEN := fun h => hv (Or.inr h)
    have hyx : y j = x j := h10.ord j hm hY1 hG1
    have hxr : x j = inRow host rowE (ts j) := hx.others j hm
    have hP : PlainRow (y j) := by rw [hyx, hxr]; exact hHF.plain (ts j) hm
    have hV : VetoMargin veto40 K40 (y j) := by rw [hyx, hxr]; exact hHF.v40 (ts j) hm hY1 hG1
    exact pairs_ord hOK hK y j hP hV g hg

/-! ## The value columns of a MARK row -/

/-- a zero entry stays 0 under layer 11's input norm -/
theorem norm1_zero (hK : KR3 K) {T : ℕ} (y : Fin T → Fin dq → B16) (j : Fin T) (c : Fin dq)
    (hall : ∀ c, (y j c).fin ∧ |(y j c).val| ≤ 2 ^ 20) (h0 : (y j c).val = 0) :
    (K.norm A11.n1 y j c).fin ∧ (K.norm A11.n1 y j c).val = 0 := by
  obtain ⟨t, ht, hr⟩ := hK.rms_ok y j sz_d (fun c => (hall c).1) (fun c => (hall c).2.trans (by norm_num)) c
  rw [h0, zero_div, abs_zero, mul_zero, sub_zero] at ht
  have ht0 : t = 0 := abs_nonpos_iff.mp ht
  rw [ht0] at hr
  have hr0 := hr.zero
  have hn1 : (A11.n1 c).fin ∧ (A11.n1 c).val = 1 := Cert.bv_one
  have hm := hK.mul_ok (fun ic : Fin T × Fin dq => A11.n1 ic.2) (fun ic => K.rms y ic.1 ic.2) (j, c) hn1.1 hr.fin (by
    show |(A11.n1 c).val * (K.rms y j c).val| ≤ (2:ℝ) ^ (120:ℤ)
    rw [hr0, mul_zero, abs_zero]; positivity)
  have hm' : IsRound ((A11.n1 c).val * (K.rms y j c).val) (K.norm A11.n1 y j c) := hm
  rw [hr0, mul_zero] at hm'
  exact ⟨hm'.fin, hm'.zero⟩

theorem cV_copy : ∀ k < 37, cV k ∈ Q4.colCopy := by decide

/-- **the value columns of a MARK row are 0 after the norm** -/
theorem mark_cV_zero (hK : KR3 K) {T : ℕ} (x y : Fin T → Fin dq → B16)
    (hall : ∀ j c, (y j c).fin ∧ |(y j c).val| ≤ 2 ^ 20) (j : Fin T) (hM : Mark10 (x j) (y j)) (k : Fin 37) :
    (∀ c, (K.norm A11.n1 y j c).fin) ∧ at' (K.norm A11.n1 y j) (cV k.val) = 0 := by
  refine ⟨fun c => (norm11_bd hK y hall j c).1, ?_⟩
  have hlt := cV_lt k.val k.isLt
  unfold at'
  rw [dif_pos hlt]
  exact (norm1_zero hK y j ⟨cV k.val, hlt⟩ (hall j) (hM.erased _ (Or.inl (cV_copy k.val k.isLt)))).2

/-! ## The heads at a MARK of a text -/

theorem grp4_lt (f : Fin 14) : (grp4 (hF f)).val < 4 := by
  show f.val / 4 < 4
  have := f.isLt
  omega

theorem kind11_p {parse : List (Fin Vq) → Option (TM.System1.Line Nm)} {T : ℕ} {ts : Fin T → Fin Vq} {p : Fin T}
    (hp : ts p = q4.MARK) : kind11 parse ts p = .mark := by
  unfold kind11; rw [if_pos hp]

/-- the value columns of every MARK row up to p are 0 after the norm -/
theorem marks_zero (hK : KR3 K) {host : Net Vq dq Hq Gq mq Fq} {rowE : Fin Vq → Fin dq → B16} (hHF : HostFacts host rowE)
    {parse : List (Fin Vq) → Option (TM.System1.Line Nm)} {T : ℕ} {ts : Fin T → Fin Vq} {x y : Fin T → Fin dq → B16}
    (hx : ParseOK host parse rowE ts x) (h10 : Stream10 parse ts x y) (p : Fin T) (k : Fin 37) :
    ∀ j ≤ p, kind11 parse ts j = .mark →
      (∀ c, (K.norm A11.n1 y j c).fin) ∧ at' (K.norm A11.n1 y j) (cV k.val) = 0 := fun j _ hk =>
  mark_cV_zero hK x y (stream10_bound hHF hx h10) j (h10.mark j (kind11_mark hk)) k

/-- **the head of a named slot with a record of its name at a MARK**: the record's value -/
theorem head11_rec (hOK : OrdKeys) (hYN : YesNorm) (hCD : CodeDist) (hCW : CodeWeight) (hK : KR3 K)
    {host : Net Vq dq Hq Gq mq Fq} {rowE : Fin Vq → Fin dq → B16} (hHF : HostFacts host rowE) (hY : YesRows rowE)
    {parse : List (Fin Vq) → Option (TM.System1.Line Nm)} {T : ℕ} {ts : Fin T → Fin Vq} {x y : Fin T → Fin dq → B16}
    (hx : ParseOK host parse rowE ts x) (h10 : Stream10 parse ts x y) (hT : T ≤ 4096)
    (p : Fin T) (hp : ts p = q4.MARK) (f : Fin 14) (n : Nm) (hQ : QryOK K y (hF f) p (qvN n))
    (js : Fin T) (hjs : js ≤ p) (hv : ts js = q4.YES ∨ ts js = q4.GIVEN) (v : ℕ) (hrec : recAt parse ts js = some (n, v))
    (huniq : ∀ q : Fin T, (ts q = q4.YES ∨ ts q = q4.GIVEN) → ∀ v', recAt parse ts q = some (n, v') → q = js)
    (k : Fin 37) :
    (hd11 K grp4 y (hF f) p (dK k)).fin ∧ (hd11 K grp4 y (hF f) p (dK k)).val = recV v k.val := by
  have hall := stream10_bound hHF hx h10
  have hg := grp4_lt f
  have hjsM : ts js ≠ q4.MARK := fun h => by
    rcases hv with h' | h'
    · rw [h'] at h; exact absurd h (by decide)
    · rw [h'] at h; exact absurd h (by decide)
  have hkjs : kind11 parse ts js = .rcd n := by simp only [kind11, if_neg hjsM, if_pos hv, hrec]
  have hyes : Yes10 (recAt parse ts js) (Cert.rowE TM.Parse.PYES dq) (y js) := by
    have h := h10.verd js hv
    rwa [hx.others js hjsM, inRow_yes hY hv] at h
  obtain ⟨hfin, -, -, hcp⟩ := hYN K hK y js _ hyes
  rw [hrec] at hcp
  refine mark_pick hK hT y hall grp4 (hF f) hg p n hQ (kind11 parse ts)
    (fun j _ => pairs11 hOK hYN hK hHF hY hx h10 j (grp4 (hF f)) hg) (kind11_p hp) hCD hCW js hjs hkjs ?_ v hfin
    hcp.1 hcp.2.2 k
  intro j _ hkj
  obtain ⟨hvj, v', hrj⟩ := kind11_rcd hkj
  exact huniq j hvj v' hrj

/-- **the head of a named slot without a record of its name up to the MARK**: 0 -/
theorem head11_norec (hOK : OrdKeys) (hYN : YesNorm) (hCD : CodeDist) (hCW : CodeWeight) (hK : KR3 K)
    {host : Net Vq dq Hq Gq mq Fq} {rowE : Fin Vq → Fin dq → B16} (hHF : HostFacts host rowE) (hY : YesRows rowE)
    {parse : List (Fin Vq) → Option (TM.System1.Line Nm)} {T : ℕ} {ts : Fin T → Fin Vq} {x y : Fin T → Fin dq → B16}
    (hx : ParseOK host parse rowE ts x) (h10 : Stream10 parse ts x y) (hT : T ≤ 4096)
    (p : Fin T) (hp : ts p = q4.MARK) (f : Fin 14) (n : Nm) (hQ : QryOK K y (hF f) p (qvN n))
    (hnone : ∀ q : Fin T, q ≤ p → (ts q = q4.YES ∨ ts q = q4.GIVEN) → ∀ v', recAt parse ts q ≠ some (n, v'))
    (k : Fin 37) :
    (hd11 K grp4 y (hF f) p (dK k)).fin ∧ (hd11 K grp4 y (hF f) p (dK k)).val = 0 := by
  have hall := stream10_bound hHF hx h10
  have hg := grp4_lt f
  refine mark_zeroN hK hT y hall grp4 (hF f) hg p n hQ (kind11 parse ts)
    (fun j _ => pairs11 hOK hYN hK hHF hY hx h10 j (grp4 (hF f)) hg) (kind11_p hp) hCD hCW ?_ k
    (marks_zero hK hHF hx h10 p k)
  intro j hj hkj
  obtain ⟨hvj, v', hrj⟩ := kind11_rcd hkj
  exact hnone j hj hvj v' hrj

/-- **the head of an empty slot at a MARK**: 0 -/
theorem head11_empty (hOK : OrdKeys) (hYN : YesNorm) (hK : KR3 K)
    {host : Net Vq dq Hq Gq mq Fq} {rowE : Fin Vq → Fin dq → B16} (hHF : HostFacts host rowE) (hY : YesRows rowE)
    {parse : List (Fin Vq) → Option (TM.System1.Line Nm)} {T : ℕ} {ts : Fin T → Fin Vq} {x y : Fin T → Fin dq → B16}
    (hx : ParseOK host parse rowE ts x) (h10 : Stream10 parse ts x y) (hT : T ≤ 4096)
    (p : Fin T) (hp : ts p = q4.MARK) (f : Fin 14) (hQ : QryOK K y (hF f) p qvE) (k : Fin 37) :
    (hd11 K grp4 y (hF f) p (dK k)).fin ∧ (hd11 K grp4 y (hF f) p (dK k)).val = 0 := by
  have hall := stream10_bound hHF hx h10
  have hg := grp4_lt f
  exact mark_zeroE hK hT y hall grp4 (hF f) hg p hQ (kind11 parse ts)
    (fun j _ => pairs11 hOK hYN hK hHF hY hx h10 j (grp4 (hF f)) hg) (kind11_p hp) k (marks_zero hK hHF hx h10 p k)

end TM.Look.L11
