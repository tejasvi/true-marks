/-
TM.Look.L11Mark: a look-up head of layer 11 at a MARK (lemma L, part P11).  From the query of the head (a named slot, or an
empty one; `QryOK`), the key pairs of every position up to the MARK by its kind (`KK`: a MARK row, a record of a name, a YES or
GIVEN row without a record, an ordinary row; TM.Look.L11.PairsOK), the values 0 at the MARK rows and the normalised copies at
the record, the head returns the record's value (a named slot with a record of its name: `mark_pick`) or 0 (a named slot
without one: `mark_zeroN`; an empty slot: `mark_zeroE`).
Levels in dot units (TM.Look.L11Lead, section 7): against a named query the record of the name scores at least 25,350, a MARK at
most 18,600, a record of another name at most 9,950, a YES or GIVEN without a record at most 2, an ordinary row at most -480,
the current MARK at least 16,180; against an empty query the current MARK at least 30,500, a record or a YES or GIVEN at most 1,
an ordinary row at most 10,040; 200 score units are at most 2,263 dot units.
-/
import TM.Look.L11Pick

set_option maxRecDepth 100000

open scoped BigOperators
open NetSem NetSem2 B16

namespace TM.Look.L11

open Cert TM.Parse

variable {K : Kernel}

/-! ## Kinds of positions and their levels -/

/-- the kinds of positions for the keys of layer 11 -/
inductive KK
  | mark
  | rcd (n : Nm)
  | norec
  | ord

/-- the key pair centres of a kind -/
noncomputable def kkM : KK → Fin mq → ℝ
  | .mark => mM
  | .rcd n => mR n
  | .norec => fun _ => 0
  | .ord => fun _ => -2

/-- the key pair spreads of a kind -/
noncomputable def kkR : KK → Fin mq → ℝ
  | .mark => rM
  | .rcd _ => rR
  | .norec => rY
  | .ord => fun _ => 1 / 25

/-- the levels of the kinds against a named query, in dot units (a record: of another name) -/
def lvlN : KK → ℝ
  | .mark => 18600
  | .rcd _ => 9950
  | .norec => 2
  | .ord => -480

/-- the levels of the kinds against an empty query, in dot units -/
def lvlE : KK → ℝ
  | .mark => 0
  | .rcd _ => 1
  | .norec => 1
  | .ord => 10040

/-- the query of head h at p: finite entries of size at most 2^40, both halves of pair i equal to qv i -/
structure QryOK (K : Kernel) {T : ℕ} (y : Fin T → Fin dq → B16) (h : Fin Hq) (p : Fin T) (qv : Fin mq → ℝ) : Prop where
  bd : ∀ d, (qryN K y (h, p) d).fin ∧ |(qryN K y (h, p) d).val| ≤ (2:ℝ) ^ (40:ℤ)
  pr : pr (qryN K y (h, p)) = fun i => (qv i : ℂ) * ⟨1, 1⟩

/-- the query of a named slot at a MARK -/
theorem qry_named (hK : KR3 K) {T : ℕ} (x y : Fin T → Fin dq → B16) (p : Fin T) {pl : Option (TM.System1.Line Nm)}
    (hP : ParseRow pl (x p)) (hM : Mark10 (x p) (y p)) (f : Fin 14) (n : Nm)
    (hcode : ∀ b : Fin 22, at' (x p) (cCode f b) = sv (codeBit n b)) : QryOK K y (hF f) p (qvN n) := by
  have hq := qryN_named hK x y p hP hM f n hcode
  refine ⟨fun d => ⟨(hq d).1, ?_⟩, ?_⟩
  · rw [(hq d).2]; unfold qN sgnB; split_ifs <;> norm_num
  · funext i
    exact pr_q11 _ (qvN n) (fun i => (hq (0, i)).2) (fun i => (hq (1, i)).2) i

/-- the query of an empty slot at a MARK -/
theorem qry_empty (hK : KR3 K) {T : ℕ} (x y : Fin T → Fin dq → B16) (p : Fin T) {pl : Option (TM.System1.Line Nm)}
    (hP : ParseRow pl (x p)) (hM : Mark10 (x p) (y p)) (f : Fin 14)
    (hcode : ∀ b : Fin 22, at' (x p) (cCode f b) = 0) : QryOK K y (hF f) p qvE := by
  have hq := qryN_empty hK x y p hP hM f hcode
  refine ⟨fun d => ⟨(hq d).1, ?_⟩, ?_⟩
  · rw [(hq d).2]; unfold qE; split_ifs <;> norm_num
  · funext i
    exact pr_q11 _ qvE (fun i => (hq (0, i)).2) (fun i => (hq (1, i)).2) i

/-! ## Main term plus total, by kind -/

theorem U_mark (n : Nm) (d : ℕ) (hd : d < 4096) :
    ∑ i, qvN n i * kkM .mark i * Real.cos ((d : ℝ) * theta 1000000 mq i) +
      ∑ i, totTerm |qvN n i| |kkM .mark i| (kkR .mark i) ≤ lvlN .mark := by
  show ∑ i, qvN n i * mM i * Real.cos ((d : ℝ) * theta 1000000 mq i) + ∑ i, totTerm |qvN n i| |mM i| (rM i) ≤ 18600
  rw [main_NM n d]
  have h1 := tot_NM n
  have h2 := lv_markN d hd
  linarith

theorem U_rec (hCD : CodeDist) (n n' : Nm) (hnn : n ≠ n') (d : ℕ) (hd : d < 4096) (hd1 : 1 ≤ d) :
    ∑ i, qvN n i * kkM (.rcd n') i * Real.cos ((d : ℝ) * theta 1000000 mq i) +
      ∑ i, totTerm |qvN n i| |kkM (.rcd n') i| (kkR (.rcd n') i) ≤ lvlN (.rcd n') := by
  show ∑ i, qvN n i * mR n' i * Real.cos ((d : ℝ) * theta 1000000 mq i) + ∑ i, totTerm |qvN n i| |mR n' i| (rR i) ≤ 9950
  rw [main_NR n n' d]
  have h1 := tot_NR n n'
  have h2 := lv_other hCD n n' hnn d hd hd1
  linarith

theorem U_norec (n : Nm) (d : ℕ) :
    ∑ i, qvN n i * kkM .norec i * Real.cos ((d : ℝ) * theta 1000000 mq i) +
      ∑ i, totTerm |qvN n i| |kkM .norec i| (kkR .norec i) ≤ lvlN .norec := by
  show ∑ i, qvN n i * (0:ℝ) * Real.cos ((d : ℝ) * theta 1000000 mq i) + ∑ i, totTerm |qvN n i| |(0:ℝ)| (rY i) ≤ 2
  simp only [mul_zero, zero_mul, Finset.sum_const_zero, zero_add]
  exact tot_NY n

theorem U_ord (hCW : CodeWeight) (n : Nm) (d : ℕ) (hd : d < 4096) (hd1 : 1 ≤ d) :
    ∑ i, qvN n i * kkM .ord i * Real.cos ((d : ℝ) * theta 1000000 mq i) +
      ∑ i, totTerm |qvN n i| |kkM .ord i| (kkR .ord i) ≤ lvlN .ord := by
  show ∑ i, qvN n i * (-2) * Real.cos ((d : ℝ) * theta 1000000 mq i) + ∑ i, totTerm |qvN n i| |(-2:ℝ)| (1 / 25) ≤ -480
  rw [main_NO n d]
  have h1 := tot_NO n
  have h2 := lv_ordN hCW n d hd hd1
  linarith

theorem L_rec (n : Nm) (d : ℕ) (hd : d < 4096) (hd1 : 1 ≤ d) :
    25350 ≤ ∑ i, qvN n i * kkM (.rcd n) i * Real.cos ((d : ℝ) * theta 1000000 mq i) -
      ∑ i, totTerm |qvN n i| |kkM (.rcd n) i| (kkR (.rcd n) i) := by
  show 25350 ≤ ∑ i, qvN n i * mR n i * Real.cos ((d : ℝ) * theta 1000000 mq i) - ∑ i, totTerm |qvN n i| |mR n i| (rR i)
  rw [main_NR n n d]
  have h1 := tot_NR n n
  have h2 := lv_rec n d hd hd1
  linarith

theorem L_mark0N (n : Nm) :
    16180 ≤ ∑ i, qvN n i * kkM .mark i * Real.cos (((0 : ℕ) : ℝ) * theta 1000000 mq i) -
      ∑ i, totTerm |qvN n i| |kkM .mark i| (kkR .mark i) := by
  show 16180 ≤ ∑ i, qvN n i * mM i * Real.cos (((0 : ℕ) : ℝ) * theta 1000000 mq i) - ∑ i, totTerm |qvN n i| |mM i| (rM i)
  rw [main_NM n 0]
  have h1 := tot_NM n
  have h2 := lv_mark0N
  linarith

theorem U_recE (n' : Nm) (d : ℕ) :
    ∑ i, qvE i * kkM (.rcd n') i * Real.cos ((d : ℝ) * theta 1000000 mq i) +
      ∑ i, totTerm |qvE i| |kkM (.rcd n') i| (kkR (.rcd n') i) ≤ lvlE (.rcd n') := by
  show ∑ i, qvE i * mR n' i * Real.cos ((d : ℝ) * theta 1000000 mq i) + ∑ i, totTerm |qvE i| |mR n' i| (rR i) ≤ 1
  rw [main_ER n' d, zero_add]
  exact tot_ER n'

theorem U_norecE (d : ℕ) :
    ∑ i, qvE i * kkM .norec i * Real.cos ((d : ℝ) * theta 1000000 mq i) +
      ∑ i, totTerm |qvE i| |kkM .norec i| (kkR .norec i) ≤ lvlE .norec := by
  show ∑ i, qvE i * (0:ℝ) * Real.cos ((d : ℝ) * theta 1000000 mq i) + ∑ i, totTerm |qvE i| |(0:ℝ)| (rY i) ≤ 1
  simp only [mul_zero, zero_mul, Finset.sum_const_zero, zero_add]
  exact tot_EY

theorem U_ordE (d : ℕ) :
    ∑ i, qvE i * kkM .ord i * Real.cos ((d : ℝ) * theta 1000000 mq i) +
      ∑ i, totTerm |qvE i| |kkM .ord i| (kkR .ord i) ≤ lvlE .ord := by
  show ∑ i, qvE i * (-2) * Real.cos ((d : ℝ) * theta 1000000 mq i) + ∑ i, totTerm |qvE i| |(-2:ℝ)| (1 / 25) ≤ 10040
  rw [main_EO d]
  have h1 := tot_EO
  have h2 := lv_ordE d
  linarith

theorem L_mark0E :
    30500 ≤ ∑ i, qvE i * kkM .mark i * Real.cos (((0 : ℕ) : ℝ) * theta 1000000 mq i) -
      ∑ i, totTerm |qvE i| |kkM .mark i| (kkR .mark i) := by
  show 30500 ≤ ∑ i, qvE i * mM i * Real.cos (((0 : ℕ) : ℝ) * theta 1000000 mq i) - ∑ i, totTerm |qvE i| |mM i| (rM i)
  rw [main_EM 0]
  have h1 := tot_EM
  have h2 := lv_mark0E
  linarith

theorem sz_kindN (n : Nm) (c : KK) : ∑ i, szTerm |qvN n i| |kkM c i| (kkR c i) ≤ 40000 := by
  cases c with
  | mark => exact sz_NM n
  | rcd n' => exact sz_NR n n'
  | norec => exact sz_NY n
  | ord => exact sz_NO n

theorem sz_kindE (c : KK) : ∑ i, szTerm |qvE i| |kkM c i| (kkR c i) ≤ 40000 := by
  cases c with
  | mark => exact sz_EM
  | rcd n' => exact sz_ER n'
  | norec => exact sz_EY
  | ord => exact sz_EO

/-! ## Sizes, floors and levels at a MARK -/

theorem size_at (hK : KR3 K) {T : ℕ} (hT : T ≤ 4096) (y : Fin T → Fin dq → B16) (h : Fin Hq) (g : Fin Gq) (p j : Fin T)
    (hjp : j ≤ p) (qv : Fin mq → ℝ) (hQ : QryOK K y h p qv) {m r : Fin mq → ℝ} (hP : PairsOK K y g j m r)
    (hsz : ∑ i, szTerm |qv i| |m i| (r i) ≤ 40000) :
    ∑ f, |(K.qRows A11 (K.norm A11.n1 y) h p f).val * (K.kRows A11 (K.norm A11.n1 y) g j f).val| ≤
      4096 * Real.sqrt (Fintype.card (HD mq)) :=
  ((sc_up hK hT y h g p j hjp qv hQ.bd hQ.pr hP _ le_rfl).2.trans hsz).trans size_ok

theorem lead_of {a b : ℝ} (h : a + 2263 ≤ b) : a / Real.sqrt 128 + 200 ≤ b / Real.sqrt 128 := by
  have hs : 0 < Real.sqrt 128 := by positivity
  have h2 := lead200
  rw [div_add' _ _ _ hs.ne']
  exact div_le_div_of_nonneg_right (by linarith) hs.le

theorem dist_lt {T : ℕ} (hT : T ≤ 4096) (p j : Fin T) : (p.val - j.val : ℕ) < 4096 := by
  have := p.isLt; omega

theorem dist_pos {T : ℕ} (p j : Fin T) (hjp : j ≤ p) (hne : j ≠ p) : 1 ≤ (p.val - j.val : ℕ) := by
  have : j.val < p.val := lt_of_le_of_ne hjp (fun e => hne (Fin.ext e))
  omega

/-! ## The three ways a look-up head ends at a MARK -/

/-- **a named slot with a record of its name**: the head returns the record's value -/
theorem mark_pick (hK : KR3 K) {T : ℕ} (hT : T ≤ 4096) (y : Fin T → Fin dq → B16)
    (hall : ∀ j c, (y j c).fin ∧ |(y j c).val| ≤ 2 ^ 20) (grp : Fin Hq → Fin Gq) (h : Fin Hq) (hg : (grp h).val < 4)
    (p : Fin T) (n : Nm) (hQ : QryOK K y h p (qvN n)) (kd : Fin T → KK)
    (hP : ∀ j ≤ p, PairsOK K y (grp h) j (kkM (kd j)) (kkR (kd j))) (hmark0 : kd p = .mark)
    (hCD : CodeDist) (hCW : CodeWeight) (js : Fin T) (hjs : js ≤ p) (hkjs : kd js = .rcd n)
    (huniq : ∀ j ≤ p, kd j = .rcd n → j = js) (v : ℕ) (hxf : ∀ c, (K.norm A11.n1 y js c).fin)
    (hfound : at' (K.norm A11.n1 y js) (cCopy 0) = 127 / 2048)
    (hval : ∀ i < 36, at' (K.norm A11.n1 y js) (cCopy (24 + i)) = if bcdN v (i / 4) (i % 4) then 127 / 2048 else 0)
    (k : Fin 37) :
    (hd11 K grp y h p (dK k)).fin ∧ (hd11 K grp y h p (dK k)).val = recV v k.val := by
  have hvrec := vrow_rec hK grp (K.norm A11.n1 y) h hg js k hxf v hfound hval
  have hne : ∀ j, kd j ≠ .mark → j ≠ p := fun j hk e => hk (e ▸ hmark0)
  have hres := head_pick11 hK hT y hall grp h p js hjs
    (fun j hj => size_at hK hT y h (grp h) p j hj (qvN n) hQ (hP j hj) (sz_kindN n (kd j)))
    kd (fun c => lvlN c / Real.sqrt 128) (lo := 25350 / Real.sqrt 128) ?_ ?_ ?_ (dK k) ?_
  · exact ⟨hres.1, by rw [hres.2, hvrec.2]⟩
  · have hPj := hP js hjs
    rw [hkjs] at hPj
    exact sc_lo hK hT y h (grp h) p js hjs (qvN n) hQ.bd hQ.pr hPj 25350
      (L_rec n _ (dist_lt hT p js) (dist_pos p js hjs (hne js (by rw [hkjs]; simp))))
  · intro j hj hjne
    have hPj := hP j hj
    cases hk : kd j with
    | mark =>
      rw [hk] at hPj
      exact (sc_up hK hT y h (grp h) p j hj (qvN n) hQ.bd hQ.pr hPj _ (U_mark n _ (dist_lt hT p j))).1
    | rcd n' =>
      rw [hk] at hPj
      have hnn : n ≠ n' := fun e => hjne (huniq j hj (by rw [hk, e]))
      exact (sc_up hK hT y h (grp h) p j hj (qvN n) hQ.bd hQ.pr hPj _
        (U_rec hCD n n' hnn _ (dist_lt hT p j) (dist_pos p j hj (hne j (by rw [hk]; simp))))).1
    | norec =>
      rw [hk] at hPj
      exact (sc_up hK hT y h (grp h) p j hj (qvN n) hQ.bd hQ.pr hPj _ (U_norec n _)).1
    | ord =>
      rw [hk] at hPj
      exact (sc_up hK hT y h (grp h) p j hj (qvN n) hQ.bd hQ.pr hPj _
        (U_ord hCW n _ (dist_lt hT p j) (dist_pos p j hj (hne j (by rw [hk]; simp))))).1
  · intro c
    apply lead_of
    cases c <;> norm_num [lvlN]
  · unfold Nrm
    rw [hvrec.2]
    unfold recV
    split_ifs
    · right; norm_num
    · left; rfl

/-- **a named slot without a record of its name**: the head returns 0 -/
theorem mark_zeroN (hK : KR3 K) {T : ℕ} (hT : T ≤ 4096) (y : Fin T → Fin dq → B16)
    (hall : ∀ j c, (y j c).fin ∧ |(y j c).val| ≤ 2 ^ 20) (grp : Fin Hq → Fin Gq) (h : Fin Hq) (hg : (grp h).val < 4)
    (p : Fin T) (n : Nm) (hQ : QryOK K y h p (qvN n)) (kd : Fin T → KK)
    (hP : ∀ j ≤ p, PairsOK K y (grp h) j (kkM (kd j)) (kkR (kd j))) (hmark0 : kd p = .mark)
    (hCD : CodeDist) (hCW : CodeWeight) (hnone : ∀ j ≤ p, kd j ≠ .rcd n) (k : Fin 37)
    (hmz : ∀ j ≤ p, kd j = .mark → (∀ c, (K.norm A11.n1 y j c).fin) ∧ at' (K.norm A11.n1 y j) (cV k.val) = 0) :
    (hd11 K grp y h p (dK k)).fin ∧ (hd11 K grp y h p (dK k)).val = 0 := by
  have hne : ∀ j, kd j ≠ .mark → j ≠ p := fun j hk e => hk (e ▸ hmark0)
  refine head_zero11 hK hT y hall grp h p p le_rfl
    (fun j hj => size_at hK hT y h (grp h) p j hj (qvN n) hQ (hP j hj) (sz_kindN n (kd j)))
    (dK k) kd (fun c => lvlN c / Real.sqrt 128) (fun c => c = .mark) (lo := 16180 / Real.sqrt 128) ?_ ?_ ?_ ?_
  · have hPp := hP p le_rfl
    rw [hmark0] at hPp
    refine sc_lo hK hT y h (grp h) p p le_rfl (qvN n) hQ.bd hQ.pr hPp 16180 ?_
    rw [Nat.sub_self]
    exact L_mark0N n
  · intro j hj hk
    have hm := hmz j hj hk
    exact (vrow_zero hK grp (K.norm A11.n1 y) h hg j k hm.1 hm.2).2
  · intro j hj hnz
    have hPj := hP j hj
    cases hk : kd j with
    | mark => exact absurd hk hnz
    | rcd n' =>
      rw [hk] at hPj
      have hnn : n ≠ n' := fun e => hnone j hj (by rw [hk, e])
      exact (sc_up hK hT y h (grp h) p j hj (qvN n) hQ.bd hQ.pr hPj _
        (U_rec hCD n n' hnn _ (dist_lt hT p j) (dist_pos p j hj (hne j (by rw [hk]; simp))))).1
    | norec =>
      rw [hk] at hPj
      exact (sc_up hK hT y h (grp h) p j hj (qvN n) hQ.bd hQ.pr hPj _ (U_norec n _)).1
    | ord =>
      rw [hk] at hPj
      exact (sc_up hK hT y h (grp h) p j hj (qvN n) hQ.bd hQ.pr hPj _
        (U_ord hCW n _ (dist_lt hT p j) (dist_pos p j hj (hne j (by rw [hk]; simp))))).1
  · intro c hc
    apply lead_of
    cases c with
    | mark => exact absurd rfl hc
    | rcd _ => norm_num [lvlN]
    | norec => norm_num [lvlN]
    | ord => norm_num [lvlN]

/-- **an empty slot**: the head returns 0 -/
theorem mark_zeroE (hK : KR3 K) {T : ℕ} (hT : T ≤ 4096) (y : Fin T → Fin dq → B16)
    (hall : ∀ j c, (y j c).fin ∧ |(y j c).val| ≤ 2 ^ 20) (grp : Fin Hq → Fin Gq) (h : Fin Hq) (hg : (grp h).val < 4)
    (p : Fin T) (hQ : QryOK K y h p qvE) (kd : Fin T → KK)
    (hP : ∀ j ≤ p, PairsOK K y (grp h) j (kkM (kd j)) (kkR (kd j))) (hmark0 : kd p = .mark) (k : Fin 37)
    (hmz : ∀ j ≤ p, kd j = .mark → (∀ c, (K.norm A11.n1 y j c).fin) ∧ at' (K.norm A11.n1 y j) (cV k.val) = 0) :
    (hd11 K grp y h p (dK k)).fin ∧ (hd11 K grp y h p (dK k)).val = 0 := by
  refine head_zero11 hK hT y hall grp h p p le_rfl
    (fun j hj => size_at hK hT y h (grp h) p j hj qvE hQ (hP j hj) (sz_kindE (kd j)))
    (dK k) kd (fun c => lvlE c / Real.sqrt 128) (fun c => c = .mark) (lo := 30500 / Real.sqrt 128) ?_ ?_ ?_ ?_
  · have hPp := hP p le_rfl
    rw [hmark0] at hPp
    refine sc_lo hK hT y h (grp h) p p le_rfl qvE hQ.bd hQ.pr hPp 30500 ?_
    rw [Nat.sub_self]
    exact L_mark0E
  · intro j hj hk
    have hm := hmz j hj hk
    exact (vrow_zero hK grp (K.norm A11.n1 y) h hg j k hm.1 hm.2).2
  · intro j hj hnz
    have hPj := hP j hj
    cases hk : kd j with
    | mark => exact absurd hk hnz
    | rcd n' =>
      rw [hk] at hPj
      exact (sc_up hK hT y h (grp h) p j hj qvE hQ.bd hQ.pr hPj _ (U_recE n' _)).1
    | norec =>
      rw [hk] at hPj
      exact (sc_up hK hT y h (grp h) p j hj qvE hQ.bd hQ.pr hPj _ (U_norecE _)).1
    | ord =>
      rw [hk] at hPj
      exact (sc_up hK hT y h (grp h) p j hj qvE hQ.bd hQ.pr hPj _ (U_ordE _)).1
  · intro c hc
    apply lead_of
    cases c with
    | mark => exact absurd rfl hc
    | rcd _ => norm_num [lvlE]
    | norec => norm_num [lvlE]
    | ord => norm_num [lvlE]

end TM.Look.L11
