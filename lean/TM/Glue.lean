/-
TM.Glue: the glue between the four lemmas of TM.Interface and Statement.lean's specification of the compiler (not frozen).
Proven here: `glueLookUp : GlueLookUp ...`, `glueGate : GlueGate ...`, `glueCorrect : GlueCorrect ...`.
-/
import TM.Interface

open NetSem NetSem2 TM.System1

namespace TM

variable {V : ℕ}

/-! ## 1. The text up to a position -/

/-- the positions of the line breaks before j, as whole numbers -/
theorem lastBreak_eq_range (Fm : Format V) {T : ℕ} (ts : Fin T → Fin V) (j : ℕ) :
    lastBreak Fm ts j = ((List.range T).filter fun i =>
      decide (i < j) && (if h : i < T then Fm.brk (ts ⟨i, h⟩) else false)).getLast? := by
  unfold lastBreak
  rw [← List.getLast?_map]
  congr 1
  rw [← List.map_coe_finRange_eq_range, List.filter_map]
  congr 1
  apply List.filter_congr
  intro i _
  simp [i.isLt]

/-- the filter of a range by a test that fails from j on is the filter of the range up to j -/
theorem filter_range_cut (Q : ℕ → Bool) {j T : ℕ} (hj : j ≤ T) (hQ : ∀ i, j ≤ i → Q i = false) :
    (List.range T).filter Q = (List.range j).filter Q := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [List.range_add, List.filter_append]
  have : (List.map (fun x => j + x) (List.range k)).filter Q = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    simp only [List.mem_map, List.mem_range] at hx
    obtain ⟨y, _, rfl⟩ := hx
    simp [hQ (j + y) (by omega)]
  rw [this, List.append_nil]

/-- **the last line break before j depends only on the tokens before j** -/
theorem lastBreak_congr (Fm : Format V) {T T' : ℕ} (ts : Fin T → Fin V) (ts' : Fin T' → Fin V) (j : ℕ) (hj : j ≤ T)
    (hj' : j ≤ T') (h : ∀ i (hi : i < j), ts ⟨i, by omega⟩ = ts' ⟨i, by omega⟩) : lastBreak Fm ts j = lastBreak Fm ts' j := by
  rw [lastBreak_eq_range, lastBreak_eq_range]
  rw [filter_range_cut _ hj (fun i hi => by simp; omega), filter_range_cut _ hj' (fun i hi => by simp; omega)]
  congr 1
  apply List.filter_congr
  intro i hi
  rw [List.mem_range] at hi
  simp only [hi, decide_true, Bool.true_and, show i < T by omega, show i < T' by omega, dite_true]
  rw [h i hi]

/-- the first j tokens as a list depend only on the tokens before j -/
theorem take_ofFn_congr {T T' : ℕ} (ts : Fin T → Fin V) (ts' : Fin T' → Fin V) (j : ℕ) (hj : j ≤ T) (hj' : j ≤ T')
    (h : ∀ i (hi : i < j), ts ⟨i, by omega⟩ = ts' ⟨i, by omega⟩) : (List.ofFn ts).take j = (List.ofFn ts').take j := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [List.getElem_take, List.getElem_ofFn]
    simp at h1
    exact h i (by omega)

/-- **the line of j depends only on the tokens before j** -/
theorem lineAt_congr (Fm : Format V) {T T' : ℕ} (ts : Fin T → Fin V) (ts' : Fin T' → Fin V) (j : ℕ) (hj : j ≤ T)
    (hj' : j ≤ T') (h : ∀ i (hi : i < j), ts ⟨i, by omega⟩ = ts' ⟨i, by omega⟩) : lineAt Fm ts j = lineAt Fm ts' j := by
  unfold lineAt
  rw [take_ofFn_congr ts ts' j hj hj' h, lastBreak_congr Fm ts ts' j hj hj' h]

/-- **the records before n depend only on the tokens before n** -/
theorem recordsBefore_congr (Fm : Format V) {T T' : ℕ} (ts : Fin T → Fin V) (ts' : Fin T' → Fin V) :
    ∀ n (h1 : n ≤ T) (h2 : n ≤ T'), (∀ i (hi : i < n), ts ⟨i, by omega⟩ = ts' ⟨i, by omega⟩) →
      recordsBefore Fm ts n = recordsBefore Fm ts' n := by
  intro n
  induction n with
  | zero => intro _ _ _; rfl
  | succ n ih =>
    intro h1 h2 h
    have hn : n < T := by omega
    have hn' : n < T' := by omega
    simp only [recordsBefore, hn, hn', dite_true]
    rw [ih (by omega) (by omega) (fun i hi => h i (by omega))]
    congr 2
    unfold recordAt
    have e0 : ts ⟨n, hn⟩ = ts' ⟨n, hn'⟩ := h n (by omega)
    by_cases hpos : 0 < n
    · have e1 : ts ⟨n - 1, by omega⟩ = ts' ⟨n - 1, by omega⟩ := h (n - 1) (by omega)
      have e2 : lineAt Fm ts (n - 1) = lineAt Fm ts' (n - 1) :=
        lineAt_congr Fm ts ts' (n - 1) (by omega) (by omega) (fun i hi => h i (by omega))
      simp only [hpos, ite_true, e0, e1, e2]
    · simp only [hpos, ite_false]

/-- the text up to p agrees with the text before p + 1 -/
theorem upTo_agree {T : ℕ} (ts : Fin T → Fin V) (p : Fin T) :
    ∀ i (hi : i < p.val + 1), upTo ts p ⟨i, hi⟩ = ts ⟨i, by omega⟩ := fun _ _ => rfl

/-- the shape of a text holds for the text up to p -/
theorem shape_upTo (Fm : Format V) {T : ℕ} (ts : Fin T → Fin V) (p : Fin T) (h : Shape Fm ts) : Shape Fm (upTo ts p) := by
  refine ⟨by have := p.isLt; have := h.1; omega, fun j hj => ?_⟩
  exact h.2 ⟨j.val, by omega⟩ hj


/-! ## 2. The text up to a mark: its line, its records, its look-ups -/

/-- the line of p in the text up to p is the line of p -/
theorem lineAt_upTo (Fm : Format V) {T : ℕ} (ts : Fin T → Fin V) (p : Fin T) :
    lineAt Fm (upTo ts p) p.val = lineAt Fm ts p.val :=
  lineAt_congr Fm (upTo ts p) ts p.val (Nat.le_succ _) p.isLt.le (fun _ _ => rfl)

/-- the records before p in the text up to p are the records before p -/
theorem recordsBefore_upTo (Fm : Format V) {T : ℕ} (ts : Fin T → Fin V) (p : Fin T) :
    recordsBefore Fm (upTo ts p) p.val = recordsBefore Fm ts p.val :=
  recordsBefore_congr Fm (upTo ts p) ts p.val (Nat.le_succ _) p.isLt.le (fun _ _ => rfl)

/-- all records of the text up to a MARK p are the records before p -/
theorem recordsBefore_upTo_succ (Fm : Format V) {T : ℕ} (ts : Fin T → Fin V) (p : Fin T) (hp : ts p = Fm.MARK) :
    recordsBefore Fm (upTo ts p) (p.val + 1) = recordsBefore Fm ts p.val := by
  rw [recordsBefore_mark Fm (upTo ts p) p.val (Nat.lt_succ_self _) hp, recordsBefore_upTo]

/-- the look-ups at p in the text up to p are the look-ups at p -/
theorem lookupsAt_upTo {Env : Type} (parse : List (Fin Vq) → Option (Line Nm)) (R : RuleSystem Vq Nm ℕ Env) {T : ℕ}
    (ts : Fin T → Fin Vq) (p : Fin T) : lookupsAt parse R (upTo ts p) p.val = lookupsAt parse R ts p.val := by
  unfold lookupsAt
  rw [lineAt_upTo, recordsBefore_upTo]

/-! ## 3. The computation of the file: the stream after the look-up layers and the logits -/

section File

variable (host : Net Vq dq Hq Gq mq Fq) (base : ℝ)

/-- **the stream that the look-up is read from**: one full pass over the text up to p, through the parse layers and the look-up
layers, at p -/
theorem stream_eq (K : Kernel) (tf : TMFile) {T : ℕ} (ts : Fin T → Fin Vq) (p : Fin T) :
    (fullPass host q4 base).stream K tf.file (tf.parseL.length + tf.lookL.length) ts p =
      runLayers host K tf.lookL (runLayers host K tf.parseL (inRows host tf.rowE (upTo ts p))) (Fin.last p.val) := by
  have ht : (tf.parseL ++ tf.lookL ++ tf.arithL).take (tf.parseL.length + tf.lookL.length) = tf.parseL ++ tf.lookL := by
    exact List.take_left' (by simp)
  show ((tf.parseL ++ tf.lookL ++ tf.arithL).take (tf.parseL.length + tf.lookL.length)).foldl
      (fun y L => K.layer host.grp L y) (fun j => (tf.file.net host q4).emb (upTo ts p j)) (Fin.last p.val) = _
  rw [ht, List.foldl_append]
  rfl

/-- **the logits of the file**: one full pass over the text up to p, through the three groups of added layers, then the host's
layers, its final norm and the file's head, at p -/
theorem logits_eq (K : Kernel) (tf : TMFile) {T : ℕ} (ts : Fin T → Fin Vq) (p : Fin T) :
    (fullPass host q4 base).logits K tf.file ts p =
      K.tail (tailNet host tf.rowH) (runLayers host K tf.arithL (runLayers host K tf.lookL
        (runLayers host K tf.parseL (inRows host tf.rowE (upTo ts p))))) (Fin.last p.val) := by
  show K.lin (tf.file.net host q4).head (K.norm (tf.file.net host q4).fnorm
      ((tf.parseL ++ tf.lookL ++ tf.arithL ++ host.layers).foldl (fun y L => K.layer host.grp L y)
        (fun q => (tf.file.net host q4).emb (upTo ts p q)))) (Fin.last p.val) = _
  rw [List.foldl_append, List.foldl_append, List.foldl_append]
  rfl

end File

/-! ## 4. Reading the look-ups from a MARK row -/

theorem two_pow_m14_ne : (0 : ℝ) ≠ (2 : ℝ) ^ (-14 : ℤ) := ne_of_lt (by positivity)

theorem cv_true_ne : cv true ≠ 0 := fun h => two_pow_m14_ne (by simpa [cv] using h.symm)

theorem cv_false : cv false = 0 := by simp [cv]

/-- the digits of 0 -/
theorem bcd_zero (j : Fin 9) (k : Fin 4) : bcd 0 j k = false := by simp [bcd]

/-- the bits of a decimal digit add up to the digit -/
theorem digits_sum : ∀ d : Fin 10,
    ((List.finRange 4).filter fun k => d.val.testBit k.val).foldl (fun a k => a + 2 ^ k.val) 0 = d.val := by
  decide

/-- the digit that a row's BCD bits give, when they are the code of v -/
theorem digitAt_of_bcd {r : Fin dq → B16} {s : Fin 14} {v : ℕ} (h : ∀ j k, at' r (cBit s j k) = cv (bcd v j k))
    (j : Fin 9) : digitAt r s j = v / 10 ^ j.val % 10 := by
  unfold digitAt
  have hf : ((List.finRange 4).filter fun k => decide (at' r (cBit s j k) ≠ 0)) =
      (List.finRange 4).filter fun k => (v / 10 ^ j.val % 10).testBit k.val := by
    apply List.filter_congr
    intro k _
    rw [h j k]
    unfold bcd
    cases (v / 10 ^ j.val % 10).testBit k.val
    · simp [cv]
    · simp [cv]
  rw [hf]
  exact digits_sum ⟨v / 10 ^ j.val % 10, Nat.mod_lt _ (by norm_num)⟩

/-- a number below 10^n is the sum of its digits times their weights -/
theorem decimal_sum : ∀ (n v : ℕ), v < 10 ^ n → ∑ j : Fin n, 10 ^ j.val * (v / 10 ^ j.val % 10) = v := by
  intro n
  induction n with
  | zero => intro v hv; simp at hv; simp [hv]
  | succ n ih =>
    intro v hv
    rw [Fin.sum_univ_succ]
    have h1 : ∀ j : Fin n, 10 ^ (j.succ : Fin (n + 1)).val * (v / 10 ^ (j.succ : Fin (n + 1)).val % 10) =
        10 * (10 ^ j.val * (v / 10 / 10 ^ j.val % 10)) := by
      intro j
      have e : v / 10 ^ (j.val + 1) = v / 10 / 10 ^ j.val := by
        rw [Nat.div_div_eq_div_mul, ← pow_succ']
      simp only [Fin.val_succ]
      rw [e, pow_succ]
      ring
    simp only [h1, ← Finset.mul_sum]
    have hv' : v / 10 < 10 ^ n := by
      rw [Nat.div_lt_iff_lt_mul (by norm_num), ← pow_succ]
      exact hv
    rw [ih (v / 10) hv']
    simp only [Fin.val_zero, pow_zero, one_mul, Nat.div_one]
    exact Nat.mod_add_div v 10

/-- the i-th element of a `filterMap` is the image of the i-th element that the map keeps -/
theorem filterMap_getElem? {α β : Type} (f : α → Option β) : ∀ (l : List α) (i : ℕ),
    (l.filterMap f)[i]? = ((l.filter fun a => (f a).isSome)[i]?).bind f := by
  intro l
  induction l with
  | nil => intro i; simp
  | cons a l ih =>
    intro i
    cases hfa : f a with
    | none => simp [hfa, ih]
    | some b =>
      cases i with
      | zero => simp [hfa]
      | succ i => simp [hfa, ih]

/-- the name of slot s of a line, if the slot holds a name -/
def slotName (L : Line Nm) (s : Fin 14) : Option Nm :=
  match lineSlot L s with
  | some (.name n) => some n
  | _ => none

theorem lineUses_eq (L : Line Nm) : lineUses L = (List.finRange 14).filterMap (slotName L) := rfl

theorem slotName_some {L : Line Nm} {s : Fin 14} {n : Nm} (h : slotName L s = some n) : lineSlot L s = some (.name n) := by
  unfold slotName at h
  split at h
  · rename_i n' hn'
    rw [hn']
    cases h
    rfl
  · cases h

/-- after the look-up, the slots whose name flag is exactly 2^-14 are the name slots -/
theorem name_filter {L : Line Nm} {lk : Fin 14 → Option ℕ} {r : Fin dq → B16} (hc : IfaceCodes L lk r) :
    ((List.finRange 14).filter fun s => decide (at' r (cName s) = cv true)) =
      (List.finRange 14).filter fun s => (slotName L s).isSome := by
  apply List.filter_congr
  intro s _
  rw [hc.name s]
  unfold slotName
  cases h : lineSlot L s with
  | none => simp [cv]; norm_num
  | some o =>
    cases o with
    | name n => simp
    | num k => simp [cv]; norm_num

/-- **the strict read of a MARK row that holds the codes of L with the look-ups lk**: the i-th read is the look-up of the slot
of the i-th name that L uses -/
theorem lookRead1_codes {L : Line Nm} {lk : Fin 14 → Option ℕ} {r : Fin dq → B16} (hc : IfaceCodes L lk r)
    (hs : ∀ s v, lk s = some v → v < 10 ^ 9) (i : ℕ) (hi : i < (lineUses L).length) :
    ∃ s, lineSlot L s = some (.name (lineUses L)[i]) ∧ lookRead1 i r = lk s := by
  have h1 := filterMap_getElem? (slotName L) (List.finRange 14) i
  rw [← lineUses_eq, List.getElem?_eq_getElem hi] at h1
  cases hsl : ((List.finRange 14).filter fun s => (slotName L s).isSome)[i]? with
  | none => rw [hsl] at h1; simp at h1
  | some s =>
    rw [hsl, Option.bind_some] at h1
    have hn := slotName_some h1.symm
    refine ⟨s, hn, ?_⟩
    unfold lookRead1
    rw [name_filter hc, hsl]
    dsimp only
    have hf := hc.found s
    have hb := hc.bit s
    rw [hn] at hf hb
    cases hlk : lk s with
    | none =>
      simp only [hlk, Option.isSome_none, Option.getD_none] at hf hb
      have hz : at' r (cFound s) = 0 ∧ ∀ j k, at' r (cBit s j k) = 0 :=
        ⟨by rw [hf, cv_false], fun j k => by rw [hb j k, bcd_zero, cv_false]⟩
      rw [ite_eq_left hz]
    | some v =>
      simp only [hlk, Option.isSome_some, Option.getD_some] at hf hb
      have hv := hs s v hlk
      have hnz : ¬(at' r (cFound s) = 0 ∧ ∀ j k, at' r (cBit s j k) = 0) := fun h => cv_true_ne (hf ▸ h.1)
      have hok : at' r (cFound s) = cv true ∧ (∀ j k, at' r (cBit s j k) = 0 ∨ at' r (cBit s j k) = cv true) ∧
          ∀ j, digitAt r s j ≤ 9 :=
        ⟨hf, fun j k => by rw [hb j k]; cases bcd v j k <;> simp [cv_false],
          fun j => by rw [digitAt_of_bcd hb j]; exact Nat.le_of_lt_succ (Nat.mod_lt _ (by norm_num))⟩
      rw [ite_eq_right hnz, ite_eq_left hok]
      congr 1
      simp only [digitAt_of_bcd hb]
      exact decimal_sum 9 v hv

/-! ## 5. The glue -/

/-- the i-th element of equal lists -/
theorem getElem_congr_list {α : Type} {l l' : List α} (h : l = l') (i : ℕ) (hi : i < l.length) :
    l[i] = l'[i]'(h ▸ hi) := by
  subst h; rfl

section Glue

variable (host : Net Vq dq Hq Gq mq Fq) (base : ℝ) {Env : Type}

/-- the compiler of System 1 accepts exactly R1, with the compiled file of tf -/
theorem compile1_some {R1 R : RuleSystem Vq Nm ℕ Env} {tf : TMFile} {g : ℝ} {c : Compiled Vq dq Hq Gq mq Fq ℕ}
    (h : (compiler1 R1 tf g).compile R = some c) : R = R1 ∧ c = compiled1 tf g := by
  unfold compiler1 at h
  simp only at h
  by_cases hR : R = R1
  · rw [ite_eq_left hR] at h
    exact ⟨hR, (Option.some.inj h).symm⟩
  · rw [ite_eq_right hR] at h
    exact absurd h (by simp)

/-- System 1 approves or accepts only lines the interface holds -/
theorem check_held {parse : List (Fin Vq) → Option (Line Nm)} {R1 : RuleSystem Vq Nm ℕ Env}
    (hS : System1Facts parse R1) (rs : List (Record Vq)) (l : List (Fin Vq)) (h : R1.check rs l ≠ .no) :
    (okParse parse l).isSome := by
  rw [hS.check] at h
  cases hok : okParse parse l with
  | none => rw [hok] at h; exact absurd rfl h
  | some L => rfl

/-- **glue, look-up**: the look-up lemma of Statement.lean for the compiler of System 1 -/
theorem glueLookUp (parse : List (Fin Vq) → Option (Line Nm)) (R1 : RuleSystem Vq Nm ℕ Env) (tf : TMFile) (g : ℝ) :
    GlueLookUp host base parse R1 tf g := by
  intro hH hP hL hS R c hc K hK T ts hsh p hp hmade
  obtain ⟨rfl, rfl⟩ := compile1_some hc
  intro i hi
  show lookRead1 i ((fullPass host q4 base).stream K tf.file (tf.parseL.length + tf.lookL.length) ts p) = _
  rw [stream_eq]
  have hsh' := shape_upTo q4 ts p hsh
  have hPo := hP hH K hK (p.val + 1) (upTo ts p) hsh'
  have hmade' : R.Made (recordsBefore q4 (upTo ts p) (p.val + 1)) := by
    rw [recordsBefore_upTo_succ q4 ts p hp]; exact hmade
  have hLo := hL hH hS.defines (check_held hS) hS.once K hK (p.val + 1) (upTo ts p) hsh' hmade' _ hPo
  have hrow := hLo.marks (Fin.last p.val) hp
  simp only [Fin.val_last] at hrow
  rw [lineAt_upTo, lookupsAt_upTo] at hrow
  cases hok : okParse parse (lineAt q4 ts p.val) with
  | none =>
    have hu : R.uses (lineAt q4 ts p.val) = [] := by simp [hS.uses, hok]
    exact absurd hi (by simp [hu])
  | some L =>
    have hu : R.uses (lineAt q4 ts p.val) = lineUses L := by simp [hS.uses, hok]
    have hi' : i < (lineUses L).length := hu ▸ hi
    rw [getElem_congr_list hu i hi]
    rw [hok] at hrow
    have hlk : lookupsAt parse R ts p.val = lookups R (recordsBefore q4 ts p.val) L := by
      unfold lookupsAt; rw [hok]
    rw [hlk] at hrow
    obtain ⟨s, hsn, hread⟩ := lookRead1_codes hrow.codes hrow.small i hi'
    rw [hread]
    simp only [lookups, hsn]

/-- **glue, gate**: the gate lemma of Statement.lean for the compiler of System 1 -/
theorem glueGate (parse : List (Fin Vq) → Option (Line Nm)) (R1 : RuleSystem Vq Nm ℕ Env) (tf : TMFile) (g : ℝ) :
    GlueGate host base parse R1 tf g := by
  intro hH hP hL hG hV hS R c hc K hK T ts hsh p hp hmade _
  obtain ⟨rfl, rfl⟩ := compile1_some hc
  show Decides ((fullPass host q4 base).logits K tf.file ts p) _ g
  rw [logits_eq]
  have hsh' := shape_upTo q4 ts p hsh
  have hPo := hP hH K hK (p.val + 1) (upTo ts p) hsh'
  have hmade' : R.Made (recordsBefore q4 (upTo ts p) (p.val + 1)) := by
    rw [recordsBefore_upTo_succ q4 ts p hp]; exact hmade
  have hLo := hL hH hS.defines (check_held hS) hS.once K hK (p.val + 1) (upTo ts p) hsh' hmade' _ hPo
  have hGo := hG hH K hK (p.val + 1) (upTo ts p) (Fin.last p.val) rfl hsh' hp _ hLo
  have hVo := hV K hK (p.val + 1) _ (Fin.last p.val) _ hsh'.1 hGo
  simp only [Fin.val_last, lineAt_upTo, lookupsAt_upTo] at hVo
  rw [hS.check]
  exact hVo

/-- **glue, the specification**: the whole specification of the compiler of System 1 -/
theorem glueCorrect (parse : List (Fin Vq) → Option (Line Nm)) (R1 : RuleSystem Vq Nm ℕ Env) (tf : TMFile) (g : ℝ) :
    GlueCorrect host base parse R1 tf g := by
  intro hH hP hL hG hV hS
  exact {
    by_name := fun R c hc => by obtain ⟨rfl, -⟩ := compile1_some hc; exact hS.by_name
    once := fun R c hc => by obtain ⟨rfl, -⟩ := compile1_some hc; exact hS.once
    lookup := glueLookUp host base parse R1 tf g hH hP hL hS
    gate := glueGate host base parse R1 tf g hH hP hL hG hV hS }

end Glue

end TM
