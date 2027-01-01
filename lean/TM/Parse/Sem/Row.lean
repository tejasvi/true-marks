/-
TM.Parse.Sem.Row: from whole numbers to the interface's codes (lemma P, part P5).  A MARK row in integer form (IntRow) whose
whole numbers z meet `RowOK L z` (the codes of the held line L), or `MalOK z` (a line the interface does not hold), and
`GlobOK z` (POOL_A, the veto support and every other column 0) is `ParseRow` of the line (`parseRow_of`).
-/
import TM.Parse.Sem.Target
import TM.Parse.IntChain

namespace TM.Parse.Sem

open TM TM.System1 TM.Parse

/-- slot s of L holds a name -/
def slotIsName (L : Line Nm) (s : Fin 14) : Bool := match lineSlot L s with | some (.name _) => true | _ => false
/-- slot s of L holds a number -/
def slotIsNum (L : Line Nm) (s : Fin 14) : Bool := match lineSlot L s with | some (.num _) => true | _ => false
/-- the BCD bit (j, k) of slot s of L, as the parse writes it (no look-up yet: 0 for a name) -/
def slotBit (L : Line Nm) (s : Fin 14) (j : Fin 9) (k : Fin 4) : Bool :=
  match lineSlot L s with
  | some (.num n) => bcd n j k
  | some (.name _) => bcd 0 j k
  | none => false
/-- the signed slot code of bit b of slot s of L, in integer form -/
def slotCodeZ (L : Line Nm) (s : Fin 14) (b : Fin 22) : ℤ :=
  match lineSlot L s with
  | some (.name n) => if codeBit n b then 1 else -1
  | _ => 0
/-- the payload's name bit b of L -/
def defBit (L : Line Nm) (b : Fin 22) : Bool := match lineDefines L with | some (n, _) => codeBit n b | none => false
/-- the payload's value bit (j, k) of L -/
def defVal (L : Line Nm) (j : Fin 9) (k : Fin 4) : Bool := match lineDefines L with | some (_, v) => bcd v j k | none => false

/-- **the codes of a held line L after layer 9, in integer form** -/
structure RowOK (L : Line Nm) (z : ℕ → ℤ) : Prop where
  wf : z cWF = 1
  form : ∀ f : Form, z (cForm f) = b2i (decide (lineForm L = f))
  name : ∀ s : Fin 14, z (cName s) = b2i (slotIsName L s)
  number : ∀ s : Fin 14, z (cNumber s) = b2i (slotIsNum L s)
  found : ∀ s : Fin 14, z (cFound s) = 0
  minus : ∀ s : Fin 14, 2 ≤ s.val → z (cMinus s) = b2i (lineMinus L s)
  bit : ∀ s j k, z (cBit s j k) = b2i (slotBit L s j k)
  v1 : ∀ j k, z (cV1 j k) = b2i (bcd (lineV1 L) j k)
  v2 : ∀ j k, z (cV2 j k) = b2i (bcd (lineV2 L) j k)
  has : ∀ s : Fin 14, 1 ≤ s.val → z (cHas s) = b2i (slotIsName L s)
  code : ∀ s b, z (cCode s b) = slotCodeZ L s b
  df : z cDF = 256 * b2i (lineDefines L).isSome
  db : ∀ b, z (cDB b) = 256 * b2i (defBit L b)
  dv : ∀ j k, z (cDV j k) = 256 * b2i (defVal L j k)

/-- **the codes of a line the interface does not hold, after layer 9, in integer form** -/
structure MalOK (z : ℕ → ℤ) : Prop where
  bits : ∀ c ∈ ifaceCols, z c = 0 ∨ z c = 1
  has : ∀ s : Fin 14, 1 ≤ s.val → z (cHas s) = 0 ∨ z (cHas s) = 1
  found : ∀ s : Fin 14, z (cFound s) = 0
  nameBits : ∀ s j k, z (cName s) ≠ 0 → z (cBit s j k) = 0
  nameHas : ∀ s : Fin 14, 1 ≤ s.val → z (cName s) ≠ 0 → z (cHas s) ≠ 0
  wf : z cWF = 0 ∨ z (cName 0) = 0 ∨ ∃ s : Fin 14, 1 ≤ s.val ∧ z (cHas s) ≠ 0 ∧ z (cName s) = 0
  code : ∀ s, (z (cName s) = 0 ∧ ∀ b, z (cCode s b) = 0) ∨
    (z (cName s) = 1 ∧ ∃ n : Nm, ∀ b, z (cCode s b) = if codeBit n b then 1 else -1)
  payload : ∀ c ∈ [Q4.colDF] ++ Q4.colDB ++ Q4.colDV, z c = 0 ∨ z c = 256

/-- **the columns that every row after layer 9 holds at 0** -/
structure GlobOK (z : ℕ → ℤ) : Prop where
  pool : ∀ c ∈ Q4.colPoolA, z c = 0
  veto : ∀ c ∈ Q4.vetoSupport, z c = 0
  rest : ∀ c, c < 2560 → c ∉ Q4.anchors → c ∉ ifaceCols → c ∉ parseOnlyCols → z c = 0

/-! ## The columns -/

theorem cols_ok : ∀ c ∈ ifaceCols ++ parseOnlyCols ++ Q4.colPoolA ++ Q4.vetoSupport, c < 2560 ∧ c ∉ Q4.anchors := by
  decide +kernel

theorem col_ok {c : ℕ} (h : c ∈ ifaceCols ∨ c ∈ parseOnlyCols ∨ c ∈ Q4.colPoolA ∨ c ∈ Q4.vetoSupport) :
    c < 2560 ∧ c ∉ Q4.anchors := by
  apply cols_ok
  simp only [List.mem_append]
  tauto

theorem mem_iface_wf : cWF ∈ ifaceCols := by simp [ifaceCols, cWF]
theorem mem_iface_form (f : Form) : cForm f ∈ ifaceCols := by
  cases f <;> decide +kernel
theorem mem_iface_name (s : Fin 14) : cName s ∈ ifaceCols := by revert s; decide +kernel
theorem mem_iface_number (s : Fin 14) : cNumber s ∈ ifaceCols := by revert s; decide +kernel
theorem mem_iface_found (s : Fin 14) : cFound s ∈ ifaceCols := by revert s; decide +kernel
theorem mem_iface_minus (s : Fin 14) (h : 2 ≤ s.val) : cMinus s ∈ ifaceCols := by revert s; decide +kernel
theorem mem_iface_bit (s : Fin 14) (j : Fin 9) (k : Fin 4) : cBit s j k ∈ ifaceCols := by revert s j k; decide +kernel
theorem mem_iface_v1 (j : Fin 9) (k : Fin 4) : cV1 j k ∈ ifaceCols := by revert j k; decide +kernel
theorem mem_iface_v2 (j : Fin 9) (k : Fin 4) : cV2 j k ∈ ifaceCols := by revert j k; decide +kernel
theorem mem_po_code (s : Fin 14) (b : Fin 22) : cCode s b ∈ parseOnlyCols := by revert s b; decide +kernel
theorem mem_po_df : cDF ∈ parseOnlyCols := by decide +kernel
theorem mem_po_db (b : Fin 22) : cDB b ∈ parseOnlyCols := by revert b; decide +kernel
theorem mem_po_dv (j : Fin 9) (k : Fin 4) : cDV j k ∈ parseOnlyCols := by revert j k; decide +kernel
theorem mem_po_has (s : Fin 14) (h : 1 ≤ s.val) : cHas s ∈ parseOnlyCols := by revert s; decide +kernel

/-! ## From whole numbers to codes -/

theorem cv_eq (b : Bool) : cv b = (b2i b : ℝ) * (2:ℝ) ^ (-14:ℤ) := by cases b <;> simp [cv, b2i]
theorem sv_eq (b : Bool) : sv b = ((if b then 1 else -1 : ℤ) : ℝ) * (2:ℝ) ^ (-14:ℤ) := by cases b <;> simp [sv]
theorem pv_eq (b : Bool) : pv b = ((256 * b2i b : ℤ) : ℝ) * (2:ℝ) ^ (-14:ℤ) := by
  cases b
  · simp [pv, b2i]
  · simp only [pv, b2i, if_true, Int.cast_mul, Int.cast_ofNat, Int.cast_one, mul_one]
    rw [show (256 : ℝ) = (2:ℝ) ^ (8:ℤ) by norm_num, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
    norm_num

theorem p14_ne : (2:ℝ) ^ (-14:ℤ) ≠ 0 := by positivity

variable {x : Fin dq → B16} {zf : Fin 2560 → ℤ} {z : ℕ → ℤ}

/-- the code of a column that is neither an anchor nor outside the row, from the integer form -/
theorem at'_of (hx : IntRow x zf) (hz : ∀ c : Fin 2560, zf c = z c.val) {c : ℕ} (hc : c < 2560) (ha : c ∉ Q4.anchors) :
    at' x c = (z c : ℝ) * (2:ℝ) ^ (-14:ℤ) := by
  unfold at'
  rw [dif_pos hc, hx.at_code ⟨c, hc⟩ ha, hz]

theorem at'_col (hx : IntRow x zf) (hz : ∀ c : Fin 2560, zf c = z c.val) {c : ℕ}
    (h : c ∈ ifaceCols ∨ c ∈ parseOnlyCols ∨ c ∈ Q4.colPoolA ∨ c ∈ Q4.vetoSupport) :
    at' x c = (z c : ℝ) * (2:ℝ) ^ (-14:ℤ) :=
  at'_of hx hz (col_ok h).1 (col_ok h).2

theorem at'_eq_cv (hx : IntRow x zf) (hz : ∀ c : Fin 2560, zf c = z c.val) {c : ℕ}
    (h : c ∈ ifaceCols ∨ c ∈ parseOnlyCols ∨ c ∈ Q4.colPoolA ∨ c ∈ Q4.vetoSupport) {b : Bool} (hb : z c = b2i b) :
    at' x c = cv b := by
  rw [at'_col hx hz h, hb, cv_eq]

theorem at'_eq_zero (hx : IntRow x zf) (hz : ∀ c : Fin 2560, zf c = z c.val) {c : ℕ}
    (h : c ∈ ifaceCols ∨ c ∈ parseOnlyCols ∨ c ∈ Q4.colPoolA ∨ c ∈ Q4.vetoSupport) (h0 : z c = 0) : at' x c = 0 := by
  rw [at'_col hx hz h, h0]; simp

theorem at'_ne_zero (hx : IntRow x zf) (hz : ∀ c : Fin 2560, zf c = z c.val) {c : ℕ}
    (h : c ∈ ifaceCols ∨ c ∈ parseOnlyCols ∨ c ∈ Q4.colPoolA ∨ c ∈ Q4.vetoSupport) : at' x c ≠ 0 ↔ z c ≠ 0 := by
  rw [at'_col hx hz h]
  constructor
  · intro h1 h2; rw [h2] at h1; simp at h1
  · intro h1; exact mul_ne_zero (by exact_mod_cast h1) p14_ne

theorem restSq_eq (r : Fin dq → B16) : restSq r = normRest r := rfl

/-- **a row in integer form with the codes of the line is the ParseRow of the line** -/
theorem parseRow_of (pl : Option (Line Nm)) (hx : IntRow x zf) (hz : ∀ c : Fin 2560, zf c = z c.val) (hg : GlobOK z)
    (hc : match pl with
      | some L => RowOK L z
      | none => MalOK z) : ParseRow pl x := by
  have I : ∀ {c}, c ∈ ifaceCols → c ∈ ifaceCols ∨ c ∈ parseOnlyCols ∨ c ∈ Q4.colPoolA ∨ c ∈ Q4.vetoSupport :=
    fun h => Or.inl h
  have P : ∀ {c}, c ∈ parseOnlyCols → c ∈ ifaceCols ∨ c ∈ parseOnlyCols ∨ c ∈ Q4.colPoolA ∨ c ∈ Q4.vetoSupport :=
    fun h => Or.inr (Or.inl h)
  refine ⟨hx.fin, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    have hall : ∀ a ∈ Q4.anchors, a < 2560 := by decide +kernel
    have h2560 : a < 2560 := hall a ha
    unfold at'
    rw [dif_pos h2560]
    exact hx.at_anc ⟨a, h2560⟩ ha
  · cases pl with
    | some L =>
      have h : RowOK L z := hc
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · exact at'_eq_cv hx hz (I mem_iface_wf) (by rw [h.wf]; rfl)
      · intro f; exact at'_eq_cv hx hz (I (mem_iface_form f)) (h.form f)
      · intro s; exact at'_eq_cv hx hz (I (mem_iface_name s)) (h.name s)
      · intro s; exact at'_eq_cv hx hz (I (mem_iface_number s)) (h.number s)
      · intro s
        have := at'_eq_cv hx hz (I (mem_iface_found s)) (b := false) (by rw [h.found s]; rfl)
        rw [this]
        cases lineSlot L s <;> (try rename_i o; cases o) <;> rfl
      · intro s hs; exact at'_eq_cv hx hz (I (mem_iface_minus s hs)) (h.minus s hs)
      · intro s j k
        rw [at'_eq_cv hx hz (I (mem_iface_bit s j k)) (h.bit s j k)]
        unfold slotBit
        cases lineSlot L s <;> (try rename_i o; cases o) <;> rfl
      · intro j k; exact at'_eq_cv hx hz (I (mem_iface_v1 j k)) (h.v1 j k)
      · intro j k; exact at'_eq_cv hx hz (I (mem_iface_v2 j k)) (h.v2 j k)
      · intro s hs; exact at'_eq_cv hx hz (P (mem_po_has s hs)) (h.has s hs)
    | none =>
      have h : MalOK z := hc
      refine ⟨fun c hc' => ?_, fun s hs => ?_, fun s => ?_, fun s j k hn => ?_, fun s hs hn => ?_, ?_⟩
      · rcases h.bits c hc' with h0 | h1
        · left; exact at'_eq_zero hx hz (I hc') h0
        · right; exact at'_eq_cv hx hz (I hc') (by rw [h1]; rfl)
      · rcases h.has s hs with h0 | h1
        · left; exact at'_eq_zero hx hz (P (mem_po_has s hs)) h0
        · right; exact at'_eq_cv hx hz (P (mem_po_has s hs)) (by rw [h1]; rfl)
      · exact at'_eq_zero hx hz (I (mem_iface_found s)) (h.found s)
      · exact at'_eq_zero hx hz (I (mem_iface_bit s j k))
          (h.nameBits s j k ((at'_ne_zero hx hz (I (mem_iface_name s))).1 hn))
      · exact (at'_ne_zero hx hz (P (mem_po_has s hs))).2
          (h.nameHas s hs ((at'_ne_zero hx hz (I (mem_iface_name s))).1 hn))
      · rcases h.wf with h0 | h0 | ⟨s, hs, h1, h2⟩
        · left; exact at'_eq_zero hx hz (I mem_iface_wf) h0
        · right; left; exact at'_eq_zero hx hz (I (mem_iface_name 0)) h0
        · right; right
          exact ⟨s, hs, (at'_ne_zero hx hz (P (mem_po_has s hs))).2 h1, at'_eq_zero hx hz (I (mem_iface_name s)) h2⟩
  · intro s
    cases pl with
    | some L =>
      have h : RowOK L z := hc
      intro b
      rw [at'_col hx hz (P (mem_po_code s b)), h.code s b]
      unfold slotCodeZ
      cases lineSlot L s with
      | none => simp
      | some o =>
        cases o with
        | name n => dsimp only; rw [sv_eq]
        | num k => simp
    | none =>
      have h : MalOK z := hc
      rcases h.code s with ⟨h0, hb⟩ | ⟨h1, n, hb⟩
      · left
        exact ⟨at'_eq_zero hx hz (I (mem_iface_name s)) h0, fun b => at'_eq_zero hx hz (P (mem_po_code s b)) (hb b)⟩
      · right
        refine ⟨at'_eq_cv hx hz (I (mem_iface_name s)) (by rw [h1]; rfl), n, fun b => ?_⟩
        rw [at'_col hx hz (P (mem_po_code s b)), hb b, sv_eq]
  · cases pl with
    | some L =>
      have h : RowOK L z := hc
      refine ⟨?_, fun b => ?_, fun j k => ?_⟩
      · rw [at'_col hx hz (P mem_po_df), h.df, pv_eq]
      · rw [at'_col hx hz (P (mem_po_db b)), h.db b, pv_eq]; rfl
      · rw [at'_col hx hz (P (mem_po_dv j k)), h.dv j k, pv_eq]; rfl
    | none =>
      have h : MalOK z := hc
      intro c hc'
      have hpo : c ∈ parseOnlyCols := by
        unfold parseOnlyCols
        rcases List.mem_append.1 hc' with h12 | h3
        · rcases List.mem_append.1 h12 with h1 | h2
          · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h1)))
          · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h2))
        · exact List.mem_append_left _ (List.mem_append_right _ h3)
      rcases h.payload c hc' with h0 | h1
      · left; exact at'_eq_zero hx hz (P hpo) h0
      · right; rw [at'_col hx hz (P hpo), h1, pv_eq]; norm_num [b2i]
  · intro c hc'; exact at'_eq_zero hx hz (Or.inr (Or.inr (Or.inl hc'))) (hg.pool c hc')
  · intro c hc'; exact at'_eq_zero hx hz (Or.inr (Or.inr (Or.inr hc'))) (hg.veto c hc')
  · rw [← restSq_eq]; exact hx.budget
  · intro c ha hi hp
    rw [hx.at_code c ha, hz, hg.rest c.val c.isLt ha hi hp]
    simp

end TM.Parse.Sem
