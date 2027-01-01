/-
TM.Parse.Sem.OpForm2: on a window that shows a valid operation line, the operand places of layer 5 (a non-skeleton token in the
body, or the end of a VALUE operand) are exactly the places P i of the operands, and the slot of P i is i + 1 (lemma P, part P5).
So layer 6 keeps P i for slot i + 1, and number, HASNAME and the BCD bits of the slots are those of the operands.
-/
import TM.Parse.Sem.OpForm

namespace TM.Parse.Sem

open Finset TM.System1

variable {w : ℕ → Sym}

/-! ## VEND on a window that shows a line -/

theorem vendP_cases {ln : List Sym} (hs : Shows w ln) {p : ℕ} (h : vendP w p) :
    ∃ n ∈ Icc 1 9, vbaseP w p n ∧ (opmP w (p + n + 1) ∨ p + n + 2 = ln.length) := by
  obtain ⟨n, hn, _, hc⟩ := h
  refine ⟨n, hn, ?_, ?_⟩
  · rcases hc with h | h | h | h
    exacts [h.2.1, h.2.1, h.2.1, h.2.2.1]
  · rcases hc with h | h | h | h
    · exact Or.inl h.2.2.1
    · exact Or.inr ((hs.isStart_iff _).1 h.2.2.1)
    · exact Or.inr ((hs.isStart_iff _).1 h.2.2.1)
    · exact Or.inr ((hs.isStart_iff _).1 h.2.2.2.1)

theorem vendP_last {p : ℕ} (h : vendP w p) : lastP w p ∨ (w (p - 1)).isOp = true := by
  obtain ⟨n, _, _, hc⟩ := h
  rcases hc with h | h | h | h
  · exact Or.inl h.2.2.2
  · exact Or.inl h.2.2.2.2
  · exact Or.inl h.2.2.2.2
  · exact Or.inr h.2.2.2.2.2

theorem vendP_le {ln : List Sym} (hs : Shows w ln) {p : ℕ} (h : vendP w p) : p + 3 ≤ ln.length := by
  obtain ⟨n, hn, _, hc⟩ := vendP_cases hs h
  have := (mem_Icc.1 hn).1
  rcases hc with h | h
  · have := (hs.inBody_iff _).1 h.2; omega
  · omega

theorem vbase_end {a b p n : ℕ} (hd : ∀ q, a ≤ q → q ≤ b → (w q).isDig = true) (hb : (w (b + 1)).isDig = false)
    (hp1 : a ≤ p) (hp2 : p ≤ b) (hn : 1 ≤ n) (h : vbaseP w p n) : p + n = b + 1 := by
  obtain ⟨hdig, hsp⟩ := h
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have := hd (p + n) (by omega) (by omega)
    rw [hsp] at this
    simp [Sym.isDig] at this
  · have := hdig (b + 1) (mem_Icc.2 ⟨by omega, by omega⟩)
    rw [hb] at this
    simp at this

/-- a run of digits a..b below the space at b + 1 and a non-operator at b + 2, far from the line start: no VEND there -/
theorem run_no_vend {ln : List Sym} (hs : Shows w ln) {a b p : ℕ} (hd : ∀ q, a ≤ q → q ≤ b → (w q).isDig = true)
    (hsp : w (b + 1) = .sp) (hno : (w (b + 2)).isOp = false) (hk : b + 3 ≠ ln.length) (hp1 : a ≤ p) (hp2 : p ≤ b) :
    ¬ vendP w p := by
  intro h
  obtain ⟨n, hn, hb, hc⟩ := vendP_cases hs h
  have he := vbase_end hd (by rw [hsp]; rfl) hp1 hp2 (mem_Icc.1 hn).1 hb
  rcases hc with h | h
  · have := h.1
    rw [show p + n + 1 = b + 2 by omega, hno] at this
    simp at this
  · omega

/-- a digit whose neighbour towards the MARK is a digit: no VEND there -/
theorem inner_no_vend {p : ℕ} (hp : 2 ≤ p) (hd : (w (p - 1)).isDig = true) : ¬ vendP w p := by
  intro h
  rcases vendP_last h with h | h
  · rcases h with h | h
    · omega
    · rw [hd] at h; simp at h
  · have : (w (p - 1)).isOp = false := by
      cases hh : w (p - 1) <;> simp_all [Sym.isDig, Sym.isOp]
    rw [this] at h
    simp at h

/-! ## The tail -/

variable {t0 : Sym} {parts : List Part} {tl : List Sym}

theorem tail_at' (hs : Shows w (opLine t0 parts tl)) (p : ℕ) (h1 : 1 ≤ p) (h2 : p ≤ tl.length) :
    w p = tl[tl.length - p]'(by omega) := by
  have := tail_at hs (tl.length - p) (by omega)
  rwa [show tl.length - (tl.length - p) = p by omega] at this

/-- the digit places of a value: (decimal v)[j] stands at the place |decimal v| - j + base -/
theorem decS_get (v j : ℕ) (hj : j < (decS v).length) : (decS v)[j] = Sym.dig ((Alphabet.decimal v)[j]'(by
    rw [decS_length] at hj; exact hj)) := by
  simp [decS]

theorem decS_dig (v j : ℕ) (hj : j < (decS v).length) : ((decS v)[j]).isDig = true := by
  rw [decS_get]; rfl

/-- a single token of the line at its place -/
theorem Shows.at1 {ln : List Sym} (hs : Shows w ln) (pre post : List Sym) (x : Sym) (he : ln = pre ++ [x] ++ post) :
    w (post.length + 1) = x := by
  have := hs.chunk pre [x] post he 0 (by simp)
  simpa using this

/-- the tail ␣= VALUE: the digits at 1..d, the space at d + 1, ␣= at d + 2 -/
theorem tail1_facts (hs : Shows w (opLine t0 parts (Sym.eq :: valS v))) :
    (∀ q, 1 ≤ q → q ≤ (decS v).length → (w q).isDig = true) ∧ w ((decS v).length + 1) = .sp ∧
      w ((decS v).length + 2) = .eq := by
  refine ⟨fun q h1 h2 => ?_, ?_, ?_⟩
  · have := hs.place (t0 :: (parts.flatMap partS ++ [Sym.eq, Sym.sp])) (decS v) [] (by simp [opLine, valS]) q
      (by simp; omega) (by simp; omega)
    exact mem_decS this
  · exact hs.at1 (t0 :: (parts.flatMap partS ++ [Sym.eq])) (decS v) Sym.sp (by simp [opLine, valS])
  · have := hs.at1 (t0 :: parts.flatMap partS) (Sym.sp :: decS v) Sym.eq (by simp [opLine, valS])
    rw [show (decS v).length + 2 = (Sym.sp :: decS v).length + 1 by simp]
    exact this

/-- the tail ␣= VALUE , VALUE: the digits of r at 1..dr, the space at dr + 1, the comma at dr + 2, the digits of q at
dr + 3..dr + 2 + dq, the space at dr + dq + 3, ␣= at dr + dq + 4 -/
theorem tail2_facts (hs : Shows w (opLine t0 parts ([Sym.eq] ++ valS q ++ [Sym.cm] ++ valS r))) :
    (∀ p, 1 ≤ p → p ≤ (decS r).length → (w p).isDig = true) ∧ w ((decS r).length + 1) = .sp ∧
      w ((decS r).length + 2) = .cm ∧
      (∀ p, (decS r).length + 3 ≤ p → p ≤ (decS r).length + 2 + (decS q).length → (w p).isDig = true) ∧
      w ((decS r).length + (decS q).length + 3) = .sp ∧ w ((decS r).length + (decS q).length + 4) = .eq := by
  refine ⟨fun p h1 h2 => ?_, ?_, ?_, fun p h1 h2 => ?_, ?_, ?_⟩
  · have := hs.place (t0 :: (parts.flatMap partS ++ (Sym.eq :: Sym.sp :: decS q ++ [Sym.cm, Sym.sp]))) (decS r) []
      (by simp [opLine, valS]) p (by simp; omega) (by simp; omega)
    exact mem_decS this
  · exact hs.at1 (t0 :: (parts.flatMap partS ++ (Sym.eq :: Sym.sp :: decS q ++ [Sym.cm]))) (decS r) Sym.sp
      (by simp [opLine, valS])
  · have := hs.at1 (t0 :: (parts.flatMap partS ++ (Sym.eq :: Sym.sp :: decS q))) (Sym.sp :: decS r) Sym.cm
      (by simp [opLine, valS])
    rw [show (decS r).length + 2 = (Sym.sp :: decS r).length + 1 by simp]
    exact this
  · have := hs.place (t0 :: (parts.flatMap partS ++ [Sym.eq, Sym.sp])) (decS q) (Sym.cm :: Sym.sp :: decS r)
      (by simp [opLine, valS]) p (by simp; omega) (by simp; omega)
    exact mem_decS this
  · have := hs.at1 (t0 :: (parts.flatMap partS ++ [Sym.eq])) (decS q ++ Sym.cm :: Sym.sp :: decS r) Sym.sp
      (by simp [opLine, valS])
    rw [show (decS r).length + (decS q).length + 3 = (decS q ++ Sym.cm :: Sym.sp :: decS r).length + 1 by simp; omega]
    exact this
  · have := hs.at1 (t0 :: parts.flatMap partS) (Sym.sp :: decS q ++ Sym.cm :: Sym.sp :: decS r) Sym.eq
      (by simp [opLine, valS])
    rw [show (decS r).length + (decS q).length + 4 = (Sym.sp :: decS q ++ Sym.cm :: Sym.sp :: decS r).length + 1 by
      simp; omega]
    exact this

theorem tail_length (ho : OpOK t0 parts tl) : 3 ≤ tl.length := by
  rcases ho.tail with ⟨v, _, rfl⟩ | ⟨q, r, _, _, rfl⟩
  · have := decimal_length_pos v; rw [← decS_length] at this; simp [valS]; omega
  · have := decimal_length_pos q; rw [← decS_length] at this; simp [valS]; omega

/-- the tail holds no operand place -/
theorem tail_no_opnd (ho : OpOK t0 parts tl) (hs : Shows w (opLine t0 parts tl)) (p : ℕ) (h1 : 1 ≤ p)
    (h2 : p ≤ tl.length) : (w p).isSk = true ∧ ¬ vendP w p := by
  have hm : 0 < parts.length := by have := ho.two; omega
  have hkT : tl.length + 3 < (opLine t0 parts tl).length := by
    rw [ho.k_eq]
    have := tail_lt_Pp (parts := parts) (tl := tl) (parts.length - 1) (by omega)
    have := Pp_lt_Qp (parts := parts) (tl := tl) (parts.length - 1) (by omega)
    have h0 : Qp parts tl (parts.length - 1) ≤ Qp parts tl 0 := by
      by_cases h : parts.length - 1 = 0
      · rw [h]
      · have := Qp_lt_Pp (parts := parts) (tl := tl) (i := 0) (j := parts.length - 1) (by omega) (by omega)
        have := Pp_lt_Qp (parts := parts) (tl := tl) 0 hm
        omega
    have := ho.two
    -- the first part's operand and sign stand above the tail too
    have hq1 : Qp parts tl 1 < Pp parts tl 0 := Qp_lt_Pp (parts := parts) (tl := tl) (by omega) (by omega)
    have hp1 : Pp parts tl 1 < Qp parts tl 1 := Pp_lt_Qp (parts := parts) (tl := tl) 1 (by omega)
    have ht1 : tl.length < Pp parts tl 1 := tail_lt_Pp (parts := parts) (tl := tl) 1 (by omega)
    have := Pp_lt_Qp (parts := parts) (tl := tl) 0 hm
    omega
  rcases ho.tail with ⟨v, hv, rfl⟩ | ⟨q, r, hq, hr, rfl⟩
  · obtain ⟨hd, hsp, heq⟩ := tail1_facts hs
    have hl : (Sym.eq :: valS v).length = (decS v).length + 2 := by simp [valS]
    rw [hl] at h2 hkT
    by_cases hp : p ≤ (decS v).length
    · have hdig := hd p h1 hp
      refine ⟨(Sym.isSk_iff _).2 (Or.inl hdig), ?_⟩
      exact run_no_vend hs hd hsp (by rw [heq]; rfl) (by omega) h1 hp
    · by_cases hp' : p = (decS v).length + 1
      · subst hp'
        rw [hsp]
        exact ⟨rfl, fun h => by have := vendP_dig w h; rw [hsp] at this; simp [Sym.isDig] at this⟩
      · have : p = (decS v).length + 2 := by omega
        subst this
        rw [heq]
        exact ⟨rfl, fun h => by have := vendP_dig w h; rw [heq] at this; simp [Sym.isDig] at this⟩
  · obtain ⟨hd1, hsp1, hcm, hd2, hsp2, heq⟩ := tail2_facts hs
    have hl : ([Sym.eq] ++ valS q ++ [Sym.cm] ++ valS r).length = (decS r).length + (decS q).length + 4 := by
      simp [valS]; omega
    rw [hl] at h2 hkT
    have nd : ∀ s : Sym, w p = s → s.isDig = false → (w p).isSk = true → (w p).isSk = true ∧ ¬ vendP w p :=
      fun s hs' hsd hsk => ⟨hsk, fun h => by have := vendP_dig w h; rw [hs'] at this; rw [hsd] at this; simp at this⟩
    by_cases hp : p ≤ (decS r).length
    · exact ⟨(Sym.isSk_iff _).2 (Or.inl (hd1 p h1 hp)),
        run_no_vend hs hd1 hsp1 (by rw [hcm]; rfl) (by omega) h1 hp⟩
    · by_cases hpa : p = (decS r).length + 1
      · subst hpa; exact nd .sp hsp1 rfl (by rw [hsp1]; rfl)
      · by_cases hpb : p = (decS r).length + 2
        · subst hpb; exact nd .cm hcm rfl (by rw [hcm]; rfl)
        · by_cases hpc : p ≤ (decS r).length + 2 + (decS q).length
          · have hd2' : ∀ x, (decS r).length + 3 ≤ x → x ≤ (decS r).length + 2 + (decS q).length → (w x).isDig = true :=
              hd2
            exact ⟨(Sym.isSk_iff _).2 (Or.inl (hd2 p (by omega) hpc)),
              run_no_vend hs hd2' (by rw [show (decS r).length + 2 + (decS q).length + 1 =
                (decS r).length + (decS q).length + 3 by omega]; exact hsp2)
                (by rw [show (decS r).length + 2 + (decS q).length + 2 = (decS r).length + (decS q).length + 4 by omega,
                  heq]; rfl) (by omega) (by omega) hpc⟩
          · by_cases hpd : p = (decS r).length + (decS q).length + 3
            · subst hpd; exact nd .sp hsp2 rfl (by rw [hsp2]; rfl)
            · have : p = (decS r).length + (decS q).length + 4 := by omega
              subst this; exact nd .eq heq rfl (by rw [heq]; rfl)

end TM.Parse.Sem
