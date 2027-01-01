/-
TM.Parse.Sem.Simple2: on a window that shows a given line, a relation with a number or a relation with a name: the form flag,
DF, V1, V2 and the slots (lemma P, part P5).
-/
import TM.Parse.Sem.Simple1

namespace TM.Parse.Sem

open Finset TM.System1

variable {w : ℕ → Sym}

/-- VEND with its three cases kept apart -/
theorem vendP_dest {p : ℕ} (h : vendP w p) : ∃ n ∈ Icc 1 9, vbaseP w p n ∧
    (opmP w (p + n + 1) ∨ (isStart w (p + n + 2) ∧ ((w (p + n + 1)).ndId = some 8 ∨ (w (p + n + 1)).ndId = some 9)) ∨
      (isStart w (p + n + 2) ∧ 2 ≤ p ∧ (w (p - 1)).isOp = true)) := by
  obtain ⟨n, hn, _, hc⟩ := h
  refine ⟨n, hn, ?_, ?_⟩
  · rcases hc with h | h | h | h
    exacts [h.2.1, h.2.1, h.2.1, h.2.2.1]
  · rcases hc with h | h | h | h
    · exact Or.inl h.2.2.1
    · exact Or.inr (Or.inl ⟨h.2.2.1, Or.inl h.2.2.2.1⟩)
    · exact Or.inr (Or.inl ⟨h.2.2.1, Or.inr h.2.2.2.1⟩)
    · exact Or.inr (Or.inr ⟨h.2.2.2.1, h.2.1, h.2.2.2.2.2⟩)

variable {t0 s t : Sym} {v : ℕ}

theorem sv_digit (hs : Shows w (t0 :: s :: valS v)) (j : ℕ) (hj : j < (decS v).length) :
    w (j + 1) = Sym.dig ((Alphabet.decimal v)[(Alphabet.decimal v).length - 1 - j]'(by rw [decS_length] at hj; omega)) := by
  have := hs.chunk [t0, s, Sym.sp] (decS v) [] (by simp [valS]) ((decS v).length - 1 - j) (by omega)
  simp only [List.length_nil, zero_add] at this
  rw [show (decS v).length - ((decS v).length - 1 - j) = j + 1 by omega, decS_get] at this
  rw [this]
  congr 2
  rw [decS_length]

theorem sv_firstSign (hs : Shows w (t0 :: s :: valS v)) : firstSign w s := by
  obtain ⟨_, _, hss, hl⟩ := sv_facts hs
  have h1 : 1 ≤ (decS v).length := by rw [decS_length]; exact decimal_length_pos v
  refine ⟨(t0 :: s :: valS v).length, mem_Icc.2 ⟨by omega, hs.len⟩, hs.start, ?_⟩
  rw [hl, show (decS v).length + 3 - 1 = (decS v).length + 2 by omega]
  exact hss

theorem st_firstSign (hs : Shows w [t0, s, t]) : firstSign w s :=
  ⟨3, mem_Icc.2 ⟨by norm_num, by norm_num⟩, hs.start, (st_facts hs).2.1⟩

/-! ## Forms and DF -/

theorem sv_formN (hs : Shows w (t0 :: s :: valS v)) (hv : v < 10 ^ 9) (sid : ℕ) (hsid : s.ndId = some sid) :
    formNEx w sid := by
  obtain ⟨hd, hsp, hss, hl⟩ := sv_facts hs
  have h1 : 1 ≤ (decS v).length := by rw [decS_length]; exact decimal_length_pos v
  have h9 : (decS v).length ≤ 9 := by rw [decS_length]; exact decimal_length_le v hv
  refine ⟨(decS v).length, mem_Icc.2 ⟨h1, h9⟩, ?_, fun q hq => hd q (mem_Icc.1 hq).1 (mem_Icc.1 hq).2, hsp, by rw [hss]; exact hsid⟩
  have := hs.start
  rwa [hl] at this

theorem st_form3 (hs : Shows w [t0, s, t]) (ht : t.isSk = false) (sid : ℕ) (hsid : s.ndId = some sid) : form3P w sid := by
  obtain ⟨h1, h2, _⟩ := st_facts hs
  exact ⟨hs.start, by rw [h2]; exact hsid, by rw [h1]; exact ht⟩

theorem given_df (hs : Shows w (t0 :: .eq :: valS v)) : dfP w := by
  obtain ⟨_, _, hss, hl⟩ := sv_facts hs
  have h1 : 1 ≤ (decS v).length := by rw [decS_length]; exact decimal_length_pos v
  refine ⟨(t0 :: Sym.eq :: valS v).length, mem_Icc.2 ⟨by omega, hs.len⟩, hs.start, ?_⟩
  rw [hl, show (decS v).length + 3 - 1 = (decS v).length + 2 by omega]
  exact hss

theorem not_df_of_first (hf : firstSign w s) (hs : s ≠ .eq) : ¬ dfP w := by
  rintro ⟨k, hk, hst, he⟩
  have := firstSign_unique w ⟨k, mem_Icc.2 ⟨by have := (mem_Icc.1 hk).1; omega, (mem_Icc.1 hk).2⟩, hst, he⟩ hf
  exact hs this.symm

theorem st_not_df (hs : Shows w [t0, s, t]) : ¬ dfP w := by
  rintro ⟨k, hk, hst, _⟩
  have := (hs.isStart_iff k).1 hst
  simp at this
  have := (mem_Icc.1 hk).1
  omega

/-! ## V1 and V2 -/

theorem sv_v1_given (hs : Shows w (t0 :: .eq :: valS v)) (j b : ℕ) :
    (v1L3P w j b ∧ ¬ (fLtP w ∨ fGtP w)) ↔ (v / 10 ^ j % 10).testBit b = true := by
  have hf := sv_firstSign hs
  have hnl : ¬ fLtP w := fun h => by have := firstSign_unique w (lt_first w h) hf; simp at this
  have hng : ¬ fGtP w := fun h => by have := firstSign_unique w (gt_first w h) hf; simp at this
  have hnd := sv_no_divr hs (by simp)
  obtain ⟨hd, hsp, _, _⟩ := sv_facts hs
  have hdigs : digs w 1 (j + 1) ↔ j < (decS v).length := by
    constructor
    · intro h
      by_contra hc
      have := h ((decS v).length + 1) (mem_Icc.2 ⟨by omega, by omega⟩)
      rw [hsp] at this; simp [Sym.isDig] at this
    · intro h q hq
      exact hd q (mem_Icc.1 hq).1 (by have := (mem_Icc.1 hq).2; omega)
  unfold v1L3P v1bEx
  constructor
  · rintro ⟨h | ⟨c, hc, _, hdv, _⟩, _⟩
    · obtain ⟨hdg, hbit, _⟩ := h
      have hj := hdigs.1 hdg
      rw [sv_digit hs j hj] at hbit
      simp only [Sym.bitOf, Sym.code] at hbit
      rw [decimal_get v j (by rw [decS_length] at hj; exact hj)] at hbit
      exact hbit
    · exact absurd ⟨c, hc, hdv⟩ hnd
  · intro h
    have hj : j < (decS v).length := by
      by_contra hj
      rw [decS_length] at hj
      rw [decimal_small v j (by omega)] at h
      simp at h
    refine ⟨Or.inl ⟨hdigs.2 hj, ?_, hnd⟩, fun hc => hc.elim hnl hng⟩
    rw [sv_digit hs j hj]
    simp only [Sym.bitOf, Sym.code]
    rw [decimal_get v j (by rw [decS_length] at hj; exact hj)]
    exact h

theorem st_v1_eq (hs : Shows w [t0, s, t]) (ht : t.isSk = false) (j b : ℕ) : ¬ v1L3P w j b := by
  have hnd := st_no_divr hs ht
  unfold v1L3P v1bEx
  rintro (⟨hdg, _, _⟩ | ⟨c, hc, _, hdv, _⟩)
  · have := hdg 1 (mem_Icc.2 ⟨le_rfl, by omega⟩)
    rw [(st_facts hs).1] at this
    have : t.isSk = true := (Sym.isSk_iff _).2 (Or.inl this)
    rw [ht] at this; simp at this
  · exact hnd ⟨c, hc, hdv⟩

/-! ## Slots -/

theorem sv_opnd_given (hs : Shows w (t0 :: .eq :: valS v)) (p : ℕ) (hp : 1 ≤ p) : ¬ opnd w p := by
  obtain ⟨hd, hsp, hss, hl⟩ := sv_facts hs
  have hz := sv_opmN hs (by rfl)
  rintro (⟨hn, hb⟩ | hv)
  · have := (hs.inBody_iff p).1 hb
    rw [hl] at this
    by_cases h : p ≤ (decS v).length
    · have := (Sym.isSk_iff _).2 (Or.inl (hd p hp h)); rw [hn] at this; simp at this
    · rw [show p = (decS v).length + 1 by omega, hsp] at hn; simp [Sym.isSk, Sym.code] at hn
  · obtain ⟨n, hn, hb, hc⟩ := vendP_dest hv
    have hpd := vendP_dig w hv
    have hpd' : p ≤ (decS v).length := by
      by_contra h
      have := vendP_le hs hv
      rw [hl] at this
      have : p = (decS v).length + 1 := by omega
      rw [this, hsp] at hpd; simp [Sym.isDig] at hpd
    have he := vbase_end hd (by rw [hsp]; rfl) hp hpd' (mem_Icc.1 hn).1 hb
    rcases hc with h | ⟨_, h8 | h9⟩ | ⟨_, h2, hop⟩
    · have : opmN w ≠ 0 := by
        unfold opmN
        rw [Finset.card_ne_zero]
        refine ⟨p + n + 1, Finset.mem_filter.2 ⟨mem_Icc.2 ⟨by omega, ?_⟩, h⟩⟩
        have := (hs.inBody_iff _).1 h.2; have := hs.len; omega
      exact this hz
    · rw [show p + n + 1 = (decS v).length + 2 by omega, hss] at h8; simp [Sym.ndId, Sym.code] at h8
    · rw [show p + n + 1 = (decS v).length + 2 by omega, hss] at h9; simp [Sym.ndId, Sym.code] at h9
    · have := hd (p - 1) (by omega) (by omega)
      cases hh : w (p - 1) <;> simp_all [Sym.isDig, Sym.isOp]

theorem sv_opnd_rel (hs : Shows w (t0 :: s :: valS v)) (hv : v < 10 ^ 9) (hsid : s = .lt ∨ s = .gt) (p : ℕ) (hp : 1 ≤ p) :
    opnd w p ↔ p = 1 := by
  obtain ⟨hd, hsp, hss, hl⟩ := sv_facts hs
  have h1 : 1 ≤ (decS v).length := by rw [decS_length]; exact decimal_length_pos v
  have h9 : (decS v).length ≤ 9 := by rw [decS_length]; exact decimal_length_le v hv
  constructor
  · rintro (⟨hn, hb⟩ | hv')
    · have := (hs.inBody_iff p).1 hb
      rw [hl] at this
      by_cases h : p ≤ (decS v).length
      · have := (Sym.isSk_iff _).2 (Or.inl (hd p hp h)); rw [hn] at this; simp at this
      · rw [show p = (decS v).length + 1 by omega, hsp] at hn; simp [Sym.isSk, Sym.code] at hn
    · by_contra hne
      have hpd := vendP_dig w hv'
      have hpd' : p ≤ (decS v).length := by
        by_contra h
        have := vendP_le hs hv'
        rw [hl] at this
        have : p = (decS v).length + 1 := by omega
        rw [this, hsp] at hpd; simp [Sym.isDig] at hpd
      exact inner_no_vend (by omega) (hd (p - 1) (by omega) (by omega)) hv'
  · rintro rfl
    right
    refine ⟨(decS v).length, mem_Icc.2 ⟨h1, h9⟩, by have := hs.len; rw [hl] at this; omega, Or.inr ?_⟩
    have hvb : vbaseP w 1 (decS v).length :=
      ⟨fun q hq => hd q (mem_Icc.1 hq).1 (by have := (mem_Icc.1 hq).2; omega),
        by rw [show 1 + (decS v).length = (decS v).length + 1 by omega]; exact hsp⟩
    have hst : isStart w (1 + (decS v).length + 2) := by
      have := hs.start; rw [hl] at this; rwa [show 1 + (decS v).length + 2 = (decS v).length + 3 by omega]
    have hsv : w (1 + (decS v).length + 1) = s := by rw [show 1 + (decS v).length + 1 = (decS v).length + 2 by omega]; exact hss
    have hlen : 1 + (decS v).length + 2 ≤ 31 := by have := hs.len; rw [hl] at this; omega
    rcases hsid with rfl | rfl
    · exact Or.inl ⟨hlen, hvb, hst, by rw [hsv]; rfl, Or.inl rfl⟩
    · exact Or.inr (Or.inl ⟨hlen, hvb, hst, by rw [hsv]; rfl, Or.inl rfl⟩)

theorem st_opnd (hs : Shows w [t0, s, t]) (ht : t.isSk = false) (p : ℕ) (hp : 1 ≤ p) : opnd w p ↔ p = 1 := by
  constructor
  · rintro (⟨_, hb⟩ | hv)
    · have := (hs.inBody_iff p).1 hb; simp at this; omega
    · have := vendP_le hs hv; simp at this; omega
  · rintro rfl
    exact Or.inl ⟨by rw [(st_facts hs).1]; exact ht, (hs.inBody_iff 1).2 (by simp)⟩

/-- with no operator in the body, the slot of every place is 1 -/
theorem slot1_iff (hz : opmN w = 0) (p f : ℕ) (hf1 : 1 ≤ f) (hf2 : f ≤ 13) : slotP w p f ↔ f = 1 := by
  unfold slotP
  rw [opsL_zero hz]
  omega

/-- DIST after layer 6 when the operand places are exactly {1} and no operator stands in the body -/
theorem dist6P_one (hz : opmN w = 0) (ho : ∀ p, 1 ≤ p → (opnd w p ↔ p = 1)) (f p : ℕ) (hf1 : 1 ≤ f) (hf2 : f ≤ 13)
    (hp : 1 ≤ p) : dist6P w f p ↔ f = 1 ∧ p = 1 := by
  unfold dist6P nearest dist5P
  rw [show (((w p).isSk = false ∧ inBody w p) ∨ vendP w p) = opnd w p from rfl, ho p hp, slot1_iff hz p f hf1 hf2]
  constructor
  · rintro ⟨⟨h1, h2⟩, _⟩; exact ⟨h2, h1⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨h2, h1⟩, fun q hq => ?_⟩
    have := mem_Icc.1 hq
    omega

/-- DIST after layer 6 when there is no operand place -/
theorem dist6P_none (ho : ∀ p, 1 ≤ p → ¬ opnd w p) (f p : ℕ) (hp : 1 ≤ p) : ¬ dist6P w f p :=
  fun h => ho p hp h.1.1

end TM.Parse.Sem
