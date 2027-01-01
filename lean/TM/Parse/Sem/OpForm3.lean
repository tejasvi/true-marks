/-
TM.Parse.Sem.OpForm3: on a window that shows a valid operation line, the operand places of layer 5 are exactly the places
P i, the slot of P i is i + 1, and so after layers 6 and 7 every slot f <= m holds its operand's place P (f - 1), its number
flag, its HASNAME flag and its BCD bits, and the minus flags are the signs (lemma P, part P5).
-/
import TM.Parse.Sem.OpForm2

namespace TM.Parse.Sem

open Finset TM.System1

variable {w : ℕ → Sym} {t0 : Sym} {parts : List Part} {tl : List Sym}

/-- an operand place of layer 5 -/
def opnd (w : ℕ → Sym) (p : ℕ) : Prop := ((w p).isSk = false ∧ inBody w p) ∨ vendP w p

theorem opnd_le (hs : Shows w (opLine t0 parts tl)) {p : ℕ} (h : opnd w p) : p + 2 ≤ (opLine t0 parts tl).length := by
  rcases h with ⟨_, hb⟩ | hv
  · exact (hs.inBody_iff p).1 hb
  · have := vendP_le hs hv; omega

theorem sign_sg (ho : OpOK t0 parts tl) (i : ℕ) (hi : i < parts.length) : parts[i].1.isSg = true := by
  by_cases h0 : i = 0
  · subst h0; rw [ho.first]; rfl
  · exact Sym.isOp_isSg (ho.ops i hi (by omega))

theorem sg_not_dig {s : Sym} (h : s.isSg = true) : s.isDig = false ∧ s.isSk = true := by
  cases s <;> simp_all [Sym.isSg, Sym.isDig, Sym.isSk, Sym.code]

/-- the place below an operand holds no digit -/
theorem below_not_dig (ho : OpOK t0 parts tl) (hs : Shows w (opLine t0 parts tl)) (i : ℕ) (hi : i < parts.length) :
    (w (Pp parts tl i - 1)).isDig = false := by
  by_cases hl : i + 1 < parts.length
  · rw [← Qp_succ (tl := tl) i hl, show Qp parts tl (i + 1) + 1 - 1 = Qp parts tl (i + 1) by omega, sign_at hs (i + 1) hl]
    exact (sg_not_dig (sign_sg ho (i + 1) hl)).1
  · rw [Pp_last (tl := tl) i (by omega), show tl.length + 1 - 1 = tl.length by omega]
    have ht := tail_length ho
    have := tail_at hs 0 (by omega)
    rw [show tl.length - 0 = tl.length by omega] at this
    rw [this]
    rcases ho.tail with ⟨v, _, rfl⟩ | ⟨q, r, _, _, rfl⟩ <;> rfl

theorem atom_sp (hs : Shows w (opLine t0 parts tl)) (i : ℕ) (hi : i < parts.length) (v : ℕ)
    (hv : parts[i].2 = .num v) : w (Qp parts tl i - 1) = .sp := by
  have := atom_at hs i hi 0 (by rw [hv]; simp [GAtom.syms, valS])
  rw [show Qp parts tl i - 1 - 0 = Qp parts tl i - 1 by omega] at this
  rw [this]
  simp [hv, GAtom.syms, valS]

theorem atom_len_num (i : ℕ) (hi : i < parts.length) (v : ℕ) (hv : parts[i].2 = .num v) :
    Qp parts tl i = Pp parts tl i + (decS v).length + 1 := by
  rw [Qp_eq i hi, hv]; unfold Pp; simp only [GAtom.syms, valS, List.length_cons]
  all_goals omega

theorem atom_len_nm (i : ℕ) (hi : i < parts.length) (t : Sym) (hv : parts[i].2 = .nm t) :
    Qp parts tl i = Pp parts tl i + 1 := by
  rw [Qp_eq i hi, hv]; unfold Pp; simp [GAtom.syms]

/-- the digits of a number operand: place P + j holds digit j from the units -/
theorem atom_dig (hs : Shows w (opLine t0 parts tl)) (i : ℕ) (hi : i < parts.length) (v : ℕ)
    (hv : parts[i].2 = .num v) (j : ℕ) (hj : j < (decS v).length) :
    w (Pp parts tl i + j) = Sym.dig ((Alphabet.decimal v)[(Alphabet.decimal v).length - 1 - j]'(by
      rw [decS_length] at hj; omega)) := by
  have hq := atom_len_num (tl := tl) i hi v hv
  have := atom_at hs i hi ((decS v).length - j) (by rw [hv]; simp only [GAtom.syms, valS, List.length_cons]; omega)
  rw [show Qp parts tl i - 1 - ((decS v).length - j) = Pp parts tl i + j by omega] at this
  rw [this]
  have e : (decS v).length - j = ((decS v).length - 1 - j) + 1 := by omega
  simp only [hv, GAtom.syms, valS]
  rw [List.getElem_cons]
  split_ifs with h
  · omega
  · rw [decS_get]
    congr 2
    rw [decS_length]
    omega

theorem atom_dig' (hs : Shows w (opLine t0 parts tl)) (i : ℕ) (hi : i < parts.length) (v : ℕ)
    (hv : parts[i].2 = .num v) (j : ℕ) (hj : j < (decS v).length) : (w (Pp parts tl i + j)).isDig = true := by
  rw [atom_dig hs i hi v hv j hj]; rfl

/-- inside part i, only P i is an operand place -/
theorem part_opnd (ho : OpOK t0 parts tl) (hs : Shows w (opLine t0 parts tl)) (i : ℕ) (hi : i < parts.length) (p : ℕ)
    (h1 : Pp parts tl i ≤ p) (h2 : p ≤ Qp parts tl i) (h : opnd w p) : p = Pp parts tl i := by
  by_contra hne
  have noDig : ∀ s : Sym, w p = s → s.isDig = false → s.isSk = true → False := by
    intro s hs' hd hk
    rcases h with ⟨hn, _⟩ | hv
    · rw [hs', hk] at hn; simp at hn
    · have := vendP_dig w hv; rw [hs', hd] at this; simp at this
  by_cases hq : p = Qp parts tl i
  · subst hq
    have := sign_at hs i hi
    exact noDig _ this (sg_not_dig (sign_sg ho i hi)).1 (sg_not_dig (sign_sg ho i hi)).2
  · cases ha : parts[i].2 with
    | nm t =>
      have := atom_len_nm (tl := tl) i hi t ha
      omega
    | num v =>
      have hl := atom_len_num (tl := tl) i hi v ha
      by_cases hsp : p = Qp parts tl i - 1
      · subst hsp
        exact noDig .sp (atom_sp hs i hi v ha) rfl rfl
      · -- a digit above the units digit
        have hd := atom_dig' hs i hi v ha (p - Pp parts tl i) (by omega)
        rw [show Pp parts tl i + (p - Pp parts tl i) = p by omega] at hd
        have hd' := atom_dig' hs i hi v ha (p - 1 - Pp parts tl i) (by omega)
        rw [show Pp parts tl i + (p - 1 - Pp parts tl i) = p - 1 by omega] at hd'
        rcases h with ⟨hn, _⟩ | hv
        · have : (w p).isSk = true := (Sym.isSk_iff _).2 (Or.inl hd)
          rw [hn] at this; simp at this
        · have hP := tail_lt_Pp (parts := parts) (tl := tl) i hi
          exact inner_no_vend (by omega) hd' hv

theorem Qp_ge (ho : OpOK t0 parts tl) (i : ℕ) (hi : i < parts.length) : Qp parts tl i + 2 * i ≤ Qp parts tl 0 := by
  induction i with
  | zero => omega
  | succ i ih =>
    have := ih (by omega)
    have := Qp_succ (tl := tl) i hi
    have := Pp_lt_Qp (parts := parts) (tl := tl) i (by omega)
    omega

theorem m_le (ho : OpOK t0 parts tl) : parts.length ≤ 13 := by
  have hm : 0 < parts.length := by have := ho.two; omega
  have h1 := Qp_ge ho (parts.length - 1) (by omega)
  have h2 := Pp_lt_Qp (parts := parts) (tl := tl) (parts.length - 1) (by omega)
  have h3 := Pp_last (parts := parts) (tl := tl) (parts.length - 1) (by omega)
  have h4 := tail_length ho
  have h5 := ho.len
  rw [ho.k_eq] at h5
  omega

/-- the operand of part i gives an operand place at P i -/
theorem opnd_Pp (ho : OpOK t0 parts tl) (hs : Shows w (opLine t0 parts tl)) (i : ℕ) (hi : i < parts.length) :
    opnd w (Pp parts tl i) := by
  have hm2 := ho.two
  have hk := ho.k_eq
  have hlen := ho.len
  have hPQ := Pp_lt_Qp (parts := parts) (tl := tl) i hi
  have hQ0 : Qp parts tl i ≤ Qp parts tl 0 := by have := Qp_ge ho i hi; omega
  cases ha : parts[i].2 with
  | nm t =>
    left
    have := atom_at hs i hi 0 (by rw [ha]; simp [GAtom.syms])
    rw [show Qp parts tl i - 1 - 0 = Pp parts tl i by rw [atom_len_nm (tl := tl) i hi t ha]; omega] at this
    have hok := ho.atoms i hi
    rw [ha] at hok
    refine ⟨?_, (hs.inBody_iff _).2 (by omega)⟩
    rw [this]
    simp only [ha, GAtom.syms, List.getElem_cons_zero]
    exact hok
  | num v =>
    right
    have hok := ho.atoms i hi
    rw [ha] at hok
    have hd1 := decimal_length_pos v
    have hd9 := decimal_length_le v hok
    rw [← decS_length] at hd1 hd9
    have hl := atom_len_num (tl := tl) i hi v ha
    set d := (decS v).length with hdd
    have hvb : vbaseP w (Pp parts tl i) d := by
      refine ⟨fun q hq => ?_, ?_⟩
      · have hq' := mem_Icc.1 hq
        have := atom_dig' hs i hi v ha (q - Pp parts tl i) (by omega)
        rwa [show Pp parts tl i + (q - Pp parts tl i) = q by omega] at this
      · have := atom_sp hs i hi v ha
        rwa [show Qp parts tl i - 1 = Pp parts tl i + d by omega] at this
    have hlast : lastP w (Pp parts tl i) := Or.inr (below_not_dig ho hs i hi)
    refine ⟨d, mem_Icc.2 ⟨hd1, hd9⟩, by omega, ?_⟩
    by_cases h0 : i = 0
    · subst h0
      right; right; right
      have h1s := sign_at hs 1 (by omega)
      have hq1 : Qp parts tl 1 + 1 = Pp parts tl 0 := Qp_succ (tl := tl) 0 (by omega)
      refine ⟨by omega, ?_, hvb, ?_, ?_, ?_⟩
      · have := tail_lt_Pp (parts := parts) (tl := tl) 0 (by omega); have := tail_length ho; omega
      · rw [show Pp parts tl 0 + d + 2 = (opLine t0 parts tl).length by omega]; exact hs.start
      · rw [show Pp parts tl 0 + d + 1 = Qp parts tl 0 by omega, sign_at hs 0 (by omega), ho.first]
      · rw [show Pp parts tl 0 - 1 = Qp parts tl 1 by omega, h1s]; exact ho.ops 1 (by omega) le_rfl
    · left
      have hQi : Qp parts tl i + 1 ≤ Pp parts tl 0 := by
        have := Qp_lt_Pp (parts := parts) (tl := tl) (i := 0) (j := i) (by omega) hi; omega
      have := Pp_lt_Qp (parts := parts) (tl := tl) 0 (by omega)
      refine ⟨by omega, hvb, ⟨?_, (hs.inBody_iff _).2 (by omega)⟩, hlast⟩
      rw [show Pp parts tl i + d + 1 = Qp parts tl i by omega, sign_at hs i hi]
      exact ho.ops i hi (by omega)

/-- the operand places are exactly the places P i -/
theorem opnd_iff (ho : OpOK t0 parts tl) (hs : Shows w (opLine t0 parts tl)) (p : ℕ) (hp : 1 ≤ p) :
    opnd w p ↔ ∃ i, ∃ hi : i < parts.length, p = Pp parts tl i := by
  constructor
  · intro h
    have hle := opnd_le hs h
    rw [ho.k_eq] at hle
    rcases cover (parts := parts) (tl := tl) (by have := ho.two; omega) p hp (by omega) with ht | ⟨i, hi, h1, h2, _⟩
    · have := tail_no_opnd ho hs p hp ht
      rcases h with ⟨hn, _⟩ | hv
      · rw [this.1] at hn; simp at hn
      · exact absurd hv this.2
    · exact ⟨i, hi, part_opnd ho hs i hi p h1 h2 h⟩
  · rintro ⟨i, hi, rfl⟩
    exact opnd_Pp ho hs i hi

theorem Pp_inj {i j : ℕ} (hi : i < parts.length) (hj : j < parts.length) (h : Pp parts tl i = Pp parts tl j) : i = j := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have := Qp_lt_Pp (parts := parts) (tl := tl) hlt hj
    have := Pp_lt_Qp (parts := parts) (tl := tl) j hj
    omega
  · have := Qp_lt_Pp (parts := parts) (tl := tl) hlt hi
    have := Pp_lt_Qp (parts := parts) (tl := tl) i hi
    omega

/-! ## Slots -/

/-- DIST[f][p] after layer 5: slot f holds operand f - 1 at P (f - 1) -/
theorem dist5P_iff (ho : OpOK t0 parts tl) (hs : Shows w (opLine t0 parts tl)) (f p : ℕ) (hf1 : 1 ≤ f) (hf2 : f ≤ 13)
    (hp : 1 ≤ p) : dist5P w f p ↔ f - 1 < parts.length ∧ p = Pp parts tl (f - 1) := by
  have hm := m_le ho
  unfold dist5P
  rw [show (((w p).isSk = false ∧ inBody w p) ∨ vendP w p) = opnd w p from rfl, opnd_iff ho hs p hp]
  constructor
  · rintro ⟨⟨i, hi, rfl⟩, hsl⟩
    unfold slotP at hsl
    rw [opsL_Pp ho hs i hi] at hsl
    have : i = f - 1 := by omega
    subst this
    exact ⟨hi, rfl⟩
  · rintro ⟨hi, rfl⟩
    refine ⟨⟨f - 1, hi, rfl⟩, ?_⟩
    unfold slotP
    rw [opsL_Pp ho hs (f - 1) hi]
    omega

theorem dist6P_iff (ho : OpOK t0 parts tl) (hs : Shows w (opLine t0 parts tl)) (f p : ℕ) (hf1 : 1 ≤ f) (hf2 : f ≤ 13)
    (hp : 1 ≤ p) : dist6P w f p ↔ f - 1 < parts.length ∧ p = Pp parts tl (f - 1) := by
  unfold dist6P nearest
  rw [dist5P_iff ho hs f p hf1 hf2 hp]
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h, fun q hq hd => ?_⟩
    have hq' := mem_Icc.1 hq
    rw [dist5P_iff ho hs f q hf1 hf2 hq'.1] at hd
    omega

theorem Pp_le (ho : OpOK t0 parts tl) (i : ℕ) (hi : i < parts.length) : 1 ≤ Pp parts tl i ∧ Pp parts tl i ≤ 31 := by
  have := Pp_lt_Qp (parts := parts) (tl := tl) i hi
  have := Qp_ge ho i hi
  have := ho.len
  rw [ho.k_eq] at this
  unfold Pp at *
  omega

theorem usedP_iff (ho : OpOK t0 parts tl) (hs : Shows w (opLine t0 parts tl)) (f : ℕ) (hf1 : 1 ≤ f) (hf2 : f ≤ 13) :
    usedP w f ↔ f - 1 < parts.length := by
  unfold usedP
  constructor
  · rintro ⟨p, hp, hd⟩
    exact ((dist6P_iff ho hs f p hf1 hf2 (mem_Icc.1 hp).1).1 hd).1
  · intro h
    have := Pp_le ho (f - 1) h
    exact ⟨Pp parts tl (f - 1), mem_Icc.2 this, (dist6P_iff ho hs f _ hf1 hf2 this.1).2 ⟨h, rfl⟩⟩

theorem numP_iff (ho : OpOK t0 parts tl) (hs : Shows w (opLine t0 parts tl)) (f : ℕ) (hf1 : 1 ≤ f) (hf2 : f ≤ 13) :
    numP w f ↔ ∃ hi : f - 1 < parts.length, ∃ v, parts[f - 1].2 = .num v := by
  unfold numP
  constructor
  · rintro ⟨e, he, hd, hdig⟩
    obtain ⟨hi, rfl⟩ := (dist6P_iff ho hs f e hf1 hf2 (mem_Icc.1 he).1).1 hd
    refine ⟨hi, ?_⟩
    cases ha : parts[f - 1].2 with
    | nm t =>
      have := atom_at hs (f - 1) hi 0 (by rw [ha]; simp [GAtom.syms])
      rw [show Qp parts tl (f - 1) - 1 - 0 = Pp parts tl (f - 1) by rw [atom_len_nm (tl := tl) _ hi t ha]; omega] at this
      have hok := ho.atoms (f - 1) hi
      rw [ha] at hok
      rw [this] at hdig
      simp only [ha, GAtom.syms, List.getElem_cons_zero] at hdig
      have : t.isSk = true := (Sym.isSk_iff _).2 (Or.inl hdig)
      unfold GAtom.ok at hok
      rw [hok] at this; simp at this
    | num v => exact ⟨v, rfl⟩
  · rintro ⟨hi, v, hv⟩
    have hP := Pp_le ho (f - 1) hi
    refine ⟨Pp parts tl (f - 1), mem_Icc.2 hP, (dist6P_iff ho hs f _ hf1 hf2 hP.1).2 ⟨hi, rfl⟩, ?_⟩
    have := atom_dig' hs (f - 1) hi v hv 0 (by have := decimal_length_pos v; rw [decS_length]; omega)
    simpa using this

theorem hasP_iff (ho : OpOK t0 parts tl) (hs : Shows w (opLine t0 parts tl)) (f : ℕ) (hf1 : 1 ≤ f) (hf2 : f ≤ 13) :
    hasP w f ↔ ∃ hi : f - 1 < parts.length, ∃ t, parts[f - 1].2 = .nm t := by
  unfold hasP
  constructor
  · rintro ⟨e, he, hd, hsk⟩
    obtain ⟨hi, rfl⟩ := (dist6P_iff ho hs f e hf1 hf2 (mem_Icc.1 he).1).1 hd
    refine ⟨hi, ?_⟩
    cases ha : parts[f - 1].2 with
    | nm t => exact ⟨t, rfl⟩
    | num v =>
      have := atom_dig' hs (f - 1) hi v ha 0 (by have := decimal_length_pos v; rw [decS_length]; omega)
      simp only [Nat.add_zero] at this
      have : (w (Pp parts tl (f - 1))).isSk = true := (Sym.isSk_iff _).2 (Or.inl this)
      rw [hsk] at this; simp at this
  · rintro ⟨hi, t, ht⟩
    have hP := Pp_le ho (f - 1) hi
    refine ⟨Pp parts tl (f - 1), mem_Icc.2 hP, (dist6P_iff ho hs f _ hf1 hf2 hP.1).2 ⟨hi, rfl⟩, ?_⟩
    have := atom_at hs (f - 1) hi 0 (by rw [ht]; simp [GAtom.syms])
    rw [show Qp parts tl (f - 1) - 1 - 0 = Pp parts tl (f - 1) by rw [atom_len_nm (tl := tl) _ hi t ht]; omega] at this
    rw [this]
    have hok := ho.atoms (f - 1) hi
    rw [ht] at hok
    simp only [ht, GAtom.syms, List.getElem_cons_zero]
    exact hok

end TM.Parse.Sem
