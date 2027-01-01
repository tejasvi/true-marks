/-
TM.Parse.Sem.Lex4: soundness of the layer parse for the operation lines (lemma P, part P5): a window with the form product,
exact division, //, % or sum and no bad neighbour shows an operation line of that kind.
-/
import TM.Parse.Sem.Lex3

namespace TM.Parse.Sem

open Finset TM.System1

variable {w : ℕ → Sym}

/-- the ␣= at e: the line's sign places above it, and the first sign ␣= at k - 1 -/
theorem eq_place {k e : ℕ} (hk : isStart w k) (hk3 : 3 ≤ k) (hk1 : w (k - 1) = .eq) (he1 : 1 ≤ e) (he : w e = .eq)
    (hbelow : ∀ p, 1 ≤ p → p < e → w p ≠ .eq ∧ w p ≠ .br) (hc1 : 1 ≤ cntN w 1) : e + 2 ≤ k := by
  have hek : e ≤ k := by
    by_contra hc
    by_cases h1 : k + 1 < e
    · exact (hbelow (k + 1) (by omega) h1).2 hk.1
    · rw [show e = k + 1 by omega] at he
      rw [hk.1] at he; simp at he
  have hne : e ≠ k := by
    intro h
    exact (hbelow (k - 1) (by omega) (by omega)).1 hk1
  have hne1 : e ≠ k - 1 := by
    intro h
    unfold cntN at hc1
    obtain ⟨p, hp⟩ := Finset.card_pos.1 hc1
    rw [Finset.mem_filter] at hp
    obtain ⟨hp1, ⟨k', hk', hst⟩, hid⟩ := hp
    have := isStart_unique w hst hk
    subst this
    rw [ndId_eq] at hid
    exact (hbelow p (mem_Icc.1 hp1).1 (by have := (mem_Icc.1 hk').1; omega)).1 hid
  omega

theorem countP_parts_op (ps : List Part) (hps : ∀ pa ∈ ps, pa.1.isOp = true ∧ pa.2.ok) :
    (ps.flatMap partS).countP (fun s => decide (s.isOp = true)) = ps.length := by
  rw [countP_parts ps (fun pa h => (hps pa h).2) _ (fun pa h => countP_op_atom _ (hps pa h).2)]
  rw [List.countP_eq_length.2 (fun s hs => by
    rw [List.mem_map] at hs
    obtain ⟨pa, hpa, rfl⟩ := hs
    simp [(hps pa hpa).1])]
  simp

theorem tail_no_op {tl : List Sym} (ht : tail1 tl ∨ tail2 tl) : tl.countP (fun s => decide (s.isOp = true)) = 0 := by
  rcases ht with ⟨v, _, rfl⟩ | ⟨q, r, _, _, rfl⟩
  · simp only [valS, List.countP_cons, decS_no_op v]
    simp [Sym.isOp]
  · simp only [valS, List.countP_append, List.countP_cons, List.countP_nil, decS_no_op q, decS_no_op r]
    simp [Sym.isOp]

/-- **an operation line read off the window**: the body between the first sign and the ␣= at e holds operands joined by
operators, and the places below e hold the tail -/
theorem lex_body {k e : ℕ} (hk : isStart w k) (hk31 : k ≤ 31) (hk3 : 3 ≤ k) (hk1 : w (k - 1) = .eq)
    (hg : ∀ p, 1 ≤ p → p + 2 ≤ k → goodPair (w (p + 1)) (w p)) (h7 : bpN w 7 = 0) (h8 : bpN w 8 = 0)
    (he1 : 1 ≤ e) (he : w e = .eq) (hek : e + 2 ≤ k)
    (hmid : ∀ q, e < q → q + 2 ≤ k → ((w q).isSg = true → (w q).isOp = true) ∧ w q ≠ .cm)
    (hop : 1 ≤ opmN w) {tl : List Sym} (htl : segE w e 0 = tl) (ht : tail1 tl ∨ tail2 tl) :
    ∃ parts, OpOK (w k) parts tl ∧ segE w k 0 = opLine (w k) parts tl := by
  have hek' : e < k - 2 := by
    by_contra hc
    have : e = k - 2 := by omega
    obtain ⟨g1, -⟩ := hg (k - 2) (by omega) (by omega)
    rw [show k - 2 + 1 = k - 1 by omega, hk1] at g1
    rcases g1 rfl with h | h
    · rw [← this, he] at h; simp at h
    · rw [← this, he] at h; simp [Sym.isSk, Sym.code] at h
  obtain ⟨a, ps, haok, hps, hae⟩ := body_parts hk hk31 hg h7 h8 he1 (by rw [he]; rfl) hmid (k - 2) hek' (by omega)
    (by rw [show k - 2 + 1 = k - 1 by omega, hk1]; rfl)
  have hline : segE w k 0 = opLine (w k) ((.eq, a) :: ps) tl := by
    rw [segE_line (by omega), segE_append (show 0 ≤ e by omega) (show e ≤ k - 2 by omega), hae, htl, hk1]
    simp [opLine, partS]
  refine ⟨(.eq, a) :: ps, ⟨not_br_start hk (by omega) le_rfl, ?_, rfl, ?_, ?_, ht, ?_⟩, hline⟩
  · -- at least two parts: the body has an operator
    have hc := opmN_segE hk hk31 (by omega)
    rw [segE_append (show 0 ≤ e by omega) (show e ≤ k - 2 by omega), hae, htl, List.countP_append,
      List.countP_append, countP_op_atom a haok, countP_parts_op ps hps, tail_no_op ht] at hc
    simp only [List.length_cons]
    omega
  · intro i hi hi1
    cases i with
    | zero => omega
    | succ i => exact (hps _ (List.getElem_mem _)).1
  · intro i hi
    cases i with
    | zero => exact haok
    | succ i => exact (hps _ (List.getElem_mem _)).2
  · rw [← hline, segE_length]; omega

/-- the places of the tail ␣= VALUE: nothing there is ␣= or a break -/
theorem tail1_below {n : ℕ} (hd : digs w 1 n) (hsp : w (n + 1) = .sp) :
    ∀ p, 1 ≤ p → p < n + 2 → w p ≠ .eq ∧ w p ≠ .br := by
  intro p h1 h2
  by_cases hp : p ≤ n
  · have := hd p (mem_Icc.2 ⟨h1, hp⟩)
    exact ⟨fun h => by rw [h] at this; simp [Sym.isDig] at this, fun h => by rw [h] at this; simp [Sym.isDig] at this⟩
  · rw [show p = n + 1 by omega, hsp]; simp

theorem tail2_below {c a : ℕ} (hc3 : 3 ≤ c) (h : e2P w c a) :
    ∀ p, 1 ≤ p → p < c + a + 2 → w p ≠ .eq ∧ w p ≠ .br := by
  obtain ⟨⟨hd1, hsp1, hcm⟩, hd2, hsp2, _⟩ := h
  intro p h1 h2
  have dig : (w p).isDig = true → w p ≠ .eq ∧ w p ≠ .br := fun hh =>
    ⟨fun h => by rw [h] at hh; simp [Sym.isDig] at hh, fun h => by rw [h] at hh; simp [Sym.isDig] at hh⟩
  by_cases hp1 : p ≤ c - 2
  · exact dig (hd1 p (mem_Icc.2 ⟨h1, hp1⟩))
  · by_cases hp2 : p = c - 1
    · rw [hp2, hsp1]; simp
    · by_cases hp3 : p = c
      · rw [hp3, hcm]; simp
      · by_cases hp4 : p ≤ c + a
        · exact dig (hd2 p (mem_Icc.2 ⟨by omega, hp4⟩))
        · rw [show p = c + a + 1 by omega, hsp2]; simp

/-- **an operation line read off the window** from the form's facts -/
theorem lex_op (hnb : noBP w) (hs0 : s0eqP w) (hc1 : 1 ≤ cntN w 1) (hc2 : ¬ 2 ≤ cntN w 1)
    (hlg : ¬ 1 ≤ cntN w 8 + cntN w 9) (hop : 1 ≤ opmN w)
    (htail : (e1Ex w ∧ ¬ 1 ≤ cntN w 10) ∨ (e2Ex w ∧ ¬ 2 ≤ cntN w 10)) :
    ∃ k, isStart w k ∧ k ≤ 31 ∧ ∃ parts tl, OpOK (w k) parts tl ∧ segE w k 0 = opLine (w k) parts tl ∧
      ((e1Ex w ∧ tail1 tl) ∨ (e2Ex w ∧ tail2 tl)) := by
  obtain ⟨k, hkr, hk, hk1⟩ := hs0
  have hk31 := (mem_Icc.1 hkr).2
  have hk3 := (mem_Icc.1 hkr).1
  have hg := good_of_noBP hnb hk hk31
  have h7 : bpN w 7 = 0 := hnb.2.2.2.2.2.2.1
  have h8 : bpN w 8 = 0 := hnb.2.2.2.2.2.2.2
  have hb : ∀ p, p + 2 ≤ k → inBody w p := fun p hp => ⟨k, mem_Icc.2 ⟨hp, hk31⟩, hk⟩
  -- a sign place above the ␣= at e is an operator, unless a count says otherwise
  have sgop : ∀ e q, 1 ≤ e → w e = .eq → e + 2 ≤ k → e < q → q + 2 ≤ k → (w q).isSg = true → (w q).isOp = true := by
    intro e q he1 he hek heq hqk hsg
    have hcnt : ∀ i, (w q).ndId = some i → 1 ≤ cntN w i :=
      fun i hi => one_le_card (mem_Icc.2 ⟨by omega, by omega⟩) ⟨hb q hqk, hi⟩
    cases hs : w q with
    | eq =>
      exact absurd (two_le_card (P := cntP w 1) (mem_Icc.2 ⟨he1, by omega⟩) (mem_Icc.2 ⟨by omega, by omega⟩)
        (by omega) ⟨hb e hek, by rw [he]; rfl⟩ ⟨hb q hqk, by rw [hs]; rfl⟩) hc2
    | lt => have := hcnt 8 (by rw [hs]; rfl); omega
    | gt => have := hcnt 9 (by rw [hs]; rfl); omega
    | _ => simp_all [Sym.isSg, Sym.isOp]
  rcases htail with ⟨⟨n, hn, hd, hsp, heq⟩, hcm⟩ | ⟨⟨c, hc, a, ha, hca, he2⟩, hcm⟩
  · have hn' := mem_Icc.1 hn
    have hek := eq_place hk hk3 hk1 (by omega) heq (tail1_below hd hsp) hc1
    obtain ⟨v, hv, hdv⟩ := lex_value hk hk31 h7 hn'.1 hn'.2 (by omega) hd hsp
    have htl : segE w (n + 2) 0 = Sym.eq :: valS v := by
      rw [segE_cons (by omega), segE_cons (by omega), show n + 2 - 1 = n + 1 by omega,
        show n + 1 - 1 = n by omega, hdv, heq, hsp]
      rfl
    obtain ⟨parts, hok, hline⟩ := lex_body hk hk31 hk3 hk1 hg h7 h8 (by omega) heq hek
      (fun q h1 h2 => ⟨sgop (n + 2) q (by omega) heq hek h1 h2, fun h => by
        have := one_le_card (P := cntP w 10) (a := 1) (b := 29) (mem_Icc.2 ⟨by omega, by omega⟩) ⟨hb q h2, by rw [h]; rfl⟩
        exact hcm this⟩) hop htl (Or.inl ⟨v, hv, rfl⟩)
    exact ⟨k, hk, hk31, parts, _, hok, hline, Or.inl ⟨⟨n, hn, hd, hsp, heq⟩, ⟨v, hv, rfl⟩⟩⟩
  · have hc' := mem_Icc.1 hc
    have ha' := mem_Icc.1 ha
    obtain ⟨⟨hd1, hsp1, hcmc⟩, hd2, hsp2, heq⟩ := he2
    have hek := eq_place hk hk3 hk1 (by omega) heq (tail2_below hc'.1 ⟨⟨hd1, hsp1, hcmc⟩, hd2, hsp2, heq⟩) hc1
    obtain ⟨q, hq, hdq⟩ := lex_value' hk hk31 h7 ha'.1 ha'.2 (by omega) hd2 hsp2
    obtain ⟨r, hr, hdr⟩ := lex_value hk hk31 h7 (n := c - 2) (by omega) (by omega) (by omega) hd1
      (by rw [show c - 2 + 1 = c - 1 by omega]; exact hsp1)
    have htl : segE w (c + a + 2) 0 = [Sym.eq] ++ valS q ++ [Sym.cm] ++ valS r := by
      rw [segE_cons (by omega), segE_cons (by omega), show c + a + 2 - 1 = c + a + 1 by omega,
        show c + a + 1 - 1 = c + a by omega, segE_append (show 0 ≤ c by omega) (show c ≤ c + a by omega), hdq,
        segE_cons (by omega), segE_cons (by omega), show c - 1 - 1 = c - 2 by omega, hdr, heq, hsp2, hcmc, hsp1]
      simp [valS]
    obtain ⟨parts, hok, hline⟩ := lex_body hk hk31 hk3 hk1 hg h7 h8 (by omega) heq hek
      (fun q' h1 h2 => ⟨sgop (c + a + 2) q' (by omega) heq hek h1 h2, fun h => by
        have := two_le_card (P := cntP w 10) (a := 1) (b := 29) (mem_Icc.2 ⟨by omega, by omega⟩) (mem_Icc.2 ⟨by omega, by omega⟩)
          (show c ≠ q' by omega) ⟨hb c (by omega), by rw [hcmc]; rfl⟩ ⟨hb q' h2, by rw [h]; rfl⟩
        exact hcm this⟩) hop htl (Or.inr ⟨q, r, hq, hr, rfl⟩)
    exact ⟨k, hk, hk31, parts, _, hok, hline,
      Or.inr ⟨⟨c, hc, a, ha, hca, ⟨hd1, hsp1, hcmc⟩, hd2, hsp2, heq⟩, ⟨q, r, hq, hr, rfl⟩⟩⟩

end TM.Parse.Sem
