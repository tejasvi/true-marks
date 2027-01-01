/-
TM.Parse.Sem.Lex5: **soundness of the layer parse** (lemma P, part P5): a window with one form and no bad neighbour shows a
valid generalized line.
-/
import TM.Parse.Sem.Lex4

namespace TM.Parse.Sem

open Finset TM.System1

variable {w : ℕ → Sym}

theorem e1_e2_excl : ¬ (e1Ex w ∧ e2Ex w) := by
  rintro ⟨⟨n, hn, hd, hsp, heq⟩, ⟨c, hc, a, ha, _, ⟨hd1, hsp1, hcm⟩, _⟩⟩
  have hc3 := (mem_Icc.1 hc).1
  -- the first non-digit above place 1 is the space: at n + 1 and at c - 1
  have h1 : c - 1 = n + 1 := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have := hd (c - 1) (mem_Icc.2 ⟨by omega, by omega⟩)
      rw [hsp1] at this; simp [Sym.isDig] at this
    · have := hd1 (n + 1) (mem_Icc.2 ⟨by omega, by omega⟩)
      rw [hsp] at this; simp [Sym.isDig] at this
  rw [show c = n + 2 by omega, heq] at hcm
  simp at hcm

theorem form3_segE {sid : ℕ} (h : form3P w sid) : segE w 3 0 = [w 3, w 2, w 1] := by
  rw [segE_cons (by omega), segE_cons (by omega), segE_cons (by omega), segE_nil (by omega)]

/-- the single later sign of a two-part line is the operator of class j -/
theorem sign_of_cnt {t0 : Sym} {parts : List Part} {tl : List Sym} (ho : OpOK t0 parts tl) (hs : Shows w (opLine t0 parts tl))
    (h2 : parts.length = 2) (j : ℕ) (hj : 1 ≤ j) (htl : tl.countP (fun s => decide (s.ndId = some j)) = 0)
    (hc : 1 ≤ cntN w j) : (parts[1]'(by omega)).1.ndId = some j := by
  rw [cntN_op ho hs j hj, later_two h2, htl, count_one] at hc
  by_contra h
  rw [if_neg h] at hc
  omega

/-- **soundness**: a window with exactly one form and no bad neighbour shows a valid generalized line -/
theorem lex (hf : formsP w) (hnb : noBP w) : ∃ k, isStart w k ∧ k ≤ 31 ∧ ∃ g : GenLine, g.ok ∧ segE w k 0 = g.syms := by
  rcases hf with ⟨n, hn, h⟩ | hB | hlt | hgt | h3
  · -- given
    obtain ⟨v, hv, he⟩ := lex_formN hnb hn h
    have hn' := mem_Icc.1 hn
    have heq : w (n + 2) = .eq := (ndId_eq _).1 h.2.2.2
    refine ⟨n + 3, h.1, by omega, .given (w (n + 3)) v, ⟨not_br_start h.1 (by omega) le_rfl, hv⟩, ?_⟩
    rw [he, heq]; rfl
  · rcases hB with hP | hE | hQ | hR | hS
    · obtain ⟨hs0, hc1, hop, he1, hc4, hc2, hlg, hop2, hcm⟩ := hP
      obtain ⟨k, hk, hk31, parts, tl, ho, hline, htl⟩ := lex_op hnb hs0 hc1 hc2 hlg hop (Or.inl ⟨he1, hcm⟩)
      have hs : Shows w (opLine (w k) parts tl) := hline ▸ shows_segE hk hk31
      have hm := opmN_op ho hs
      have h2 : parts.length = 2 := by have := ho.two; omega
      rcases htl with ⟨_, v, hv, rfl⟩ | ⟨he2, _⟩
      · have hsg := sign_of_cnt ho hs h2 4 (by norm_num) (by rw [tail_id_one v 4 (by norm_num)]; rfl) hc4
        rw [ndId_ti] at hsg
        exact ⟨k, hk, hk31, .op (w k) parts _, ⟨ho, Or.inl ⟨h2, Or.inl hsg, v, hv, rfl⟩⟩, hline⟩
      · exact absurd ⟨he1, he2⟩ e1_e2_excl
    · obtain ⟨hs0, hc1, hop, he1, hc5, hc2, hlg, hop2, hcm⟩ := hE
      obtain ⟨k, hk, hk31, parts, tl, ho, hline, htl⟩ := lex_op hnb hs0 hc1 hc2 hlg hop (Or.inl ⟨he1, hcm⟩)
      have hs : Shows w (opLine (w k) parts tl) := hline ▸ shows_segE hk hk31
      have hm := opmN_op ho hs
      have h2 : parts.length = 2 := by have := ho.two; omega
      rcases htl with ⟨_, v, hv, rfl⟩ | ⟨he2, _⟩
      · have hsg := sign_of_cnt ho hs h2 5 (by norm_num) (by rw [tail_id_one v 5 (by norm_num)]; rfl) hc5
        rw [ndId_dv] at hsg
        exact ⟨k, hk, hk31, .op (w k) parts _, ⟨ho, Or.inl ⟨h2, Or.inr hsg, v, hv, rfl⟩⟩, hline⟩
      · exact absurd ⟨he1, he2⟩ e1_e2_excl
    · obtain ⟨hs0, hc1, hop, he2, hc6, hc10, hc2, hlg, hop2, hcm⟩ := hQ
      obtain ⟨k, hk, hk31, parts, tl, ho, hline, htl⟩ := lex_op hnb hs0 hc1 hc2 hlg hop (Or.inr ⟨he2, hcm⟩)
      have hs : Shows w (opLine (w k) parts tl) := hline ▸ shows_segE hk hk31
      have hm := opmN_op ho hs
      have h2 : parts.length = 2 := by have := ho.two; omega
      rcases htl with ⟨he1, _⟩ | ⟨_, q, r, hq, hr, rfl⟩
      · exact absurd ⟨he1, he2⟩ e1_e2_excl
      · have hsg := sign_of_cnt ho hs h2 6 (by norm_num) (by rw [tail_id_two q r 6 (by norm_num)]; rfl) hc6
        rw [ndId_fd] at hsg
        exact ⟨k, hk, hk31, .op (w k) parts _, ⟨ho, Or.inr (Or.inl ⟨h2, Or.inl hsg, q, r, hq, hr, rfl⟩)⟩, hline⟩
    · obtain ⟨hs0, hc1, hop, he2, hc7, hc10, hc2, hlg, hop2, hcm⟩ := hR
      obtain ⟨k, hk, hk31, parts, tl, ho, hline, htl⟩ := lex_op hnb hs0 hc1 hc2 hlg hop (Or.inr ⟨he2, hcm⟩)
      have hs : Shows w (opLine (w k) parts tl) := hline ▸ shows_segE hk hk31
      have hm := opmN_op ho hs
      have h2 : parts.length = 2 := by have := ho.two; omega
      rcases htl with ⟨he1, _⟩ | ⟨_, q, r, hq, hr, rfl⟩
      · exact absurd ⟨he1, he2⟩ e1_e2_excl
      · have hsg := sign_of_cnt ho hs h2 7 (by norm_num) (by rw [tail_id_two q r 7 (by norm_num)]; rfl) hc7
        rw [ndId_mo] at hsg
        exact ⟨k, hk, hk31, .op (w k) parts _, ⟨ho, Or.inr (Or.inl ⟨h2, Or.inr hsg, q, r, hq, hr, rfl⟩)⟩, hline⟩
    · obtain ⟨hs0, hc1, hop, he1, hc2, hlg, hoth, hcm⟩ := hS
      obtain ⟨k, hk, hk31, parts, tl, ho, hline, htl⟩ := lex_op hnb hs0 hc1 hc2 hlg hop (Or.inl ⟨he1, hcm⟩)
      have hs : Shows w (opLine (w k) parts tl) := hline ▸ shows_segE hk hk31
      rcases htl with ⟨_, v, hv, rfl⟩ | ⟨he2, _⟩
      · have hz : ∀ j, 4 ≤ j → j ≤ 7 → ((parts.drop 1).map Prod.fst).countP (fun s => decide (s.ndId = some j)) = 0 := by
          intro j hj1 hj2
          have hc := cntN_op ho hs j (by omega)
          rw [tail_id_one v j (by omega), if_neg (by omega)] at hc
          have : cntN w j = 0 := by
            have h4 := Nat.zero_le (cntN w 4)
            rcases (show j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with rfl | rfl | rfl | rfl <;> omega
          omega
        refine ⟨k, hk, hk31, .op (w k) parts _, ⟨ho, Or.inr (Or.inr ⟨fun i hi hi1 => ?_, v, hv, rfl⟩)⟩, hline⟩
        have hmem : parts[i].1 ∈ (parts.drop 1).map Prod.fst := by
          rw [List.mem_map]
          refine ⟨parts[i], ?_, rfl⟩
          rw [List.mem_iff_getElem]
          exact ⟨i - 1, by simp; omega, by simp; congr 1; omega⟩
        have hop' := ho.ops i hi hi1
        have hnot : ∀ j, 4 ≤ j → j ≤ 7 → parts[i].1.ndId ≠ some j := by
          intro j hj1 hj2 hne
          have := hz j hj1 hj2
          rw [List.countP_eq_zero] at this
          exact this _ hmem (by simp [hne])
        have h4 := hnot 4 (by norm_num) (by norm_num)
        have h5 := hnot 5 (by norm_num) (by norm_num)
        have h6 := hnot 6 (by norm_num) (by norm_num)
        have h7 := hnot 7 (by norm_num) (by norm_num)
        clear hnot hz hmem
        cases hsig : parts[i].1 <;> simp_all [Sym.isOp, Sym.ndId, Sym.code]
      · exact absurd ⟨he1, he2⟩ e1_e2_excl
  · rcases hlt with ⟨n, hn, h⟩ | h
    · obtain ⟨v, hv, he⟩ := lex_formN hnb hn h
      have hn' := mem_Icc.1 hn
      have hlt : w (n + 2) = .lt := (ndId_lt _).1 h.2.2.2
      refine ⟨n + 3, h.1, by omega, .relN (w (n + 3)) .lt v, ⟨not_br_start h.1 (by omega) le_rfl, Or.inl rfl, hv⟩, ?_⟩
      rw [he, hlt]; rfl
    · refine ⟨3, h.1, by norm_num, .relT (w 3) .lt (w 1), ⟨not_br_start h.1 (by omega) le_rfl, Or.inr (Or.inl rfl), h.2.2⟩,
        ?_⟩
      rw [form3_segE h, (ndId_lt _).1 h.2.1]; rfl
  · rcases hgt with ⟨n, hn, h⟩ | h
    · obtain ⟨v, hv, he⟩ := lex_formN hnb hn h
      have hn' := mem_Icc.1 hn
      have hgt : w (n + 2) = .gt := (ndId_gt _).1 h.2.2.2
      refine ⟨n + 3, h.1, by omega, .relN (w (n + 3)) .gt v, ⟨not_br_start h.1 (by omega) le_rfl, Or.inr rfl, hv⟩, ?_⟩
      rw [he, hgt]; rfl
    · refine ⟨3, h.1, by norm_num, .relT (w 3) .gt (w 1), ⟨not_br_start h.1 (by omega) le_rfl, Or.inr (Or.inr rfl), h.2.2⟩,
        ?_⟩
      rw [form3_segE h, (ndId_gt _).1 h.2.1]; rfl
  · refine ⟨3, h3.1, by norm_num, .relT (w 3) .eq (w 1), ⟨not_br_start h3.1 (by omega) le_rfl, Or.inl rfl, h3.2.2⟩, ?_⟩
    rw [form3_segE h3, (ndId_eq _).1 h3.2.1]; rfl

end TM.Parse.Sem
