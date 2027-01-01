/-
TM.Parse.G1.Main: **the gate facts of layer 1** (`TM.Parse.GateFacts1`, part P4 of lemma P) for the true-marks file.

From the joint paper's gate theorem for one class unit (`TM.Parse.G1.gate_unit`, VC.TB's gate_own and gate_mark_neg), with
* the unit checks (`units_all`: every class unit's gate row against TM.Parse.Data.L01), the own-token checks (`own_all`, `brk_units`),
  the light checks (`TM.Parse.G1.DataChk`) and the literal feature list (`feats_eq`);
* the block check of layer 1 (`TM.Parse.Chk.L01.block_ok`: the gate rows' entries are finite, of total size at most 2^83);
* the gate check of the table (`TM.Parse.G1.gate_row_ok`, over the chunks of Models.Qwen3_4B.Table), of PYES on YES and GIVEN, and
  of row 902 on NO.
Open, as hypotheses of `gateFacts1_file`: the host's table is the joint paper's table (`hemb`, the same hypothesis as the
real-file instance of the host facts), and the file's rows of YES, GIVEN (PYES) and NO (the host's row of 902).
-/
import TM.Parse.G1.DataChk
import TM.Parse.G1.Feats
import TM.Parse.G1.Units
import TM.Parse.G1.Own
import TM.Parse.G1.Table
import TM.Parse.Chk.L01
import Models.Qwen3_4B.Main

set_option maxRecDepth 100000

open scoped BigOperators
open B16 NetSem NetSem2

namespace TM.Parse.G1

open VC.TB TM

theorem getD_sub {α : Type} : ∀ (l : List (List α)) (h : ℕ) (x : α), x ∈ l.getD h [] → ∃ L ∈ l, x ∈ L
  | [], _, _, hx => by simp at hx
  | a :: _, 0, _, hx => ⟨a, List.mem_cons.mpr (Or.inl rfl), by simpa using hx⟩
  | _ :: l, n + 1, x, hx => by
    rw [List.getD_cons_succ] at hx
    obtain ⟨L, hL, hxL⟩ := getD_sub l n x hx
    exact ⟨L, List.mem_cons.mpr (Or.inr hL), hxL⟩

theorem getD_mem {α : Type} : ∀ (l : List α) (n : ℕ) (d : α), n < l.length → l.getD n d ∈ l
  | [], _, _, h => absurd h (by simp)
  | _ :: _, 0, _, _ => by simp
  | _ :: l, n + 1, d, h => by
    rw [List.getD_cons_succ]
    exact List.mem_cons.mpr (Or.inr (getD_mem l n d (by simpa using h)))

/-! ## The rows of the input tokens -/

/-- the packed input row of a token of the file (every token but MARK): PYES on YES and GIVEN, the table's row 902 on NO, the
table's row on every other token -/
def rowIn (t : Nat) : Nat :=
  if t = 151670 ∨ t = 151672 then TM.Parse.PYES
  else if t = 151671 then Cert.tblRow Models.Qwen3_4B.chunks 128 902
  else Cert.tblRow Models.Qwen3_4B.chunks 128 t

/-- **the input row of every token but MARK is its packed row**, given the host's table and the file's three rows -/
theorem inRow_eq (host : Net Vq dq Hq Gq mq Fq) (rowE : Fin Vq → Fin dq → B16) (hemb : host.emb = Models.Qwen3_4B.E)
    (hyes : rowE q4.YES = Cert.rowE TM.Parse.PYES 2560) (hgiven : rowE q4.GIVEN = Cert.rowE TM.Parse.PYES 2560)
    (hno : rowE q4.NO = host.emb ⟨902, by decide⟩) (t : Fin Vq) (ht : t ≠ q4.MARK) :
    inRow host rowE t = Cert.rowE (rowIn t.val) 2560 := by
  have hY : q4.YES.val = 151670 := rfl
  have hN : q4.NO.val = 151671 := rfl
  have hG : q4.GIVEN.val = 151672 := rfl
  unfold inRow rowIn
  by_cases hy : t = q4.YES
  · subst hy
    rw [if_pos (show q4.isNew q4.YES from Or.inr (Or.inl rfl)), if_pos (Or.inl hY), hyes]
  · by_cases hg : t = q4.GIVEN
    · subst hg
      rw [if_pos (show q4.isNew q4.GIVEN from Or.inr (Or.inr (Or.inr rfl))), if_pos (Or.inr hG), hgiven]
    · by_cases hn : t = q4.NO
      · subst hn
        have h1 : ¬ (q4.NO.val = 151670 ∨ q4.NO.val = 151672) := by rw [hN]; omega
        rw [if_pos (show q4.isNew q4.NO from Or.inr (Or.inr (Or.inl rfl))), if_neg h1, if_pos hN, hno, hemb]
        rfl
      · have hnew : ¬ q4.isNew t := by
          rintro (h | h | h | h)
          · exact ht h
          · exact hy h
          · exact hn h
          · exact hg h
        have h1 : ¬ (t.val = 151670 ∨ t.val = 151672) := by
          rintro (h | h)
          · exact hy (Fin.ext (h.trans hY.symm))
          · exact hg (Fin.ext (h.trans hG.symm))
        have h2 : ¬ t.val = 151671 := fun h => hn (Fin.ext (h.trans hN.symm))
        rw [if_neg hnew, if_neg h1, if_neg h2, hemb]
        rfl

/-- PYES passes the gate check of layer 1 as the row of YES and of GIVEN, and the table's row 902 as the row of NO -/
theorem pyes_yes : gateRowChk 2560 sets 151670 TM.Parse.PYES = true := by decide +kernel
theorem pyes_given : gateRowChk 2560 sets 151672 TM.Parse.PYES = true := by decide +kernel
theorem no_chk : gateRowChk 2560 sets 151671 (Cert.tblRow Models.Qwen3_4B.chunks 128 902) = true := by decide +kernel

/-- **the input row of every token but MARK passes the gate check of layer 1** -/
theorem rowIn_ok (t : Nat) (ht : t < 151936) (hm : t ≠ 151669) : gateRowChk 2560 sets t (rowIn t) = true := by
  unfold rowIn
  by_cases hy : t = 151670 ∨ t = 151672
  · rw [if_pos hy]
    rcases hy with rfl | rfl
    · exact pyes_yes
    · exact pyes_given
  · rw [if_neg hy]
    by_cases hn : t = 151671
    · rw [if_pos hn, hn]
      exact no_chk
    · rw [if_neg hn]
      refine gate_row_ok t ht ?_
      simp only [skipNew, List.mem_cons, List.mem_nil_iff, or_false]
      omega

/-- the rows of the class tokens in Own are their input rows -/
theorem own_in : units.all (fun t => rowIn (gOf t.2.1 t.2.2).tok == rowOwn (gOf t.2.1 t.2.2).tok) = true := by decide +kernel

/-! ## The gate rows of layer 1 (the block check) -/

/-- shapes for the block check (any shapes do: the facts used are about the gate rows only) -/
def Ws0 : Finset (ℕ × ℕ) := {(4096, 2560), (1024, 2560), (2560, 4096), (9728, 2560), (2560, 9728)}
def Ns0 : Finset ℕ := {2560, 128}

theorem blk1 : BlockOK Ws0 Ns0 (Cert.layerOf Data.L01.B Models.Qwen3_4B.vq 2560 32 8 64 9728)
    ((Data.L01.B.bN : ℝ) / Data.L01.B.bD) (Cert.vecV Models.Qwen3_4B.vq 2560) ((TM.Parse.Kh : ℝ) / 2 ^ 64)
    (Cert.rowE TM.Parse.tqZ 2560) :=
  TM.Parse.Chk.L01.block_ok ⟨by norm_num, by simp [Ns0]⟩ ⟨by norm_num, by simp [Ns0]⟩
    ⟨by simp, by simp [Ws0, HD, Fintype.card_prod, Fintype.card_fin]⟩
    ⟨by simp, by simp [Ws0, HD, Fintype.card_prod, Fintype.card_fin]⟩
    ⟨by simp [HD, Fintype.card_prod, Fintype.card_fin], by simp [Ws0, HD, Fintype.card_prod, Fintype.card_fin]⟩
    ⟨by simp, by simp [Ws0]⟩ ⟨by simp, by simp [Ws0]⟩

theorem gate_rows_fin (j : Fin 9728) (c : Fin 2560) :
    (Cert.bentry Data.L01.B.g Models.Qwen3_4B.vq j.val c.val).fin := blk1.g j c

theorem gate_rows_size (j : Fin 9728) :
    ∑ c : Fin 2560, |(Cert.bentry Data.L01.B.g Models.Qwen3_4B.vq j.val c.val).val| ≤ (2:ℝ) ^ (83:ℤ) := by
  have h := blk1.gb j
  have e : (2:ℝ) ^ (83:ℤ) = 2 ^ 83 := by norm_num
  rw [e]
  exact h

/-! ## The gate facts of layer 1 -/

theorem featsH_sub (h : ℕ) (f : FeatCol) (hf : f ∈ featsH.getD h []) : f ∈ featsL := by
  rw [featsH_eq] at hf
  obtain ⟨L, hL, hfL⟩ := getD_sub _ h f hf
  obtain ⟨h', -, rfl⟩ := List.mem_map.mp hL
  exact (List.mem_filter.mp hfL).1

/-- **GateFacts1 for the true-marks file**: at a MARK (position 32 or later) whose row after the attention of layer 1 is the
hand-over, every class unit of layer 1 has a finite gate, exactly 128 or at most -128, and 128 exactly when the token at its place
is its token; given the host's table (hemb) and the file's rows of YES, GIVEN and NO -/
theorem gateFacts1_file (host : Net Vq dq Hq Gq mq Fq) (rowE : Fin Vq → Fin dq → B16) (hemb : host.emb = Models.Qwen3_4B.E)
    (hyes : rowE q4.YES = Cert.rowE TM.Parse.PYES 2560) (hgiven : rowE q4.GIVEN = Cert.rowE TM.Parse.PYES 2560)
    (hno : rowE q4.NO = host.emb ⟨902, by decide⟩) :
    GateFacts1 host rowE := by
  intro K eps base Tmax Pmax Ws Ns hK heps hd hsh T x y1 p ordAt tokAt hin hp hx0 hord j hj
  classical
  -- the hand-over as the joint paper's
  have hin' : MarkIn K x y1 p anc featsL ordAt := by
    have h := markIn_of_markIn1 hin
    rwa [feats_eq] at h
  -- the class unit of j
  obtain ⟨pl, tk, hmem⟩ := hj
  rw [← feat_eq] at hmem
  obtain ⟨t, ht, htj⟩ := List.mem_map.mp hmem
  simp only [Prod.mk.injEq] at htj
  obtain ⟨hk, -, -⟩ := htj
  have hkF : t.1.k < 9728 := by rw [hk]; exact j.isLt
  have hfeat : ∀ f ∈ featsL, f.col ∉ anc ∧ f.oe ≤ -45 ∧ f.head + 1 ≤ p.val := by
    intro f hf
    have h := List.all_eq_true.mp chk_feats f hf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1, h.1.2, by omega⟩
  have hvA : ∀ a ∈ anc, Cert.fld Models.Qwen3_4B.vq a % 32768 = 0 := fun a ha => by
    have h1 := List.all_eq_true.mp chk_vA a ha
    simpa using h1
  have hvF : ∀ f ∈ featsL, Cert.fld Models.Qwen3_4B.vq f.col % 32768 = 0 := fun f hf => by
    have h1 := List.all_eq_true.mp chk_vF f hf
    simpa using h1
  have hchk := List.all_eq_true.mp units_all t ht
  have hown0 := List.all_eq_true.mp own_all t ht
  have hbrk0 := brk_units t ht
  have hrowown : rowIn (gOf t.2.1 t.2.2).tok = rowOwn (gOf t.2.1 t.2.2).tok := by
    have h := List.all_eq_true.mp own_in t ht
    simpa using h
  rw [← hrowown] at hown0 hbrk0
  have hhead : t.1.head + 1 ≤ p.val := by
    have h := List.all_eq_true.mp heads_le t ht
    simp only [decide_eq_true_eq] at h
    omega
  have hx : ∀ js, ordAt js → ∀ c, x js c = Cert.rowE (rowIn (tokAt js).val) 2560 c := by
    intro js hjs c
    obtain ⟨hm, hxe⟩ := hx0 js hjs
    rw [hxe, inRow_eq host rowE hemb hyes hgiven hno _ hm]
  have hgok : ∀ js, ordAt js → (gOf t.2.1 t.2.2).tok ≠ (tokAt js).val →
      gsum (rowIn (tokAt js).val) (colsOf t.2.1) (gOf t.2.1 t.2.2) / rho eps (Cert.rowE (rowIn (tokAt js).val) 2560) ≤
        ((gOf t.2.1 t.2.2).bs : ℝ) / 2 ^ 40 := by
    intro js hjs htok
    have hm : (tokAt js).val ≠ 151669 := fun h => (hx0 js hjs).1 (Fin.ext h)
    have hrc := rowIn_ok (tokAt js).val (tokAt js).isLt hm
    have hs := List.all_eq_true.mp chk_sets t ht
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
    have hss : sets.getD t.2.1 ([], []) ∈ sets := getD_mem _ _ _ hs.1
    have hg : gOf t.2.1 t.2.2 ∈ (sets.getD t.2.1 ([], [])).2 := getD_mem _ _ _ hs.2
    exact gateRowChk_sound (by norm_num) (by norm_num) hrc (le_of_eq heps.symm) _ hss _ hg htok
      (idx_of_chk idx_chk _ hss _ hg)
  obtain ⟨hf, hor, hiff⟩ := gate_unit hK heps hd hsh x y1 p anc featsL ordAt hin' rfl hfeat hord Models.Qwen3_4B.vq hvA
    hvF Data.L01.B.g (featsH.getD t.1.head []) (fun f hf => featsH_sub _ f hf) t.1 (colsOf t.2.1) (gOf t.2.1 t.2.2)
    (ownOf t.1) rowIn (fun js => (tokAt js).val) hchk hown0 hbrk0 hhead hkF (fun c => gate_rows_fin ⟨t.1.k, hkF⟩ c)
    (gate_rows_size ⟨t.1.k, hkF⟩) hx hgok
  have hjeq : (⟨t.1.k, hkF⟩ : Fin 9728) = j := Fin.ext hk
  rw [hjeq] at hf hor hiff
  have hgw : (Cert.layerOf Data.L01.B Models.Qwen3_4B.vq 2560 32 8 64 9728).g =
      fun (j : Fin 9728) (c : Fin 2560) => Cert.bentry Data.L01.B.g Models.Qwen3_4B.vq j.val c.val := rfl
  rw [hgw]
  refine ⟨hf, hor, ?_⟩
  rw [hiff]
  constructor
  · rintro ⟨js, hjs, hjo, htokj⟩
    refine ⟨t.1.head + 1, (gOf t.2.1 t.2.2).tok, ?_, js, by omega, hjo, htokj⟩
    rw [← feat_eq]
    exact List.mem_map.mpr ⟨t, ht, by rw [hk]⟩
  · rintro ⟨pl', tk', hmem', js, hjs, hjo, htokj⟩
    rw [← feat_eq] at hmem'
    obtain ⟨t', ht', htj'⟩ := List.mem_map.mp hmem'
    simp only [Prod.mk.injEq] at htj'
    obtain ⟨hk', hpl', htk'⟩ := htj'
    have hnd : (units.map (fun t => t.1.k)).Nodup := by rw [keys_eq]; exact List.nodup_range
    have htt : t' = t := List.inj_on_of_nodup_map hnd ht' ht (by rw [hk', hk])
    subst htt
    exact ⟨js, by omega, hjo, by rw [htokj, ← htk']⟩

end TM.Parse.G1
