/-
TM.Parse.G8.UnitS2: **the gate of one name unit of a slot layer at a MARK** (`gate_unit_sel`), from the hand-over NormInS, the unit
check with the flag entries (unitChkS), the own check (ownChkS, brkChk), the gate rows' entries (block check) and the gate check of
every other ordinary row (hgok).  The proof follows the joint paper's gate_own and gate_mark_neg (VC.TB), with the flag part
512 flag added to the exact sum (own token) and to A0, A1 of gate_neg (another token, or a MARK).
-/
import TM.Parse.G8.UnitS

open scoped BigOperators
open B16 NetSem NetSem2

namespace TM.Parse.G8

open VC.TB TM.Parse.G1

/-- a column of a checked name unit's gate row read at a row that is 0 on the veto's support: the product is 0, or the column is
one of the unit's listed entries and the gate row holds that entry there -/
theorem col_cases_S {rows : List Cert.RowSpec} {anc : List Nat} {feats : List FeatCol} {cols : List Nat} {g : GSpec}
    {u : UnitG} {fl : List (ℕ × ℕ)} (hchk : unitChkS rows anc feats cols g u fl = true) (vq : ℕ) (yv : Fin 2560 → ℝ)
    (hz0 : ∀ c : Fin 2560, Cert.fld vq c.val % 32768 ≠ 0 → yv c = 0) (c : Fin 2560) :
    (Cert.bentry rows vq u.k c.val).val * yv c = 0 ∨
      ∃ e ∈ u.anch ++ u.feat ++ fl, e.1 = c.val ∧ Cert.bentry rows vq u.k c.val = Cert.bv e.2 := by
  obtain ⟨r, hr, hperm, hnd, -, -, -, -, -, -, -⟩ := unitChkS_sound hchk
  by_cases hzc : yv c = 0
  · left; rw [hzc, mul_zero]
  · have hv : Cert.fld vq c.val % 32768 = 0 := by
      by_contra h
      exact hzc (hz0 c h)
    have hw : Cert.bentry rows vq u.k c.val = Cert.bv (Cert.restAt r.rest c.val) := by
      unfold Cert.bentry Cert.entryBits
      rw [hr]
      rcases hvx : r.vexp with _ | e
      · simp [hvx]
      · simp [hvx, hv]
    by_cases hc : c.val ∈ r.rest.map (·.1)
    · obtain ⟨e, he, hec⟩ := List.mem_map.mp hc
      right
      refine ⟨e, hperm.subset he, hec, ?_⟩
      rw [hw, ← hec, restAt_of_mem r.rest hnd e he]
    · left
      rw [hw, restAt_not_mem r.rest c.val hc, Cert.bv_zero, NetSem2.val_zero16, zero_mul]

set_option maxHeartbeats 8000000 in
/-- **the gate of one name unit of a slot layer at a MARK**: finite, exactly 128 or at most -128, and 128 exactly when the slot's flag
is 1 and the token at its selected place is the unit's token -/
theorem gate_unit_sel {K : Kernel} {eps base' : ℝ} {Tmax Pmax F : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}
    (hK : K.Ok3 eps base' 64 Tmax Pmax Ws Ns) (heps : eps = 1 / 1000000) (hd : Sz2 Ns 2560)
    (hsh : Sh2 Ws (Fin F) (Fin 2560))
    {T : ℕ} (x y1 : Fin T → Fin 2560 → B16) (p : Fin T) (feats : List FeatC) (base : ℕ) (ordAt : Fin T → Prop) (z : ℕ → ℤ)
    (hin : NormInS K x (K.norm (fun _ => Cert.bv 16256) y1 p) p feats base ordAt z)
    (hzb : ∀ c, |z c| ≤ 2 ^ 60) (hp : 32 ≤ p.val) (hslen : ∀ s, (selCols.getD s []).length ≤ 32)
    (hord : ∀ js, ordAt js → ∀ c, (x js c).fin ∧ |(x js c).val| ≤ (2:ℝ) ^ (56:ℤ))
    (vq : ℕ) (hvA : ∀ a ∈ anc, Cert.fld vq a % 32768 = 0) (hvF : ∀ f ∈ feats, Cert.fld vq f.col % 32768 = 0)
    (hz0 : ∀ c, Cert.fld vq c % 32768 ≠ 0 → z c = 0) (hfo : ∀ f ∈ feats, f.oe ≤ -45)
    (rows : List Cert.RowSpec) (featsU : List FeatCol) (hsubU : ∀ f ∈ featsU, f ∈ feats.map toCol)
    (u : UnitG) (cols : List ℕ) (g : GSpec) (od : OwnData) (rowOf : ℕ → ℕ) (tokAt : Fin T → ℕ)
    (hsel01 : ∀ c ∈ selCols.getD (u.head + base) [], z c = 0 ∨ z c = 1)
    (hselsum : ((selCols.getD (u.head + base) []).map z).sum = 1)
    (hflA : ∀ c ∈ (selCols.getD (u.head + base) []).take 31, c ∉ anc)
    (hflF : ∀ c ∈ (selCols.getD (u.head + base) []).take 31, ∀ f ∈ feats, f.col ≠ c)
    (hchk : unitChkS rows anc featsU cols g u (flagE (u.head + base)) = true)
    (hown : ownChkS (rowOf g.tok) cols g u.anch od = true) (hbrk : brkChk (rowOf g.tok) od.R = true) (hk : u.k < F)
    (hsrcU : (featsU.map (·.src)).Nodup) (hmk : markChk g = true)
    (hwfin : ∀ c : Fin 2560, (Cert.bentry rows vq u.k c.val).fin)
    (hw : ∑ c : Fin 2560, |(Cert.bentry rows vq u.k c.val).val| ≤ (2:ℝ) ^ (83:ℤ))
    (hx : ∀ js, ordAt js → ∀ c, x js c = Cert.rowE (rowOf (tokAt js)) 2560 c)
    (hgok : ∀ js, ordAt js → g.tok ≠ tokAt js →
      gsum (rowOf (tokAt js)) cols g / rho eps (Cert.rowE (rowOf (tokAt js)) 2560) ≤ (g.bs : ℝ) / 2 ^ 40) :
    (K.lin (fun (j : Fin F) (c : Fin 2560) => Cert.bentry rows vq j.val c.val) (K.norm (fun _ => Cert.bv 16256) y1) p
      ⟨u.k, hk⟩).fin ∧
    ((K.lin (fun (j : Fin F) (c : Fin 2560) => Cert.bentry rows vq j.val c.val) (K.norm (fun _ => Cert.bv 16256) y1) p
        ⟨u.k, hk⟩).val = 128 ∨
      (K.lin (fun (j : Fin F) (c : Fin 2560) => Cert.bentry rows vq j.val c.val) (K.norm (fun _ => Cert.bv 16256) y1) p
        ⟨u.k, hk⟩).val ≤ -128) ∧
    ((K.lin (fun (j : Fin F) (c : Fin 2560) => Cert.bentry rows vq j.val c.val) (K.norm (fun _ => Cert.bv 16256) y1) p
        ⟨u.k, hk⟩).val = 128 ↔
      flag z (u.head + base) = 1 ∧
        ∃ js : Fin T, js.val + selPlace z (u.head + base) = p.val ∧ ordAt js ∧ tokAt js = g.tok) := by
  classical
  have heps0 : 0 < eps := by rw [heps]; norm_num
  set s := u.head + base with hsdef
  set zN := K.norm (fun _ => Cert.bv 16256) y1 with hzN
  set w : Fin F → Fin 2560 → B16 := fun j c => Cert.bentry rows vq j.val c.val with hwdef
  obtain ⟨r, hr, hperm, hnd, hlt, hancE, hlen, hfe, hfeatn, hdat, htw⟩ := unitChkS_sound hchk
  have hfl01 := flag01 z s hsel01 hselsum
  have hpl : selPlace z s ≤ 32 := selPlace_le z s (hslen s)
  let js : Fin T := ⟨p.val - selPlace z s, by omega⟩
  have hjs : js.val + selPlace z s = p.val := by simp only [js]; omega
  have hjsu : ∀ js' : Fin T, js'.val + selPlace z s = p.val → js' = js := fun js' h => Fin.ext (by simp only [js]; omega)
  have hd' : Sz2 Ns (Fintype.card (Fin 2560)) := by rw [Fintype.card_fin]; exact hd
  -- the normed row at the MARK: finite everywhere, at most 2^50 in size
  have hjf : ∀ f ∈ feats, ∃ j' : Fin T, j'.val + selPlace z (f.head + base) = p.val := by
    intro f _
    have h' := selPlace_le z (f.head + base) (hslen _)
    exact ⟨⟨p.val - selPlace z (f.head + base), by omega⟩, by simp only; omega⟩
  have hfin : ∀ c : Fin 2560, (zN p c).fin := by
    intro c
    by_cases hcA : c.val ∈ anc
    · exact (hin.anchor c hcA).1
    · by_cases hcF : ∃ f ∈ feats, f.col = c.val
      · obtain ⟨f, hf, hfc⟩ := hcF
        obtain ⟨j', hj'⟩ := hjf f hf
        by_cases ho : ordAt j'
        · obtain ⟨-, hf', -⟩ := (hin.feat f hf c hfc.symm j' hj').1 ho
          exact hf'
        · exact ((hin.feat f hf c hfc.symm j' hj').2 ho).1
      · simp only [not_exists, not_and] at hcF
        exact (hin.code c hcA hcF).1
  -- an ordinary row's stored normalised entry is at most 2600 in size
  have hnb : ∀ j' : Fin T, ordAt j' → ∀ sc : Fin 2560, |(K.norm (fun _ => Cert.bv 16256) x j' sc).val| ≤ 2600 :=
    fun j' hj' sc => norm_le_2600 hK.toOk2 heps0 x j' hd (fun c => (hord j' hj' c).1) (fun c => (hord j' hj' c).2) sc
  have hbnd : ∀ c : Fin 2560, |(zN p c).val| ≤ (2:ℝ) ^ (50:ℤ) := by
    intro c
    by_cases hcA : c.val ∈ anc
    · rw [(hin.anchor c hcA).2]; norm_num
    · by_cases hcF : ∃ f ∈ feats, f.col = c.val
      · obtain ⟨f, hf, hfc⟩ := hcF
        obtain ⟨j', hj'⟩ := hjf f hf
        by_cases ho : ordAt j'
        · obtain ⟨hs, -, hv, -⟩ := (hin.feat f hf c hfc.symm j' hj').1 ho
          rw [hv]
          have h16 := feat_small f.oe (hfo f hf) _ (hnb j' ho ⟨f.src, hs⟩)
          have h50 : (16:ℝ) ≤ (2:ℝ) ^ (50:ℤ) := by norm_num
          linarith
        · have hb4 := ((hin.feat f hf c hfc.symm j' hj').2 ho).2
          have h2 : (2:ℝ) ^ f.oe ≤ (2:ℝ) ^ (-45:ℤ) := zpow_le_zpow_right₀ (by norm_num) (hfo f hf)
          have h3 : 4 * (2:ℝ) ^ (-45:ℤ) ≤ (2:ℝ) ^ (50:ℤ) := by norm_num
          linarith
      · simp only [not_exists, not_and] at hcF
        rw [(hin.code c hcA hcF).2, abs_mul, abs_of_pos (by positivity : (0:ℝ) < (2:ℝ) ^ (-10:ℤ))]
        have h1 : |((z c.val : ℤ) : ℝ)| ≤ 2 ^ 60 := by exact_mod_cast hzb c.val
        calc |((z c.val : ℤ) : ℝ)| * (2:ℝ) ^ (-10:ℤ) ≤ 2 ^ 60 * (2:ℝ) ^ (-10:ℤ) := by gcongr
          _ = (2:ℝ) ^ (50:ℤ) := by norm_num [zpow_neg]
  -- the normed row is 0 on the veto's support
  have hz0' : ∀ c : Fin 2560, Cert.fld vq c.val % 32768 ≠ 0 → (zN p c).val = 0 := by
    intro c hc
    have hcA : c.val ∉ anc := fun h => hc (hvA _ h)
    have hcf : ∀ f ∈ feats, f.col ≠ c.val := fun f hf h => hc (h ▸ hvF f hf)
    rw [(hin.code c hcA hcf).2, hz0 c.val hc]
    simp
  -- anchors, flags
  have hzA : ∀ e ∈ u.anch, ext (fun c => (zN p c).val) e.1 = 16 := by
    intro e he
    have hea := hancE e he
    have hlt' : e.1 < 2560 := by
      unfold anc at hea
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hea
      omega
    unfold ext
    rw [dif_pos hlt']
    exact (hin.anchor ⟨e.1, hlt'⟩ hea).2
  have hzS : ∀ e ∈ flagE s, ext (fun c => (zN p c).val) e.1 = (z e.1 : ℝ) * (2:ℝ) ^ (-10:ℤ) := by
    intro e he
    obtain ⟨-, hc0⟩ := flagE_mem he
    have hlt' : e.1 < 2560 := hlt e (hperm.symm.subset (List.mem_append_right _ he))
    unfold ext
    rw [dif_pos hlt']
    exact (hin.code ⟨e.1, hlt'⟩ (hflA e.1 hc0) (fun f hf h => hflF e.1 hc0 f hf h)).2
  have hsel31 : ∀ c ∈ (selCols.getD s []).take 31, z c = 0 ∨ z c = 1 := fun c hc => hsel01 c (List.mem_of_mem_take hc)
  have hflag_sum : ((flagE s).map fun e => (Cert.bv e.2).val * ext (fun c => (zN p c).val) e.1).sum =
      512 * ((flag z s : ℤ) : ℝ) := by
    have hfm := flag_map (fun c => (zN p c).val) z s (fun v => v) hzS
    beta_reduce at hfm
    rw [hfm, sum_mul512]
    rfl
  have hflag_abs : ((flagE s).map fun e => |(Cert.bv e.2).val * ext (fun c => (zN p c).val) e.1|).sum =
      512 * ((flag z s : ℤ) : ℝ) := by
    have hfm := flag_map (fun c => (zN p c).val) z s (fun v => |v|) hzS
    beta_reduce at hfm
    rw [hfm, sum_abs01 z _ hsel31]
    rfl
  have hflr : ((flag z s : ℤ) : ℝ) = 0 ∨ ((flag z s : ℤ) : ℝ) = 1 := by
    rcases hfl01 with h | h <;> rw [h] <;> norm_num
  -- every product is at most 16 times the size of the gate entry
  have hcol16 : ∀ c : Fin 2560, |(w ⟨u.k, hk⟩ c).val * (zN p c).val| ≤ |(w ⟨u.k, hk⟩ c).val| * 16 := by
    intro c
    rcases col_cases_S hchk vq (fun c => (zN p c).val) hz0' c with h0 | ⟨e, he, hec, -⟩
    · show |(Cert.bentry rows vq u.k c.val).val * (zN p c).val| ≤ _
      rw [h0, abs_zero]; positivity
    · rw [abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      have hcA' : ∀ c' : Fin 2560, c'.val ∈ anc → |(zN p c').val| ≤ 16 := fun c' h => by
        rw [(hin.anchor c' h).2]; norm_num
      rcases List.mem_append.mp he with hAF | hS
      · rcases List.mem_append.mp hAF with hA | hF
        · exact hcA' c (by rw [← hec]; exact hancE e hA)
        · -- a feature column of the unit's head
          obtain ⟨xx, hxe⟩ := mem_zip_snd g.terms u.feat hlen e hF
          obtain ⟨f, hf, h1, -, -, -, -⟩ := hfe (xx, e) hxe
          obtain ⟨f', hf', rfl⟩ := List.mem_map.mp (hsubU f hf)
          obtain ⟨j', hj'⟩ := hjf f' hf'
          have hce : c.val = f'.col := by rw [← hec, ← h1]; rfl
          by_cases ho : ordAt j'
          · obtain ⟨hs, -, hv, -⟩ := (hin.feat f' hf' c hce j' hj').1 ho
            rw [hv]
            exact feat_small f'.oe (hfo f' hf') _ (hnb j' ho ⟨f'.src, hs⟩)
          · have hb4 := ((hin.feat f' hf' c hce j' hj').2 ho).2
            have h2 : (2:ℝ) ^ f'.oe ≤ (2:ℝ) ^ (-45:ℤ) := zpow_le_zpow_right₀ (by norm_num) (hfo f' hf')
            have h3 : 4 * (2:ℝ) ^ (-45:ℤ) ≤ 16 := by norm_num
            linarith
      · -- a flag column
        have h := hzS e hS
        have hlt' : e.1 < 2560 := hlt e (hperm.symm.subset (List.mem_append_right _ hS))
        unfold ext at h
        rw [dif_pos hlt'] at h
        have hc' : (⟨e.1, hlt'⟩ : Fin 2560) = c := Fin.ext hec
        rw [hc'] at h
        beta_reduce at h
        rw [h]
        have hz01 : z e.1 = 0 ∨ z e.1 = 1 := by
          unfold flagE at hS
          obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hS
          exact hsel31 c0 hc0
        rcases hz01 with h0 | h1
        · rw [h0]; norm_num
        · rw [h1]; norm_num [zpow_neg]
  have hprod : ∑ c, |(w ⟨u.k, hk⟩ c).val * (zN p c).val| ≤ (2:ℝ) ^ (120:ℤ) := by
    calc ∑ c, |(w ⟨u.k, hk⟩ c).val * (zN p c).val| ≤ ∑ c, |(w ⟨u.k, hk⟩ c).val| * 16 := Finset.sum_le_sum fun c _ => hcol16 c
      _ = (∑ c, |(w ⟨u.k, hk⟩ c).val|) * 16 := by rw [Finset.sum_mul]
      _ ≤ (2:ℝ) ^ (83:ℤ) * 16 := mul_le_mul_of_nonneg_right hw (by norm_num)
      _ ≤ (2:ℝ) ^ (120:ℤ) := by norm_num
  have hwz : ∑ c, (|(w ⟨u.k, hk⟩ c).val| + |(zN p c).val|) ≤ (2:ℝ) ^ (84:ℤ) := by
    rw [Finset.sum_add_distrib]
    have h1 : ∑ c : Fin 2560, |(zN p c).val| ≤ ∑ _c : Fin 2560, (2:ℝ) ^ (50:ℤ) := Finset.sum_le_sum fun c _ => hbnd c
    have h2 : ∑ _c : Fin 2560, (2:ℝ) ^ (50:ℤ) = 2560 * (2:ℝ) ^ (50:ℤ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
    have h3 : (2:ℝ) ^ (83:ℤ) + 2560 * (2:ℝ) ^ (50:ℤ) ≤ (2:ℝ) ^ (84:ℤ) := by norm_num
    have hw' : ∑ c, |(w ⟨u.k, hk⟩ c).val| ≤ (2:ℝ) ^ (83:ℤ) := hw
    calc ∑ c, |(w ⟨u.k, hk⟩ c).val| + ∑ c, |(zN p c).val| ≤ (2:ℝ) ^ (83:ℤ) + 2560 * (2:ℝ) ^ (50:ℤ) := by
          rw [← h2]
          exact add_le_add hw' h1
      _ ≤ (2:ℝ) ^ (84:ℤ) := h3
  obtain ⟨t, hL, hR⟩ := hK.lin_ok w zN p ⟨u.k, hk⟩ hsh (fun c => hwfin c) hfin hprod
  -- the features of the unit's head read the row js
  have hcolF : ∀ q ∈ g.terms.zip u.feat, q.2.1 < 2560 := by
    intro q hq
    have h1 : q.2 ∈ u.feat := (List.of_mem_zip hq).2
    exact hlt q.2 (hperm.symm.subset (List.mem_append_left _ (List.mem_append_right _ h1)))
  have hfeat_of : ∀ q ∈ g.terms.zip u.feat, ∀ f ∈ featsU, f.col = q.2.1 → f.head = u.head →
      ∃ f' ∈ feats, toCol f' = f ∧ f'.col = q.2.1 ∧ js.val + selPlace z (f'.head + base) = p.val := by
    intro q hq f hf h1 h2
    obtain ⟨f', hf', hff⟩ := List.mem_map.mp (hsubU f hf)
    refine ⟨f', hf', hff, by rw [← h1, ← hff]; rfl, ?_⟩
    have hh : f'.head = u.head := by rw [← h2, ← hff]; rfl
    rw [hh]
    exact hjs
  -- the sums at the MARK
  set hbF : ℕ → ℝ := fun sc => if ordAt js then (if h : sc < 2560 then (K.norm (fun _ => Cert.bv 16256) x js ⟨sc, h⟩).val
    else 0) else (match featsU.find? (fun f => f.src == sc) with
      | some f => ext (fun c => (zN p c).val) f.col / (16 * (2:ℝ) ^ f.oe)
      | none => 0) with hbFdef
  have hfeatv : ∀ q ∈ g.terms.zip u.feat, ∀ f ∈ featsU, f.col = q.2.1 → f.head = u.head → f.src = cols.getD q.1.idx 0 →
      ext (fun c => (zN p c).val) q.2.1 = 16 * (2:ℝ) ^ f.oe * hbF (cols.getD q.1.idx 0) := by
    intro q hq f hf h1 h2 h3
    obtain ⟨f', hf', hff, hcol, hj'⟩ := hfeat_of q hq f hf h1 h2
    have hc := hcolF q hq
    unfold ext
    rw [dif_pos hc]
    show (zN p ⟨q.2.1, hc⟩).val = _
    have hoe : f.oe = f'.oe := by rw [← hff]; rfl
    have hsrc : f.src = f'.src := by rw [← hff]; rfl
    by_cases ho : ordAt js
    · obtain ⟨hs, -, hyv, -⟩ := (hin.feat f' hf' ⟨q.2.1, hc⟩ hcol.symm js hj').1 ho
      rw [hyv, hbFdef]
      simp only [if_pos ho]
      rw [← h3, hsrc, dif_pos hs, hoe]
    · rw [hbFdef]
      simp only [if_neg ho]
      rw [← h3, find_src hsrcU hf]
      simp only []
      have hcol' : f.col = q.2.1 := h1
      rw [hcol']
      unfold ext
      rw [dif_pos hc]
      have hp : (16 : ℝ) * (2:ℝ) ^ f.oe ≠ 0 := by positivity
      field_simp
  have hsumA := gate_sums_S hchk vq (fun c => (zN p c).val) hz0' hzA (fun xx => hbF (cols.getD xx.idx 0)) hfeatv id rfl
  have habsA := gate_sums_S hchk vq (fun c => (zN p c).val) hz0' hzA (fun xx => hbF (cols.getD xx.idx 0)) hfeatv
    (fun v => |v|) abs_zero
  simp only [id] at hsumA
  rw [hflag_sum] at hsumA
  rw [hflag_abs] at habsA
  have hsum : ∑ c, (w ⟨u.k, hk⟩ c).val * (zN p c).val =
      ((u.anch.map fun e => (Cert.bv e.2).val * 16).sum + 512 * ((flag z s : ℤ) : ℝ)) +
        (g.terms.map fun xx => (tw xx : ℝ) * hbF (cols.getD xx.idx 0)).sum := by
    show ∑ c : Fin 2560, (Cert.bentry rows vq u.k c.val).val * (zN p c).val = _
    rw [hsumA]; ring
  have habs : ∑ c, |(w ⟨u.k, hk⟩ c).val * (zN p c).val| =
      ((u.anch.map fun e => |(Cert.bv e.2).val * 16|).sum + 512 * ((flag z s : ℤ) : ℝ)) +
        (g.terms.map fun xx => |(tw xx : ℝ) * hbF (cols.getD xx.idx 0)|).sum := by
    show ∑ c : Fin 2560, |(Cert.bentry rows vq u.k c.val).val * (zN p c).val| = _
    rw [habsA]; ring
  have hdata : ((u.anch.map fun e => (Cert.bv e.2).val * 16).sum + 512 * ((flag z s : ℤ) : ℝ)) +
      ((u.anch.map fun e => |(Cert.bv e.2).val * 16|).sum + 512 * ((flag z s : ℤ) : ℝ)) / 256 + (g.bs : ℝ) / 2 ^ 40 ≤
      -128 - 1 / 2 ^ 40 := by
    have h := hdataS_sound g u.anch hdat
    rcases hflr with h0 | h1
    · rw [h0]
      have : (0:ℝ) ≤ (u.anch.map fun e => |(Cert.bv e.2).val * 16|).sum :=
        List.sum_nonneg (fun a ha => by obtain ⟨e, -, rfl⟩ := List.mem_map.mp ha; exact abs_nonneg _)
      linarith
    · rw [h1]
      linarith
  by_cases hjo : ordAt js
  · by_cases htok : tokAt js = g.tok
    · -- the own token at the selected place: the exact sum is -384 + 512 flag
      have hown' := hown
      rw [← htok] at hown'
      have hbrk' := hbrk
      rw [← htok] at hbrk'
      obtain ⟨he1, he2, hblen, hterm, hanch, hsum128, hsize⟩ := ownChkS_sound hown'
      obtain ⟨hR1, hR2, hR0⟩ := brkChk_sound hbrk'
      set P := rowOf (tokAt js) with hPdef
      have hxP : ∀ c, x js c = Cert.rowE P 2560 c := hx js hjo
      have hxfun : x js = Cert.rowE P 2560 := funext hxP
      have hsq : ∑ c : Fin 2560, ((Cert.rowE P 2560 c).ival) ^ 2 = ((sqRow 10 P : ℕ) : ℤ) := by
        rw [sqRow_eq, show 256 * 10 = 2560 from rfl, Nat.cast_sum]
        rw [← Fin.sum_univ_eq_sum_range (fun c => ((Cert.magOf (Cert.fld P c) * Cert.magOf (Cert.fld P c) : ℕ) : ℤ)) 2560]
        apply Finset.sum_congr rfl
        intro c _
        have h1 := B16.abs_ival (Cert.rowE P 2560 c)
        rw [Cert.mag_rowE] at h1
        rw [← sq_abs, h1]
        push_cast
        ring
      have hepsN : eps = ((1:ℕ) : ℝ) / ((1000000:ℕ) : ℝ) := by rw [heps]; norm_num
      have hbr := rho_bounds3 (Cert.rowE P 2560) (n := 2560) (en := 1) (ed := 1000000) (Fintype.card_fin _) (by norm_num)
        (by norm_num) (od.R : ℤ) (by positivity)
        (by rw [hsq]; have := hR1; push_cast; exact_mod_cast (by push_cast at this ⊢; linarith))
        (by rw [hsq]; have := hR2; push_cast; exact_mod_cast (by push_cast at this ⊢; linarith))
      rw [← hepsN, ← hxfun] at hbr
      -- the own entries are known bit for bit
      have hown_e : ∀ q ∈ g.terms.zip od.bits, ∀ hs : cols.getD q.1.idx 0 < 2560,
          hbF (cols.getD q.1.idx 0) = (Cert.bv q.2).val := by
        intro q hq hs
        obtain ⟨hfinb, hexb, hmarg, hnorm, -⟩ := hterm q hq
        have hrow := hord js hjo
        set c : Fin 2560 := ⟨cols.getD q.1.idx 0, hs⟩ with hcdef
        have hiv : (x js c).ival = fval (Cert.fld P (cols.getD q.1.idx 0)) := by
          have h1 := val_rowE P 2560 c
          rw [← hxP c] at h1
          unfold B16.val colv at h1
          have h133 : (2:ℝ) ^ (-133:ℤ) ≠ 0 := by positivity
          exact_mod_cast mul_right_cancel₀ h133 h1
        have hnormal : (2:ℝ) ^ (-126:ℤ) ≤ |(x js c).val / rho eps (x js)| := by
          have hρ := hbr.2
          have hρpos : 0 < rho eps (x js) := lt_of_lt_of_le (by
            have : (0:ℝ) < ((od.R : ℤ) : ℝ) := by exact_mod_cast hR0
            positivity) hbr.1
          rw [abs_div, abs_of_pos hρpos, le_div_iff₀ hρpos]
          have hv : |(x js c).val| = |((x js c).ival : ℝ)| * (2:ℝ) ^ (-133:ℤ) := by
            unfold B16.val; rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < (2:ℝ) ^ (-133:ℤ))]
          rw [hv, hiv]
          have hn' : ((od.R : ℤ) + 1 : ℝ) * 2 ^ 7 ≤ |(fval (Cert.fld P (cols.getD q.1.idx 0)) : ℝ)| * 2 ^ 40 := by
            have := hnorm
            rw [← Int.cast_abs]
            exact_mod_cast this
          calc (2:ℝ) ^ (-126:ℤ) * rho eps (x js) ≤ (2:ℝ) ^ (-126:ℤ) * ((((od.R : ℤ) : ℝ) + 1) / 2 ^ 40) :=
                mul_le_mul_of_nonneg_left hρ (by positivity)
            _ ≤ |(fval (Cert.fld P (cols.getD q.1.idx 0)) : ℝ)| * (2:ℝ) ^ (-133:ℤ) := by
                have e1 : (2:ℝ) ^ (-126:ℤ) = 2 ^ 7 * (2:ℝ) ^ (-133:ℤ) := by norm_num [zpow_neg]
                rw [e1]
                have hp133 : (0:ℝ) < (2:ℝ) ^ (-133:ℤ) := by positivity
                have h40 : (0:ℝ) < 2 ^ 40 := by positivity
                have h7 : (2:ℝ) ^ 7 * ((((od.R : ℤ) : ℝ) + 1) / 2 ^ 40) ≤ |(fval (Cert.fld P (cols.getD q.1.idx 0)) : ℝ)| := by
                  rw [show (2:ℝ) ^ 7 * ((((od.R : ℤ) : ℝ) + 1) / 2 ^ 40) = ((((od.R : ℤ) : ℝ) + 1) * 2 ^ 7) / 2 ^ 40 by ring,
                    div_le_iff₀ h40]
                  exact hn'
                calc (2:ℝ) ^ 7 * (2:ℝ) ^ (-133:ℤ) * ((((od.R : ℤ) : ℝ) + 1) / 2 ^ 40)
                    = ((2:ℝ) ^ 7 * ((((od.R : ℤ) : ℝ) + 1) / 2 ^ 40)) * (2:ℝ) ^ (-133:ℤ) := by ring
                  _ ≤ |(fval (Cert.fld P (cols.getD q.1.idx 0)) : ℝ)| * (2:ℝ) ^ (-133:ℤ) :=
                      mul_le_mul_of_nonneg_right h7 hp133.le
        have hknown : (K.rms x js c).val = (Cert.bv q.2).val := by
          rcases hmarg with hmarg | hmarg
          · have hc : 2 * (65536 * max |(x js c).ival * 2 ^ 40 - (Cert.bv q.2).ival * (od.R : ℤ)|
                |(x js c).ival * 2 ^ 40 - (Cert.bv q.2).ival * ((od.R : ℤ) + 1)| + |(x js c).ival| * 2 ^ 40) <
                lgap (Cert.bv q.2) * (od.R : ℤ) * 65536 := by
              rw [hiv, ival_bv, lgap_bv]; exact hmarg
            exact rms_known3 hK x js c hd' (fun c => (hrow c).1) (fun c => (hrow c).2)
              (R := (od.R : ℤ)) (by exact_mod_cast hR0) hbr.1 hbr.2 (Cert.bv_fin hfinb) (by rw [ex_bv]; exact hexb) hc hnormal
          · obtain ⟨hm2, hfar⟩ := outerOk_sound hmarg
            have hc : 2 * (65536 * max |(x js c).ival * 2 ^ 40 - (Cert.bv q.2).ival * (od.R : ℤ)|
                |(x js c).ival * 2 ^ 40 - (Cert.bv q.2).ival * ((od.R : ℤ) + 1)| + |(x js c).ival| * 2 ^ 40) <
                2 ^ ((Cert.bv q.2).ex - 1) * (od.R : ℤ) * 65536 := by
              rw [hiv, ival_bv, ex_bv]; exact hm2
            have hf : (0 < (Cert.bv q.2).ival ∧ (Cert.bv q.2).ival * ((od.R : ℤ) + 1) * 65536 ≤ (x js c).ival * 2 ^ 40 * 65535) ∨
                ((Cert.bv q.2).ival < 0 ∧ (x js c).ival * 2 ^ 40 * 65535 ≤ (Cert.bv q.2).ival * ((od.R : ℤ) + 1) * 65536) := by
              rw [hiv, ival_bv]; exact hfar
            exact rms_known3_out hK x js c hd' (fun c => (hrow c).1) (fun c => (hrow c).2)
              (R := (od.R : ℤ)) (by exact_mod_cast hR0) hbr.1 hbr.2 (Cert.bv_fin hfinb) (by rw [ex_bv]; exact hexb) hc hf hnormal
        obtain ⟨hrf, hrv⟩ := rms_fin_small hK.toOk2 heps0 x js hd' (fun c => (hrow c).1) (fun c => (hrow c).2) c
        obtain ⟨-, hn⟩ := norm_one_val hK.toOk2 x js c hrf hrv
        rw [hbFdef]
        simp only [if_pos hjo, dif_pos hs]
        rw [hn, hknown]
      -- every term's source column is below 2560
      have hsrc : ∀ xx ∈ g.terms, cols.getD xx.idx 0 < 2560 := by
        intro xx hxx
        obtain ⟨e, he⟩ := mem_zip_of_mem g.terms u.feat hlen xx hxx
        obtain ⟨f, hf, h1, h2, h3, -, -⟩ := hfe (xx, e) he
        obtain ⟨f', hf', hff, hcol, hj'⟩ := hfeat_of (xx, e) he f hf h1 h2
        obtain ⟨hs, -⟩ := (hin.feat f' hf' ⟨e.1, hcolF (xx, e) he⟩ hcol.symm js hj').1 hjo
        have hsrc' : f.src = f'.src := by rw [← hff]; rfl
        rw [← h3, hsrc']
        exact hs
      have hfsum : (g.terms.map fun xx => (tw xx : ℝ) * hbF (cols.getD xx.idx 0)).sum =
          ((((g.terms.zip od.bits).map fun q => tw q.1 * fval (q.2 % 65536)).sum : ℤ) : ℝ) * (2:ℝ) ^ (-133:ℤ) := by
        rw [sum_zip_fst (fun xx => (tw xx : ℝ) * hbF (cols.getD xx.idx 0)) g.terms od.bits hblen, sum_map_cast_mul]
        apply congrArg
        apply List.map_congr_left
        intro q hq
        have hq1 : q.1 ∈ g.terms := (List.of_mem_zip hq).1
        show (tw q.1 : ℝ) * hbF (cols.getD q.1.idx 0) = _
        rw [hown_e q hq (hsrc q.1 hq1), val_bv]
        push_cast
        ring
      have hfabs : (g.terms.map fun xx => |(tw xx : ℝ) * hbF (cols.getD xx.idx 0)|).sum =
          ((((g.terms.zip od.bits).map fun q => |tw q.1 * fval (q.2 % 65536)|).sum : ℤ) : ℝ) * (2:ℝ) ^ (-133:ℤ) := by
        rw [sum_zip_fst (fun xx => |(tw xx : ℝ) * hbF (cols.getD xx.idx 0)|) g.terms od.bits hblen, sum_map_cast_mul]
        apply congrArg
        apply List.map_congr_left
        intro q hq
        have hq1 : q.1 ∈ g.terms := (List.of_mem_zip hq).1
        show |(tw q.1 : ℝ) * hbF (cols.getD q.1.idx 0)| = _
        rw [hown_e q hq (hsrc q.1 hq1), val_bv, ← mul_assoc, abs_mul _ ((2:ℝ) ^ (-133:ℤ)),
          abs_of_pos (by positivity : (0:ℝ) < (2:ℝ) ^ (-133:ℤ))]
        push_cast
        ring
      obtain ⟨hasum, haabs⟩ := anch_fval_sum u.anch
      have hS : ∑ c, (w ⟨u.k, hk⟩ c).val * (zN p c).val = -384 + 512 * ((flag z s : ℤ) : ℝ) := by
        rw [hsum, hasum, hfsum]
        have h384 : (16 * (u.anch.map fun a => fval (a.2 % 65536)).sum : ℤ) +
            ((g.terms.zip od.bits).map fun q => tw q.1 * fval (q.2 % 65536)).sum = -384 * 2 ^ 133 := by
          rw [add_comm]; exact hsum128
        have hc : ((16 * (u.anch.map fun a => fval (a.2 % 65536)).sum : ℤ) : ℝ) * (2:ℝ) ^ (-133:ℤ) +
            ((((g.terms.zip od.bits).map fun q => tw q.1 * fval (q.2 % 65536)).sum : ℤ) : ℝ) * (2:ℝ) ^ (-133:ℤ) = -384 := by
          rw [← add_mul, ← Int.cast_add, h384]
          push_cast
          norm_num [zpow_neg]
        linarith
      have hA : ∑ c, |(w ⟨u.k, hk⟩ c).val * (zN p c).val| ≤ (2:ℝ) ^ (24:ℤ) * (2:ℝ) ^ od.e := by
        rw [habs, haabs, hfabs]
        have hsz' : 16 * (u.anch.map fun a => |fval (a.2 % 65536)|).sum +
            ((g.terms.zip od.bits).map fun q => |tw q.1 * fval (q.2 % 65536)|).sum + 512 * 2 ^ 133 ≤
            2 ^ (157 + od.e).toNat := by linarith [hsize]
        exact own_size _ _ od.e he1 _ (flag_le1 _ hfl01) hsz'
      have hR' := hK.lin_exact24 w zN p ⟨u.k, hk⟩ hsh (fun c => hwfin c) hfin od.e he1
        (fun c => by
          rcases col_cases_S hchk vq (fun c => (zN p c).val) hz0' c with h0 | ⟨e, he, hec, hwe⟩
          · left; exact h0
          · have hw : w ⟨u.k, hk⟩ c = Cert.bv e.2 := hwe
            rcases List.mem_append.mp he with hAF | hSf
            · rcases List.mem_append.mp hAF with ha | hf
              · right
                refine ⟨by rw [hw]; exact nrm_bv e.2 (hanch e ha).2, ?_⟩
                have hea := hancE e ha
                have hz16 := (hin.anchor c (by rw [← hec]; exact hea)).2
                unfold Nrm; right; rw [hz16]; norm_num [zpow_neg]
              · right
                refine ⟨by rw [hw]; exact nrm_bv e.2 (hfeatn e hf), ?_⟩
                obtain ⟨xx, hxe⟩ := mem_zip_snd g.terms u.feat hlen e hf
                obtain ⟨f, hff, h1, h2, -, -, -⟩ := hfe (xx, e) hxe
                obtain ⟨f', hf', hff', hcol, hj'⟩ := hfeat_of (xx, e) hxe f hff h1 h2
                have hce : c.val = f'.col := by rw [← hec, hcol]
                obtain ⟨-, -, -, hylo⟩ := (hin.feat f' hf' c hce js hj').1 hjo
                unfold Nrm; right
                have : (2:ℝ) ^ (-126:ℤ) ≤ (2:ℝ) ^ (-120:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
                linarith
            · have hzc := hzS e hSf
              have hlt' : e.1 < 2560 := hlt e (hperm.symm.subset (List.mem_append_right _ hSf))
              unfold ext at hzc
              rw [dif_pos hlt'] at hzc
              have hc' : (⟨e.1, hlt'⟩ : Fin 2560) = c := Fin.ext hec
              rw [hc'] at hzc
              beta_reduce at hzc
              have hz01 : z e.1 = 0 ∨ z e.1 = 1 := by
                unfold flagE at hSf
                obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hSf
                exact hsel31 c0 hc0
              rcases hz01 with h0 | h1
              · left; rw [hzc, h0]; simp
              · right
                have he2 : e.2 = 18688 := (flagE_mem hSf).1
                refine ⟨by rw [hw, he2]; exact nrm_bv 18688 nrm_flagbits, ?_⟩
                unfold Nrm; right
                rw [hzc, h1]
                norm_num [zpow_neg])
        (fun c => by
          rcases col_cases_S hchk vq (fun c => (zN p c).val) hz0' c with h0 | ⟨e, he, hec, hwe⟩
          · exact ⟨0, by rw [h0]; simp⟩
          · have hw : w ⟨u.k, hk⟩ c = Cert.bv e.2 := hwe
            rcases List.mem_append.mp he with hAF | hSf
            · rcases List.mem_append.mp hAF with ha | hf
              · obtain ⟨kk, hkk⟩ := (hanch e ha).1
                refine ⟨kk, ?_⟩
                have hea := hancE e ha
                have hz16 := (hin.anchor c (by rw [← hec]; exact hea)).2
                rw [hw, hz16, val_bv, hkk]
                push_cast
                rw [pow_toNat _ (by omega)]
                rw [show (2:ℝ) ^ (129 + od.e) = (2:ℝ) ^ (129:ℤ) * (2:ℝ) ^ od.e by
                  rw [← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]]
                have : (2:ℝ) ^ (129:ℤ) * (2:ℝ) ^ (-133:ℤ) * 16 = 1 := by
                  rw [← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]; norm_num
                linear_combination ((kk : ℝ) * (2:ℝ) ^ od.e) * this
              · obtain ⟨xx, hxe⟩ := mem_zip_snd g.terms u.feat hlen e hf
                obtain ⟨f, hff, h1, h2, h3, h4, h5⟩ := hfe (xx, e) hxe
                have hxx : xx ∈ g.terms := (List.of_mem_zip hxe).1
                obtain ⟨b, hb⟩ := mem_zip_of_mem g.terms od.bits hblen xx hxx
                obtain ⟨-, -, -, -, hdiv⟩ := hterm (xx, b) hb
                obtain ⟨kk, hkk⟩ := hdiv
                refine ⟨kk, ?_⟩
                have hzc : (zN p c).val = 16 * (2:ℝ) ^ f.oe * hbF (cols.getD xx.idx 0) := by
                  have := hfeatv (xx, e) hxe f hff h1 h2 h3
                  unfold ext at this
                  rw [dif_pos (hcolF (xx, e) hxe)] at this
                  have hc' : (⟨(xx, e).2.1, hcolF (xx, e) hxe⟩ : Fin 2560) = c := Fin.ext hec
                  rw [hc'] at this
                  exact this
                rw [hw, hzc, hown_e (xx, b) hb (hsrc xx hxx)]
                have htb := termBits_sound f.oe xx e.2 h4 h5
                have : (Cert.bv e.2).val * (16 * (2:ℝ) ^ f.oe * (Cert.bv b).val) = (tw xx : ℝ) * (Cert.bv b).val := by
                  rw [← htb]; ring
                rw [this, val_bv]
                have hk' : ((tw xx * fval (b % 65536) : ℤ) : ℝ) = (kk : ℝ) * (2:ℝ) ^ ((133 + od.e).toNat : ℕ) := by
                  rw [hkk]; push_cast; ring
                rw [pow_toNat _ (by omega)] at hk'
                have e2 : (2:ℝ) ^ (133 + od.e) * (2:ℝ) ^ (-133:ℤ) = (2:ℝ) ^ od.e := by
                  rw [← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), show 133 + od.e + -133 = od.e by ring]
                push_cast at hk'
                calc (tw xx : ℝ) * ((fval (b % 65536) : ℝ) * (2:ℝ) ^ (-133:ℤ))
                    = ((tw xx : ℝ) * (fval (b % 65536) : ℝ)) * (2:ℝ) ^ (-133:ℤ) := by ring
                  _ = (kk : ℝ) * ((2:ℝ) ^ (133 + od.e) * (2:ℝ) ^ (-133:ℤ)) := by rw [hk']; ring
                  _ = (kk : ℝ) * (2:ℝ) ^ od.e := by rw [e2]
            · -- a flag column: 512 z_c, a whole multiple of 2^e (e <= 0)
              have hzc := hzS e hSf
              have hlt' : e.1 < 2560 := hlt e (hperm.symm.subset (List.mem_append_right _ hSf))
              unfold ext at hzc
              rw [dif_pos hlt'] at hzc
              have hc' : (⟨e.1, hlt'⟩ : Fin 2560) = c := Fin.ext hec
              rw [hc'] at hzc
              beta_reduce at hzc
              have he2 : e.2 = 18688 := (flagE_mem hSf).1
              refine ⟨512 * z e.1 * 2 ^ (-od.e).toNat, ?_⟩
              rw [hw, he2, hzc, val_flagbits]
              push_cast
              have hpow : (2:ℝ) ^ ((-od.e).toNat : ℕ) * (2:ℝ) ^ od.e = 1 := by
                rw [pow_toNat _ (by omega), ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]; simp
              have h19 : (2:ℝ) ^ 19 * (2:ℝ) ^ (-10:ℤ) = 512 := by norm_num [zpow_neg]
              linear_combination (512 * (z e.1 : ℝ)) * hpow.symm + (z e.1 : ℝ) * h19 - (z e.1 : ℝ) * h19)
        hA
        (by
          have h24 : (2:ℝ) ^ (24:ℤ) * (2:ℝ) ^ od.e ≤ (2:ℝ) ^ (120:ℤ) := by
            rw [← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
            exact zpow_le_zpow_right₀ (by norm_num) (by omega)
          linarith)
      rw [hS] at hR'
      rcases hfl01 with hf0 | hf1
      · -- flag 0: exactly -384
        have hv : ((flag z s : ℤ) : ℝ) = 0 := by rw [hf0]; norm_num
        rw [hv] at hR'
        have hval := hR'.of_int (-3) 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        refine ⟨hR'.fin, Or.inr (by rw [hval]; norm_num), ⟨fun h => by rw [hval] at h; norm_num at h, fun h => ?_⟩⟩
        rw [hf0] at h
        exact absurd h.1 (by norm_num)
      · -- flag 1: exactly 128
        have hv : ((flag z s : ℤ) : ℝ) = 1 := by rw [hf1]; norm_num
        rw [hv] at hR'
        have hval := hR'.of_int 128 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        have h128 : (K.lin w zN p ⟨u.k, hk⟩).val = 128 := by rw [hval]; norm_num
        exact ⟨hR'.fin, Or.inl h128, ⟨fun _ => ⟨hf1, js, hjs, hjo, htok⟩, fun _ => h128⟩⟩
    · -- another ordinary token at the selected place
      set ρ := rho eps (Cert.rowE (rowOf (tokAt js)) 2560) with hρdef
      have hρpos : 0 < ρ := by
        rw [hρdef]
        unfold rho
        apply Real.sqrt_pos.mpr
        exact add_pos_of_nonneg_of_pos (div_nonneg (Finset.sum_nonneg fun c _ => sq_nonneg _) (Nat.cast_nonneg _)) heps0
      have hxfun : x js = Cert.rowE (rowOf (tokAt js)) 2560 := funext (hx js hjo)
      have hq : ∀ xx ∈ g.terms, |hbF (cols.getD xx.idx 0) - colv (rowOf (tokAt js)) (cols.getD xx.idx 0) / ρ| ≤
          (2:ℝ) ^ (-7:ℤ) * |colv (rowOf (tokAt js)) (cols.getD xx.idx 0) / ρ| + (2:ℝ) ^ (-134:ℤ) := by
        intro xx hxx
        obtain ⟨e, he⟩ := mem_zip_of_mem g.terms u.feat hlen xx hxx
        obtain ⟨f, hf, h1, h2, h3, -, -⟩ := hfe (xx, e) he
        obtain ⟨f', hf', hff, hcol, hj'⟩ := hfeat_of (xx, e) he f hf h1 h2
        obtain ⟨hs, -⟩ := (hin.feat f' hf' ⟨e.1, hcolF (xx, e) he⟩ hcol.symm js hj').1 hjo
        have hsrc' : f.src = f'.src := by rw [← hff]; rfl
        rw [← hsrc', h3] at hs
        have hrow := hord js hjo
        obtain ⟨-, hn⟩ := norm_ones_err hK.toOk2 heps0 x js hd' (fun c => (hrow c).1) (fun c => (hrow c).2)
          ⟨cols.getD xx.idx 0, hs⟩
        have hv : (x js ⟨cols.getD xx.idx 0, hs⟩).val = colv (rowOf (tokAt js)) (cols.getD xx.idx 0) := by
          rw [hx js hjo, val_rowE]
        rw [hv, hxfun] at hn
        rw [hbFdef]
        simp only [if_pos hjo, dif_pos hs]
        exact hn
      have hrow : (g.terms.map fun xx => (tw xx : ℝ) * (colv (rowOf (tokAt js)) (cols.getD xx.idx 0) / ρ)).sum +
          385 / 32768 * (g.terms.map fun xx => |(tw xx : ℝ) * (colv (rowOf (tokAt js)) (cols.getD xx.idx 0) / ρ)|).sum ≤
            (g.bs : ℝ) / 2 ^ 40 := by
        obtain ⟨e1, e2⟩ := sum_tw_div g.terms (fun xx => colv (rowOf (tokAt js)) (cols.getD xx.idx 0)) ρ
        rw [e1, e2, abs_of_pos hρpos]
        have : gsum (rowOf (tokAt js)) cols g / ρ =
            (g.terms.map fun xx => (tw xx : ℝ) * colv (rowOf (tokAt js)) (cols.getD xx.idx 0)).sum / ρ +
            385 / 32768 * ((g.terms.map fun xx => |(tw xx : ℝ) * colv (rowOf (tokAt js)) (cols.getD xx.idx 0)|).sum / ρ) := by
          unfold gsum
          ring
        rw [← this]
        exact hgok js hjo (fun h => htok h.symm)
      have ht := gate_neg (w ⟨u.k, hk⟩) (zN p) t hL g.terms (fun xx => hbF (cols.getD xx.idx 0))
        (fun xx => colv (rowOf (tokAt js)) (cols.getD xx.idx 0) / ρ) _ _ g.bs hsum habs hwz hq hrow (htw_sound g htw) hdata
      have hneg := gate_neg_round hR ht
      refine ⟨hR.fin, Or.inr hneg, ⟨fun h => absurd h (by linarith), fun h => ?_⟩⟩
      obtain ⟨-, js', hjs', -, htok'⟩ := h
      have := hjsu js' hjs'
      subst this
      exact absurd htok' htok
  · -- a MARK at the selected place: the copied entries are at most 4 2^oe, so q = hb with |q| <= 1/4
    have hq4 : ∀ xx ∈ g.terms, |hbF (cols.getD xx.idx 0)| ≤ 1 / 4 := by
      intro xx hxx
      obtain ⟨e, he⟩ := mem_zip_of_mem g.terms u.feat hlen xx hxx
      obtain ⟨f, hf, h1, h2, h3, -, -⟩ := hfe (xx, e) he
      obtain ⟨f', hf', hff, hcol, hj'⟩ := hfeat_of (xx, e) he f hf h1 h2
      have hc := hcolF (xx, e) he
      have hb4 := ((hin.feat f' hf' ⟨e.1, hc⟩ hcol.symm js hj').2 hjo).2
      rw [hbFdef]
      simp only [if_neg hjo]
      rw [← h3, find_src hsrcU hf]
      simp only []
      have hcol' : f.col = e.1 := h1
      rw [hcol']
      unfold ext
      rw [dif_pos hc]
      have hoe : f.oe = f'.oe := by rw [← hff]; rfl
      rw [hoe]
      have hp : (0 : ℝ) < 16 * (2:ℝ) ^ f'.oe := by positivity
      rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
      linarith
    have hq0 : ∀ xx ∈ g.terms, |hbF (cols.getD xx.idx 0) - hbF (cols.getD xx.idx 0)| ≤
        (2:ℝ) ^ (-7:ℤ) * |hbF (cols.getD xx.idx 0)| + (2:ℝ) ^ (-134:ℤ) := by
      intro xx _
      rw [sub_self, abs_zero]
      exact add_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) (by norm_num)
    have hrowM := mark_row g hmk (fun xx => hbF (cols.getD xx.idx 0)) hq4
    have ht := gate_neg (w ⟨u.k, hk⟩) (zN p) t hL g.terms (fun xx => hbF (cols.getD xx.idx 0))
      (fun xx => hbF (cols.getD xx.idx 0)) _ _ g.bs hsum habs hwz hq0 hrowM (htw_sound g htw) hdata
    have hneg := gate_neg_round hR ht
    refine ⟨hR.fin, Or.inr hneg, ⟨fun h => absurd h (by linarith), fun h => ?_⟩⟩
    obtain ⟨-, js', hjs', hjo', -⟩ := h
    have := hjsu js' hjs'
    subst this
    exact absurd hjo' hjo

end TM.Parse.G8
