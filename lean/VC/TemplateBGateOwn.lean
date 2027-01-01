/-
VC.TemplateBGateOwn: the gate of a class unit of the 4B read layer at a mark is exactly 128 when the token at its place is the class's
own token, and the constant unit's gate is exactly 128 at every mark.  The own token's stored normalised entries at the class's
source columns are known bit for bit (rms_known, with the scale bracket R of its row and a margin check per entry, `ownChk`); then
every product of the gate row with the normed row at the mark is a whole multiple of 2^e, they add up to the anchor part plus S = 128,
and lin_exact24 gives the stored gate 128.
-/
import VC.TemplateBGateMark
import VC.TemplateBExact

open scoped BigOperators
open B16 NetSem NetSem2

namespace VC.TB

/-! ## Bit patterns -/

theorem toNat_bv (n : ℕ) : (Cert.bv n).toNat = n % 65536 := by
  unfold Cert.bv; rw [BitVec.toNat_ofNat]

theorem ival_bv (n : ℕ) : (Cert.bv n).ival = fval (n % 65536) := by
  have h := val_bv n
  unfold B16.val at h
  have h133 : (2:ℝ) ^ (-133:ℤ) ≠ 0 := by positivity
  have := mul_right_cancel₀ h133 h
  exact_mod_cast this

theorem ex_bv (n : ℕ) : (Cert.bv n).ex = (n % 65536) / 128 % 256 := by unfold B16.ex; rw [toNat_bv]

theorem fr_bv (n : ℕ) : (Cert.bv n).fr = (n % 65536) % 128 := by unfold B16.fr; rw [toNat_bv]

/-- lgap of a bit pattern, as a whole number -/
def lgapN (n : ℕ) : ℤ := if (n % 65536) % 128 = 0 then 2 ^ ((n % 65536) / 128 % 256 - 2) else 2 ^ ((n % 65536) / 128 % 256 - 1)

theorem lgap_bv (n : ℕ) : lgap (Cert.bv n) = lgapN n := by
  unfold lgap lgapN; rw [ex_bv, fr_bv]

/-- not subnormal: the size is 0 or at least 2^7 units of 2^-133 -/
def nrmB (n : ℕ) : Bool := Nat.beq (Cert.magOf (n % 65536)) 0 || Nat.ble 128 (Cert.magOf (n % 65536))

theorem abs_fval (b : ℕ) : |fval b| = (Cert.magOf b : ℤ) := by
  unfold fval; split_ifs <;> simp

theorem nrm_bv (n : ℕ) (h : nrmB n = true) : Nrm (Cert.bv n) := by
  unfold nrmB at h
  simp only [Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq] at h
  unfold Nrm
  rw [val_bv]
  have hp : (0:ℝ) < (2:ℝ) ^ (-133:ℤ) := by positivity
  rcases h with h0 | h1
  · left; unfold fval; rw [h0]; simp
  · right
    rw [abs_mul, abs_of_pos hp]
    have hm : (128:ℝ) ≤ |(fval (n % 65536) : ℝ)| := by
      rw [← Int.cast_abs, abs_fval]; exact_mod_cast h1
    have e : (2:ℝ) ^ (-126:ℤ) = 128 * (2:ℝ) ^ (-133:ℤ) := by norm_num [zpow_neg]
    rw [e]
    exact mul_le_mul_of_nonneg_right hm hp.le

/-! ## The constant unit -/

/-- **the constant unit**: its gate row lists 8 (bits 16640) at the anchor column 1 and nothing else; at a mark the normed row is 16
there and 0 at every other veto-zero column, so its gate is exactly 128 -/
theorem gate_const {K : Kernel} {eps base : ℝ} {Tmax Pmax F : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}
    (hK : K.Ok3 eps base 64 Tmax Pmax Ws Ns) (hsh : Sh2 Ws (Fin F) (Fin 2560)) {T : ℕ} (z : Fin T → Fin 2560 → B16) (p : Fin T)
    (vq : ℕ) (rows : List Cert.RowSpec) (k : ℕ) (hk : k < F) (r : Cert.RowSpec) (hr : rows.find? (fun r => r.i == k) = some r)
    (hrest : r.rest = [(1, 16640)])
    (hzfin : ∀ c, (z p c).fin) (hz1 : (z p ⟨1, by norm_num⟩).val = 16)
    (hz0 : ∀ c : Fin 2560, Cert.fld vq c.val % 32768 ≠ 0 → (z p c).val = 0)
    (hwfin : ∀ c : Fin 2560, (Cert.bentry rows vq k c.val).fin) :
    (K.lin (fun (j : Fin F) (c : Fin 2560) => Cert.bentry rows vq j.val c.val) z p ⟨k, hk⟩).fin ∧
    (K.lin (fun (j : Fin F) (c : Fin 2560) => Cert.bentry rows vq j.val c.val) z p ⟨k, hk⟩).val = 128 := by
  set w : Fin F → Fin 2560 → B16 := fun j c => Cert.bentry rows vq j.val c.val with hwdef
  have h8 : (Cert.bv 16640).val = 8 := by rw [val_bv]; unfold fval; norm_num [Cert.magOf, zpow_neg]
  -- every product: 128 at column 1, 0 elsewhere
  have hprod : ∀ c : Fin 2560, (w ⟨k, hk⟩ c).val * (z p c).val = if c = ⟨1, by norm_num⟩ then 128 else 0 := by
    intro c
    by_cases hzc : (z p c).val = 0
    · split_ifs with hc
      · rw [hc] at hzc; rw [hz1] at hzc; norm_num at hzc
      · rw [hzc, mul_zero]
    · have hv : Cert.fld vq c.val % 32768 = 0 := by
        by_contra h; exact hzc (hz0 c h)
      have hw : w ⟨k, hk⟩ c = Cert.bv (Cert.restAt r.rest c.val) := by
        show Cert.bentry rows vq k c.val = _
        unfold Cert.bentry Cert.entryBits
        rw [hr]
        rcases hvx : r.vexp with _ | e
        · simp [hvx]
        · simp [hvx, hv]
      rw [hw, hrest]
      by_cases hc : c = ⟨1, by norm_num⟩
      · rw [if_pos hc, hc]
        simp only [Cert.restAt, if_true]
        rw [h8, hz1]; norm_num
      · rw [if_neg hc]
        have hc' : (1:ℕ) ≠ c.val := fun h => hc (Fin.ext h.symm)
        simp only [Cert.restAt, if_neg hc', Cert.bv_zero, NetSem2.val_zero16, zero_mul]
  have hsum : ∑ c, (w ⟨k, hk⟩ c).val * (z p c).val = 128 := by
    rw [Finset.sum_congr rfl (fun c _ => hprod c), Finset.sum_ite_eq']
    simp
  have habs : ∑ c, |(w ⟨k, hk⟩ c).val * (z p c).val| = 128 := by
    rw [Finset.sum_congr rfl (fun c _ => by rw [hprod c]), Finset.sum_congr rfl (fun c _ => by rw [abs_ite]) ]
    simp
  have hR := hK.lin_exact24 w z p ⟨k, hk⟩ hsh (fun c => hwfin c) hzfin 0 (by norm_num)
    (fun c => by
      by_cases hc : c = ⟨1, by norm_num⟩
      · right
        have hw : w ⟨k, hk⟩ c = Cert.bv 16640 := by
          rw [hc]
          show Cert.bentry rows vq k 1 = _
          have hv : Cert.fld vq 1 % 32768 = 0 := by
            by_contra h; have := hz0 ⟨1, by norm_num⟩ h; rw [hz1] at this; norm_num at this
          unfold Cert.bentry Cert.entryBits
          rw [hr]
          rcases hvx : r.vexp with _ | e
          · simp [hvx, hrest, Cert.restAt]
          · simp [hvx, hv, hrest, Cert.restAt]
        refine ⟨?_, ?_⟩
        · rw [hw]; exact nrm_bv 16640 (by decide)
        · unfold Nrm; right; rw [hc, hz1]; norm_num [zpow_neg]
      · left; rw [hprod c, if_neg hc])
    (fun c => ⟨if c = ⟨1, by norm_num⟩ then 128 else 0, by rw [hprod c]; split_ifs <;> simp⟩)
    (by rw [habs]; norm_num) (by rw [habs]; norm_num)
  rw [hsum] at hR
  refine ⟨hR.fin, ?_⟩
  have := hR.of_int 128 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [this]; norm_num

/-! ## The listed entries of a gate row, column by column -/

theorem restAt_of_mem : ∀ (rest : List (ℕ × ℕ)), (rest.map (·.1)).Nodup → ∀ e ∈ rest, Cert.restAt rest e.1 = e.2
  | [], _, e, he => absurd he (by simp)
  | e' :: es, hnd, e, he => by
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [Cert.restAt]
    rcases List.mem_cons.mp he with h | h
    · rw [h, if_pos rfl]
    · have hne : e'.1 ≠ e.1 := by
        intro h'
        apply hnd.1
        rw [h']
        exact List.mem_map_of_mem h
      rw [if_neg hne]
      exact restAt_of_mem es hnd.2 e h

theorem mem_zip_snd {α β : Type} : ∀ (terms : List α) (feat : List β), feat.length = terms.length →
    ∀ e ∈ feat, ∃ x, (x, e) ∈ terms.zip feat
  | _, [], _, e, he => absurd he (by simp)
  | [], _ :: _, h, _, _ => by simp at h
  | t :: ts, e' :: es, hlen, e, he => by
    rcases List.mem_cons.mp he with h | h
    · exact ⟨t, by rw [h]; simp⟩
    · obtain ⟨x, hx⟩ := mem_zip_snd ts es (by simpa using hlen) e h
      exact ⟨x, by simp [hx]⟩

/-- **a column of a checked gate row read at a row that lives on veto-zero columns**: the product is 0, or the column is one of
the unit's listed entries and the gate row holds that entry there -/
theorem col_cases {rows : List Cert.RowSpec} {anc : List Nat} {feats : List FeatCol} {cols : List Nat} {g : GSpec} {u : UnitG}
    (hchk : unitChk rows anc feats cols g u = true) (vq : ℕ) (z : Fin 2560 → ℝ)
    (hz0 : ∀ c : Fin 2560, Cert.fld vq c.val % 32768 ≠ 0 → z c = 0) (c : Fin 2560) :
    (Cert.bentry rows vq u.k c.val).val * z c = 0 ∨
      ∃ e ∈ u.anch ++ u.feat, e.1 = c.val ∧ Cert.bentry rows vq u.k c.val = Cert.bv e.2 := by
  obtain ⟨r, hr, hperm, hnd, -, -, -, -, -, -⟩ := unitChk_sound hchk
  by_cases hzc : z c = 0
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

/-! ## The check of the own token -/

/-- the outer-gap margin of an own entry (stored entry eI, normalised entry bI with exponent field ex, scale bracket R): the exact
normalised value lies beyond bI (same sign, farther from 0) and within half a unit of bI's binade -/
def outerOk (eI bI : ℤ) (ex : ℕ) (R : ℤ) : Bool :=
  decide (2 * (65536 * max |eI * 2 ^ 40 - bI * R| |eI * 2 ^ 40 - bI * (R + 1)| + |eI| * 2 ^ 40) < 2 ^ (ex - 1) * R * 65536) &&
  ((decide (0 < bI) && decide (bI * (R + 1) * 65536 ≤ eI * 2 ^ 40 * 65535)) ||
    (decide (bI < 0) && decide (eI * 2 ^ 40 * 65535 ≤ bI * (R + 1) * 65536)))

theorem outerOk_sound {eI bI : ℤ} {ex : ℕ} {R : ℤ} (h : outerOk eI bI ex R = true) :
    2 * (65536 * max |eI * 2 ^ 40 - bI * R| |eI * 2 ^ 40 - bI * (R + 1)| + |eI| * 2 ^ 40) < 2 ^ (ex - 1) * R * 65536 ∧
    ((0 < bI ∧ bI * (R + 1) * 65536 ≤ eI * 2 ^ 40 * 65535) ∨ (bI < 0 ∧ eI * 2 ^ 40 * 65535 ≤ bI * (R + 1) * 65536)) := by
  unfold outerOk at h
  simpa only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] using h

/-- the data of a class's own token: the scale bracket R of its row (R / 2^40 <= ρ <= (R + 1) / 2^40), the exponent e of the
exact gate sum (every product a whole multiple of 2^e), and the stored normalised entry (bits) of every term of the class gate -/
structure OwnData where
  R : Nat
  e : Int
  bits : List Nat

/-- **the scale bracket of a class token's row** (row P of 2560 entries, eps = 1 / 10^6): R / 2^40 <= ρ <= (R + 1) / 2^40, in whole
numbers; checked once per class token -/
def brkChk (P R : Nat) : Bool :=
  Nat.ble (R ^ 2 * 2 ^ 186 * 2560000000) (sqRow 10 P * 1000000 + 2560 * 2 ^ 266) &&
  Nat.ble (sqRow 10 P * 1000000 + 2560 * 2 ^ 266) ((R + 1) ^ 2 * 2 ^ 186 * 2560000000) &&
  Nat.blt 0 R

theorem brkChk_sound {P R : Nat} (h : brkChk P R = true) :
    R ^ 2 * 2 ^ 186 * 2560000000 ≤ sqRow 10 P * 1000000 + 2560 * 2 ^ 266 ∧
    sqRow 10 P * 1000000 + 2560 * 2 ^ 266 ≤ (R + 1) ^ 2 * 2 ^ 186 * 2560000000 ∧ 0 < R := by
  unfold brkChk at h
  simpa only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, and_assoc] using h

/-- **the check of the own token of a class unit** (row P of 2560 entries, scale bracket od.R checked by brkChk): for every term the
known-entry margin of rms_known (or the outer-gap margin, outerOk), the entry not subnormal after the norm, and the product with Lam
a whole multiple of 2^e; the
anchor products whole multiples of 2^e; no listed entry subnormal; the exact sum 128 and its size within 24 bits -/
def ownChk (P : Nat) (cols : List Nat) (g : GSpec) (u : UnitG) (od : OwnData) : Bool :=
  decide (-126 ≤ od.e) && decide (od.e ≤ 0) &&
  od.bits.length == g.terms.length &&
  (g.terms.zip od.bits).all (fun q =>
    Cert.finB q.2 && decide (2 ≤ (q.2 % 65536) / 128 % 256) &&
    (decide (2 * (65536 * max |fval (Cert.fld P (cols.getD q.1.idx 0)) * 2 ^ 40 - fval (q.2 % 65536) * (od.R : ℤ)|
        |fval (Cert.fld P (cols.getD q.1.idx 0)) * 2 ^ 40 - fval (q.2 % 65536) * ((od.R : ℤ) + 1)| +
        |fval (Cert.fld P (cols.getD q.1.idx 0))| * 2 ^ 40) < lgapN q.2 * (od.R : ℤ) * 65536) ||
      outerOk (fval (Cert.fld P (cols.getD q.1.idx 0))) (fval (q.2 % 65536)) ((q.2 % 65536) / 128 % 256) (od.R : ℤ)) &&
    decide (((od.R : ℤ) + 1) * 2 ^ 7 ≤ |fval (Cert.fld P (cols.getD q.1.idx 0))| * 2 ^ 40) &&
    decide ((2:ℤ) ^ (133 + od.e).toNat ∣ tw q.1 * fval (q.2 % 65536))) &&
  u.anch.all (fun a => decide ((2:ℤ) ^ (129 + od.e).toNat ∣ fval (a.2 % 65536)) && nrmB a.2) &&
  u.feat.all (fun f => nrmB f.2) &&
  decide (((g.terms.zip od.bits).map fun q => tw q.1 * fval (q.2 % 65536)).sum +
    16 * (u.anch.map fun a => fval (a.2 % 65536)).sum = 128 * 2 ^ 133) &&
  decide (((g.terms.zip od.bits).map fun q => |tw q.1 * fval (q.2 % 65536)|).sum +
    16 * (u.anch.map fun a => |fval (a.2 % 65536)|).sum ≤ 2 ^ (157 + od.e).toNat)

theorem ownChk_sound {P : Nat} {cols : List Nat} {g : GSpec} {u : UnitG} {od : OwnData} (h : ownChk P cols g u od = true) :
    -126 ≤ od.e ∧ od.e ≤ 0 ∧ od.bits.length = g.terms.length ∧
    (∀ q ∈ g.terms.zip od.bits, Cert.finB q.2 = true ∧ 2 ≤ (q.2 % 65536) / 128 % 256 ∧
      (2 * (65536 * max |fval (Cert.fld P (cols.getD q.1.idx 0)) * 2 ^ 40 - fval (q.2 % 65536) * (od.R : ℤ)|
        |fval (Cert.fld P (cols.getD q.1.idx 0)) * 2 ^ 40 - fval (q.2 % 65536) * ((od.R : ℤ) + 1)| +
        |fval (Cert.fld P (cols.getD q.1.idx 0))| * 2 ^ 40) < lgapN q.2 * (od.R : ℤ) * 65536 ∨
        outerOk (fval (Cert.fld P (cols.getD q.1.idx 0))) (fval (q.2 % 65536)) ((q.2 % 65536) / 128 % 256) (od.R : ℤ) = true) ∧
      ((od.R : ℤ) + 1) * 2 ^ 7 ≤ |fval (Cert.fld P (cols.getD q.1.idx 0))| * 2 ^ 40 ∧
      (2:ℤ) ^ (133 + od.e).toNat ∣ tw q.1 * fval (q.2 % 65536)) ∧
    (∀ a ∈ u.anch, (2:ℤ) ^ (129 + od.e).toNat ∣ fval (a.2 % 65536) ∧ nrmB a.2 = true) ∧
    (∀ f ∈ u.feat, nrmB f.2 = true) ∧
    ((g.terms.zip od.bits).map fun q => tw q.1 * fval (q.2 % 65536)).sum +
      16 * (u.anch.map fun a => fval (a.2 % 65536)).sum = 128 * 2 ^ 133 ∧
    ((g.terms.zip od.bits).map fun q => |tw q.1 * fval (q.2 % 65536)|).sum +
      16 * (u.anch.map fun a => |fval (a.2 % 65536)|).sum ≤ 2 ^ (157 + od.e).toNat := by
  unfold ownChk at h
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, and_assoc] at h
  obtain ⟨h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  refine ⟨h4, h5, h6, fun q hq => ?_, fun a ha => ?_, h9, h10, h11⟩
  · have := h7 q hq
    simpa [and_assoc] using this
  · have := h8 a ha
    simpa [and_assoc] using this

/-! ## The own token's gate -/

theorem rms_fin_small {K : Kernel} {eps : ℝ} {m0 Tmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}
    (hK : K.Ok2 eps m0 Tmax Ws Ns) (he : 0 < eps) {I κ : Type} [Fintype κ] (x : I → κ → B16) (i : I)
    (hsz : Sz2 Ns (Fintype.card κ)) (hfin : ∀ c, (x i c).fin) (hbig : ∀ c, |(x i c).val| ≤ (2:ℝ) ^ (56:ℤ)) (c : κ) :
    (K.rms x i c).fin ∧ |(K.rms x i c).val| ≤ (2:ℝ) ^ (120:ℤ) := by
  obtain ⟨t, ht, hr⟩ := hK.rms_ok x i hsz hfin hbig c
  set q := (x i c).val / rho eps (x i) with hq
  have hqb := q_le eps he (x i) c
  have hcard : (Fintype.card κ : ℝ) ≤ 65536 := by exact_mod_cast hsz.1
  have e10 : (2:ℝ) ^ (-10:ℤ) = 1 / 1024 := by norm_num [zpow_neg]
  rw [e10] at ht
  have hta : |t| ≤ 2 * |q| := by
    have := abs_sub_abs_le_abs_sub t q
    have := abs_nonneg q
    linarith
  have ht120 : |t| ≤ (2:ℝ) ^ (120:ℤ) := by
    have h1 : (2:ℝ) * (65536 + 1) ≤ (2:ℝ) ^ (120:ℤ) := by norm_num
    linarith
  have herr := hr.err ht120
  refine ⟨hr.fin, ?_⟩
  have h134 : (2:ℝ) ^ (-134:ℤ) ≤ 1 := by norm_num [zpow_neg]
  have h1 : |(K.rms x i c).val| ≤ |t| + |t| / 256 + (2:ℝ) ^ (-134:ℤ) := by
    have := abs_sub_abs_le_abs_sub (K.rms x i c).val t
    linarith
  have h2 : (2:ℝ) * (65536 + 1) * (1 + 1 / 256) + 1 ≤ (2:ℝ) ^ (120:ℤ) := by norm_num
  nlinarith [abs_nonneg t]

theorem sum_zip_fst {α β : Type} (G : α → ℝ) : ∀ (terms : List α) (bits : List β), bits.length = terms.length →
    (terms.map G).sum = ((terms.zip bits).map fun q => G q.1).sum
  | [], _, _ => by simp
  | _ :: _, [], h => by simp at h
  | x :: xs, b :: bs, h => by
    simp only [List.map_cons, List.sum_cons, List.zip_cons_cons]
    rw [sum_zip_fst G xs bs (by simpa using h)]

theorem sum_map_cast_mul {α : Type} (f : α → ℤ) (c : ℝ) : ∀ L : List α,
    (((L.map f).sum : ℤ) : ℝ) * c = (L.map fun x => (f x : ℝ) * c).sum
  | [] => by simp
  | x :: L => by simp only [List.map_cons, List.sum_cons, Int.cast_add, add_mul, sum_map_cast_mul f c L]

theorem pow_toNat (a : ℤ) (ha : 0 ≤ a) : (2:ℝ) ^ (a.toNat : ℕ) = (2:ℝ) ^ a := by
  rw [← zpow_natCast, Int.toNat_of_nonneg ha]

theorem anch_fval_sum : ∀ L : List (ℕ × ℕ),
    (L.map fun e => (Cert.bv e.2).val * 16).sum = ((16 * (L.map fun a => fval (a.2 % 65536)).sum : ℤ) : ℝ) * (2:ℝ) ^ (-133:ℤ) ∧
    (L.map fun e => |(Cert.bv e.2).val * 16|).sum =
      ((16 * (L.map fun a => |fval (a.2 % 65536)|).sum : ℤ) : ℝ) * (2:ℝ) ^ (-133:ℤ)
  | [] => by simp
  | e :: es => by
    obtain ⟨ih1, ih2⟩ := anch_fval_sum es
    simp only [List.map_cons, List.sum_cons]
    rw [ih1, ih2, val_bv]
    have hp : (0:ℝ) < (2:ℝ) ^ (-133:ℤ) := by positivity
    constructor
    · push_cast; ring
    · rw [abs_mul, abs_mul, abs_of_pos hp, abs_of_pos (by norm_num : (0:ℝ) < 16), ← Int.cast_abs]
      push_cast; ring

/-- **the stored gate of a class unit at a mark is exactly 128 when the token at its place is the class's own token**: the
hand-over at the mark, the check of the unit's row, the check of the own token (row P) -/
theorem gate_own {K : Kernel} {eps base : ℝ} {Tmax Pmax F : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}
    (hK : K.Ok3 eps base 64 Tmax Pmax Ws Ns) (heps : eps = 1 / 1000000) (hd : Sz2 Ns 2560)
    (hsh : Sh2 Ws (Fin F) (Fin 2560))
    {T : ℕ} (x y1 : Fin T → Fin 2560 → B16) (p : Fin T) (anc : List Nat) (feats : List FeatCol) (ordAt : Fin T → Prop)
    (hin : MarkIn K x y1 p anc feats ordAt)
    (hanc : anc = [1, 3, 6, 8, 9, 10, 11, 13, 15, 17])
    (hfeat : ∀ f ∈ feats, f.col ∉ anc ∧ f.oe ≤ -45 ∧ f.head + 1 ≤ p.val)
    (hord : ∀ js, ordAt js → ∀ c, (x js c).fin ∧ |(x js c).val| ≤ (2:ℝ) ^ (56:ℤ))
    (vq : ℕ) (hvA : ∀ a ∈ anc, Cert.fld vq a % 32768 = 0) (hvF : ∀ f ∈ feats, Cert.fld vq f.col % 32768 = 0)
    (rows : List Cert.RowSpec) (u : UnitG) (hk : u.k < F) (cols : List Nat) (g : GSpec)
    (featsU : List FeatCol) (hsubU : ∀ f ∈ featsU, f ∈ feats) (hchk : unitChk rows anc featsU cols g u = true)
    (hwfin : ∀ c : Fin 2560, (Cert.bentry rows vq u.k c.val).fin)
    (js : Fin T) (hjs : js.val + u.head + 1 = p.val) (hjo : ordAt js)
    (P : ℕ) (hxP : ∀ c, x js c = Cert.rowE P 2560 c) (od : OwnData) (hown : ownChk P cols g u od = true)
    (hbrk : brkChk P od.R = true) :
    (K.lin (fun (j : Fin F) (c : Fin 2560) => Cert.bentry rows vq j.val c.val) (K.norm (fun _ => Cert.bv 16256) y1) p
      ⟨u.k, hk⟩).fin ∧
    (K.lin (fun (j : Fin F) (c : Fin 2560) => Cert.bentry rows vq j.val c.val) (K.norm (fun _ => Cert.bv 16256) y1) p
      ⟨u.k, hk⟩).val = 128 := by
  classical
  have heps0 : 0 < eps := by rw [heps]; norm_num
  obtain ⟨hzA, hzF, hzO, hzB⟩ := zmark hK heps hd x y1 p anc feats ordAt hin hanc hfeat hord
  set z := K.norm (fun _ => Cert.bv 16256) y1 with hzdef
  set w : Fin F → Fin 2560 → B16 := fun j c => Cert.bentry rows vq j.val c.val with hwdef
  obtain ⟨he1, he2, hblen, hterm, hanch, hfeatn, hsum128, hsize⟩ := ownChk_sound hown
  obtain ⟨hR1, hR2, hR0⟩ := brkChk_sound hbrk
  obtain ⟨r, hr, hperm, hnd, hlt, hancE, hlen, hfe, -, -⟩ := unitChk_sound hchk
  have hz0 : ∀ c : Fin 2560, Cert.fld vq c.val % 32768 ≠ 0 → (z p c).val = 0 := by
    intro c hc
    have hcA : c.val ∉ anc := fun h => hc (hvA _ h)
    have hcf : ∀ f ∈ feats, f.col ≠ c.val := fun f hf h => hc (h ▸ hvF f hf)
    exact (hzO c hcA hcf).2
  have hzA' : ∀ e ∈ u.anch, ext (fun c => (z p c).val) e.1 = 16 := by
    intro e he
    have hea := hancE e he
    have hlt' : e.1 < 2560 := by
      rw [hanc] at hea
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hea
      omega
    unfold ext
    rw [dif_pos hlt']
    exact (hzA ⟨e.1, hlt'⟩ hea).2
  have hcolF : ∀ q ∈ g.terms.zip u.feat, q.2.1 < 2560 := by
    intro q hq
    have h1 : q.2 ∈ u.feat := (List.of_mem_zip hq).2
    have h2 : q.2 ∈ r.rest := hperm.symm.subset (List.mem_append_right _ h1)
    exact hlt q.2 h2
  -- the scale bracket of the own row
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
  set hbF : ℕ → ℝ := fun s => if h : s < 2560 then (K.norm (fun _ => Cert.bv 16256) x js ⟨s, h⟩).val else 0 with hbFdef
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
      have hRpos : (0:ℝ) < ((od.R : ℤ) : ℝ) + 1 := by positivity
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
            have hp : (0:ℝ) < (2:ℝ) ^ (-133:ℤ) := by positivity
            have h40 : (0:ℝ) < 2 ^ 40 := by positivity
            have h7 : (2:ℝ) ^ 7 * ((((od.R : ℤ) : ℝ) + 1) / 2 ^ 40) ≤ |(fval (Cert.fld P (cols.getD q.1.idx 0)) : ℝ)| := by
              rw [show (2:ℝ) ^ 7 * ((((od.R : ℤ) : ℝ) + 1) / 2 ^ 40) = ((((od.R : ℤ) : ℝ) + 1) * 2 ^ 7) / 2 ^ 40 by ring,
                div_le_iff₀ h40]
              exact hn'
            calc (2:ℝ) ^ 7 * (2:ℝ) ^ (-133:ℤ) * ((((od.R : ℤ) : ℝ) + 1) / 2 ^ 40)
                = ((2:ℝ) ^ 7 * ((((od.R : ℤ) : ℝ) + 1) / 2 ^ 40)) * (2:ℝ) ^ (-133:ℤ) := by ring
              _ ≤ |(fval (Cert.fld P (cols.getD q.1.idx 0)) : ℝ)| * (2:ℝ) ^ (-133:ℤ) := mul_le_mul_of_nonneg_right h7 hp.le
    have hknown : (K.rms x js c).val = (Cert.bv q.2).val := by
      rcases hmarg with hmarg | hmarg
      · have hc : 2 * (65536 * max |(x js c).ival * 2 ^ 40 - (Cert.bv q.2).ival * (od.R : ℤ)|
            |(x js c).ival * 2 ^ 40 - (Cert.bv q.2).ival * ((od.R : ℤ) + 1)| + |(x js c).ival| * 2 ^ 40) <
            lgap (Cert.bv q.2) * (od.R : ℤ) * 65536 := by
          rw [hiv, ival_bv, lgap_bv]; exact hmarg
        exact rms_known3 hK x js c (by rw [Fintype.card_fin]; exact hd) (fun c => (hrow c).1) (fun c => (hrow c).2)
          (R := (od.R : ℤ)) (by exact_mod_cast hR0) hbr.1 hbr.2 (Cert.bv_fin hfinb) (by rw [ex_bv]; exact hexb) hc hnormal
      · obtain ⟨hm2, hfar⟩ := outerOk_sound hmarg
        have hc : 2 * (65536 * max |(x js c).ival * 2 ^ 40 - (Cert.bv q.2).ival * (od.R : ℤ)|
            |(x js c).ival * 2 ^ 40 - (Cert.bv q.2).ival * ((od.R : ℤ) + 1)| + |(x js c).ival| * 2 ^ 40) <
            2 ^ ((Cert.bv q.2).ex - 1) * (od.R : ℤ) * 65536 := by
          rw [hiv, ival_bv, ex_bv]; exact hm2
        have hf : (0 < (Cert.bv q.2).ival ∧ (Cert.bv q.2).ival * ((od.R : ℤ) + 1) * 65536 ≤ (x js c).ival * 2 ^ 40 * 65535) ∨
            ((Cert.bv q.2).ival < 0 ∧ (x js c).ival * 2 ^ 40 * 65535 ≤ (Cert.bv q.2).ival * ((od.R : ℤ) + 1) * 65536) := by
          rw [hiv, ival_bv]; exact hfar
        exact rms_known3_out hK x js c (by rw [Fintype.card_fin]; exact hd) (fun c => (hrow c).1) (fun c => (hrow c).2)
          (R := (od.R : ℤ)) (by exact_mod_cast hR0) hbr.1 hbr.2 (Cert.bv_fin hfinb) (by rw [ex_bv]; exact hexb) hc hf hnormal
    obtain ⟨hrf, hrv⟩ := rms_fin_small hK.toOk2 heps0 x js (by rw [Fintype.card_fin]; exact hd) (fun c => (hrow c).1)
      (fun c => (hrow c).2) c
    obtain ⟨-, hn⟩ := norm_one_val hK.toOk2 x js c hrf hrv
    rw [hbFdef]
    simp only [dif_pos hs]
    rw [hn, hknown]
  -- the products, column by column
  have hfeatv : ∀ q ∈ g.terms.zip u.feat, ∀ f ∈ featsU, f.col = q.2.1 → f.head = u.head → f.src = cols.getD q.1.idx 0 →
      ext (fun c => (z p c).val) q.2.1 = 16 * (2:ℝ) ^ f.oe * hbF (cols.getD q.1.idx 0) := by
    intro q hq f hf h1 h2 h3
    have hc := hcolF q hq
    have hjs' : js.val + f.head + 1 = p.val := by rw [h2]; exact hjs
    obtain ⟨hs, -, hyv, -⟩ := (hin.feat f (hsubU f hf) ⟨q.2.1, hc⟩ h1.symm js hjs').1 hjo
    obtain ⟨-, hz16⟩ := (hzF f (hsubU f hf) ⟨q.2.1, hc⟩ h1.symm js hjs').1 hjo
    unfold ext
    rw [dif_pos hc]
    show (z p ⟨q.2.1, hc⟩).val = _
    rw [hz16, hyv, ← h3, hbFdef]
    simp only [dif_pos hs]
    ring
  obtain ⟨hsum, habs⟩ := gate_sums hchk vq (fun c => (z p c).val) hz0 hzA' (fun xx => hbF (cols.getD xx.idx 0)) hfeatv
  -- every term's source column is below 2560
  have hsrc : ∀ xx ∈ g.terms, cols.getD xx.idx 0 < 2560 := by
    intro xx hxx
    obtain ⟨e, he⟩ := mem_zip_of_mem g.terms u.feat hlen xx hxx
    obtain ⟨f, hf, h1, h2, h3, -, -⟩ := hfe (xx, e) he
    have hc := hcolF (xx, e) he
    have hjs' : js.val + f.head + 1 = p.val := by rw [h2]; exact hjs
    obtain ⟨hs, -⟩ := (hin.feat f (hsubU f hf) ⟨e.1, hc⟩ h1.symm js hjs').1 hjo
    rw [h3] at hs
    exact hs
  -- the feature part of the sum, with the own entries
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
  have hS : ∑ c, (w ⟨u.k, hk⟩ c).val * (z p c).val = 128 := by
    have h0 : ∑ c, (w ⟨u.k, hk⟩ c).val * (z p c).val = ∑ c : Fin 2560, (Cert.bentry rows vq u.k c.val).val * (z p c).val := rfl
    have h128 : (16 * (u.anch.map fun a => fval (a.2 % 65536)).sum : ℤ) +
        ((g.terms.zip od.bits).map fun q => tw q.1 * fval (q.2 % 65536)).sum = 128 * 2 ^ 133 := by
      rw [add_comm]; exact hsum128
    have hc : ((128 * 2 ^ 133 : ℤ) : ℝ) * (2:ℝ) ^ (-133:ℤ) = 128 := by
      push_cast
      norm_num [zpow_neg]
    rw [h0, hsum, hasum, hfsum, ← add_mul, ← Int.cast_add, h128, hc]
  have hA : ∑ c, |(w ⟨u.k, hk⟩ c).val * (z p c).val| ≤ (2:ℝ) ^ (24:ℤ) * (2:ℝ) ^ od.e := by
    have : ∑ c, |(w ⟨u.k, hk⟩ c).val * (z p c).val| = ∑ c : Fin 2560, |(Cert.bentry rows vq u.k c.val).val * (z p c).val| := rfl
    have hsz : (16 * (u.anch.map fun a => |fval (a.2 % 65536)|).sum : ℤ) +
        ((g.terms.zip od.bits).map fun q => |tw q.1 * fval (q.2 % 65536)|).sum ≤ 2 ^ (157 + od.e).toNat := by
      rw [add_comm]; exact hsize
    rw [this, habs, haabs, hfabs, ← add_mul, ← Int.cast_add]
    have hs' : ((16 * (u.anch.map fun a => |fval (a.2 % 65536)|).sum +
        ((g.terms.zip od.bits).map fun q => |tw q.1 * fval (q.2 % 65536)|).sum : ℤ) : ℝ) ≤
        (2:ℝ) ^ ((157 + od.e).toNat : ℕ) := by exact_mod_cast hsz
    rw [pow_toNat _ (by omega)] at hs'
    have e24 : (2:ℝ) ^ (157 + od.e) * (2:ℝ) ^ (-133:ℤ) = (2:ℝ) ^ (24:ℤ) * (2:ℝ) ^ od.e := by
      rw [← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),
        show 157 + od.e + -133 = 24 + od.e by ring]
    calc _ ≤ (2:ℝ) ^ (157 + od.e) * (2:ℝ) ^ (-133:ℤ) := mul_le_mul_of_nonneg_right hs' (by positivity)
      _ = (2:ℝ) ^ (24:ℤ) * (2:ℝ) ^ od.e := e24
  have hR := hK.lin_exact24 w z p ⟨u.k, hk⟩ hsh (fun c => hwfin c) (fun c => (hzB c).1) od.e he1
    (fun c => by
      rcases col_cases hchk vq (fun c => (z p c).val) hz0 c with h0 | ⟨e, he, hec, hwe⟩
      · left; exact h0
      · right
        have hw : w ⟨u.k, hk⟩ c = Cert.bv e.2 := hwe
        rcases List.mem_append.mp he with ha | hf
        · refine ⟨by rw [hw]; exact nrm_bv e.2 (hanch e ha).2, ?_⟩
          have hea := hancE e ha
          have hz16 := (hzA c (by rw [← hec]; exact hea)).2
          unfold Nrm; right; rw [hz16]; norm_num [zpow_neg]
        · refine ⟨by rw [hw]; exact nrm_bv e.2 (hfeatn e hf), ?_⟩
          obtain ⟨xx, hxe⟩ := mem_zip_snd g.terms u.feat hlen e hf
          obtain ⟨f, hff, h1, h2, -, -, -⟩ := hfe (xx, e) hxe
          have hjs' : js.val + f.head + 1 = p.val := by rw [h2]; exact hjs
          have hce : c.val = f.col := by rw [← hec, h1]
          obtain ⟨-, -, -, hylo⟩ := (hin.feat f (hsubU f hff) c hce js hjs').1 hjo
          obtain ⟨-, hz16⟩ := (hzF f (hsubU f hff) c hce js hjs').1 hjo
          unfold Nrm; right
          rw [hz16, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 16)]
          have : (2:ℝ) ^ (-126:ℤ) ≤ 16 * (2:ℝ) ^ (-124:ℤ) := by norm_num [zpow_neg]
          linarith)
    (fun c => by
      rcases col_cases hchk vq (fun c => (z p c).val) hz0 c with h0 | ⟨e, he, hec, hwe⟩
      · exact ⟨0, by rw [h0]; simp⟩
      · have hw : w ⟨u.k, hk⟩ c = Cert.bv e.2 := hwe
        rcases List.mem_append.mp he with ha | hf
        · obtain ⟨kk, hkk⟩ := (hanch e ha).1
          refine ⟨kk, ?_⟩
          have hea := hancE e ha
          have hz16 := (hzA c (by rw [← hec]; exact hea)).2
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
          have hjs' : js.val + f.head + 1 = p.val := by rw [h2]; exact hjs
          have hce : c.val = f.col := by rw [← hec, h1]
          have hxx : xx ∈ g.terms := (List.of_mem_zip hxe).1
          obtain ⟨b, hb⟩ := mem_zip_of_mem g.terms od.bits hblen xx hxx
          obtain ⟨-, -, -, -, hdiv⟩ := hterm (xx, b) hb
          obtain ⟨kk, hkk⟩ := hdiv
          refine ⟨kk, ?_⟩
          have hzc : (z p c).val = 16 * (2:ℝ) ^ f.oe * hbF (cols.getD xx.idx 0) := by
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
            _ = (kk : ℝ) * (2:ℝ) ^ od.e := by rw [e2])
    hA
    (by
      have h24 : (2:ℝ) ^ (24:ℤ) * (2:ℝ) ^ od.e ≤ (2:ℝ) ^ (120:ℤ) := by
        rw [← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
        exact zpow_le_zpow_right₀ (by norm_num) (by omega)
      linarith)
  rw [hS] at hR
  refine ⟨hR.fin, ?_⟩
  have := hR.of_int 128 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [this]; norm_num

/-! ## Every gate unit of the read layer at a mark -/

/-- **every gate unit of the read layer at a mark** (the class units listed in `units`, and the constant unit 1304): its stored
gate is finite and either exactly 128 or at most -128, and it is 128 exactly when the unit fires: the constant unit, or a class unit
whose place holds an ordinary token equal to its class's token -/
theorem gate_all {K : Kernel} {eps base : ℝ} {Tmax Pmax F : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}
    (hK : K.Ok3 eps base 64 Tmax Pmax Ws Ns) (heps : eps = 1 / 1000000) (hd : Sz2 Ns 2560)
    (hsh : Sh2 Ws (Fin F) (Fin 2560))
    {T : ℕ} (x y1 : Fin T → Fin 2560 → B16) (p : Fin T) (anc : List Nat) (feats : List FeatCol) (ordAt : Fin T → Prop)
    (hin : MarkIn K x y1 p anc feats ordAt)
    (hanc : anc = [1, 3, 6, 8, 9, 10, 11, 13, 15, 17])
    (hfeat : ∀ f ∈ feats, f.col ∉ anc ∧ f.oe ≤ -45 ∧ f.head + 1 ≤ p.val)
    (hord : ∀ js, ordAt js → ∀ c, (x js c).fin ∧ |(x js c).val| ≤ (2:ℝ) ^ (56:ℤ))
    (vq : ℕ) (hvA : ∀ a ∈ anc, Cert.fld vq a % 32768 = 0) (hvF : ∀ f ∈ feats, Cert.fld vq f.col % 32768 = 0)
    (rows : List Cert.RowSpec)
    (units : List (UnitG × ℕ × ℕ)) (featsH : List (List FeatCol)) (colsOf : ℕ → List ℕ) (gOf : ℕ → ℕ → GSpec)
    (ownOf : UnitG → OwnData) (rowOf : ℕ → ℕ) (tokAt : Fin T → ℕ)
    (hsubH : ∀ h, ∀ f ∈ featsH.getD h [], f ∈ feats)
    (hchk : ∀ t ∈ units, unitChk rows anc (featsH.getD t.1.head []) (colsOf t.2.1) (gOf t.2.1 t.2.2) t.1 = true)
    (hown : ∀ t ∈ units, ownChk (rowOf (gOf t.2.1 t.2.2).tok) (colsOf t.2.1) (gOf t.2.1 t.2.2) t.1 (ownOf t.1) = true)
    (hbrk : ∀ t ∈ units, brkChk (rowOf (gOf t.2.1 t.2.2).tok) (ownOf t.1).R = true)
    (hkey : (units.map (·.1.k)).Nodup) (hcover : ∀ j < 1304, ∃ t ∈ units, t.1.k = j)
    (hhead : ∀ t ∈ units, t.1.head + 1 ≤ p.val)
    (r1304 : Cert.RowSpec) (hr1304 : rows.find? (fun r => r.i == 1304) = some r1304) (hrest1304 : r1304.rest = [(1, 16640)])
    (hwfin : ∀ j : Fin F, j.val < 1305 → ∀ c : Fin 2560, (Cert.bentry rows vq j.val c.val).fin)
    (hw : ∀ j : Fin F, j.val < 1305 → ∑ c : Fin 2560, |(Cert.bentry rows vq j.val c.val).val| ≤ (2:ℝ) ^ (83:ℤ))
    (hx : ∀ js, ordAt js → ∀ c, x js c = Cert.rowE (rowOf (tokAt js)) 2560 c)
    (hgok : ∀ js, ordAt js → ∀ t ∈ units, (gOf t.2.1 t.2.2).tok ≠ tokAt js →
      gsum (rowOf (tokAt js)) (colsOf t.2.1) (gOf t.2.1 t.2.2) / rho eps (Cert.rowE (rowOf (tokAt js)) 2560) ≤
        ((gOf t.2.1 t.2.2).bs : ℝ) / 2 ^ 40)
    (j : Fin F) (hj : j.val < 1305) :
    (K.lin (fun (j : Fin F) (c : Fin 2560) => Cert.bentry rows vq j.val c.val) (K.norm (fun _ => Cert.bv 16256) y1) p j).fin ∧
    ((K.lin (fun (j : Fin F) (c : Fin 2560) => Cert.bentry rows vq j.val c.val) (K.norm (fun _ => Cert.bv 16256) y1) p j).val =
        128 ∨
      (K.lin (fun (j : Fin F) (c : Fin 2560) => Cert.bentry rows vq j.val c.val) (K.norm (fun _ => Cert.bv 16256) y1) p j).val ≤
        -128) ∧
    ((K.lin (fun (j : Fin F) (c : Fin 2560) => Cert.bentry rows vq j.val c.val) (K.norm (fun _ => Cert.bv 16256) y1) p j).val =
        128 ↔
      (j.val = 1304 ∨ ∃ t ∈ units, t.1.k = j.val ∧ ∃ js : Fin T, js.val + t.1.head + 1 = p.val ∧ ordAt js ∧
        tokAt js = (gOf t.2.1 t.2.2).tok)) := by
  classical
  obtain ⟨hzA, hzF, hzO, hzB⟩ := zmark hK heps hd x y1 p anc feats ordAt hin hanc hfeat hord
  have hz0 : ∀ c : Fin 2560, Cert.fld vq c.val % 32768 ≠ 0 → (K.norm (fun _ => Cert.bv 16256) y1 p c).val = 0 := by
    intro c hc
    have hcA : c.val ∉ anc := fun h => hc (hvA _ h)
    have hcf : ∀ f ∈ feats, f.col ≠ c.val := fun f hf h => hc (h ▸ hvF f hf)
    exact (hzO c hcA hcf).2
  by_cases hj4 : j.val = 1304
  · -- the constant unit
    have h1 : (1:ℕ) ∈ anc := by rw [hanc]; simp
    have hz1 := (hzA ⟨1, by norm_num⟩ h1).2
    have hk : j.val < F := j.isLt
    obtain ⟨hf, hv⟩ := gate_const hK hsh (K.norm (fun _ => Cert.bv 16256) y1) p vq rows 1304 (by omega) r1304 hr1304 hrest1304
      (fun c => (hzB c).1) hz1 hz0 (fun c => by have := hwfin ⟨1304, by omega⟩ (by show 1304 < 1305; norm_num) c; exact this)
    have hjeq : (⟨1304, by omega⟩ : Fin F) = j := Fin.ext hj4.symm
    rw [hjeq] at hf hv
    exact ⟨hf, Or.inl hv, ⟨fun _ => Or.inl hj4, fun _ => hv⟩⟩
  · -- a class unit
    obtain ⟨t, ht, htk⟩ := hcover j.val (by omega)
    have hk : t.1.k < F := by rw [htk]; exact j.isLt
    have hjeq : (⟨t.1.k, hk⟩ : Fin F) = j := Fin.ext htk
    have hk5 : t.1.k < 1305 := by rw [htk]; exact hj
    have hp := hhead t ht
    let js : Fin T := ⟨p.val - (t.1.head + 1), by omega⟩
    have hjs : js.val + t.1.head + 1 = p.val := by simp only [js]; omega
    have hsubU : ∀ f ∈ featsH.getD t.1.head [], f ∈ feats := hsubH t.1.head
    -- the unit fires only through its own place
    have huniq : ∀ t' ∈ units, t'.1.k = j.val → t' = t := fun t' ht' hk' =>
      List.inj_on_of_nodup_map hkey ht' ht (by show t'.1.k = t.1.k; rw [hk', htk])
    have hjsu : ∀ js' : Fin T, js'.val + t.1.head + 1 = p.val → js' = js := fun js' h => Fin.ext (by simp only [js]; omega)
    by_cases hjo : ordAt js
    · by_cases htok : tokAt js = (gOf t.2.1 t.2.2).tok
      · -- the own token
        have hown' := hown t ht
        rw [← htok] at hown'
        have hbrk' := hbrk t ht
        rw [← htok] at hbrk'
        obtain ⟨hf, hv⟩ := gate_own hK heps hd hsh x y1 p anc feats ordAt hin hanc hfeat hord vq hvA hvF rows t.1 hk
          (colsOf t.2.1) (gOf t.2.1 t.2.2) (featsH.getD t.1.head []) hsubU (hchk t ht) (fun c => hwfin ⟨t.1.k, hk⟩ hk5 c) js hjs hjo
          (rowOf (tokAt js)) (hx js hjo) (ownOf t.1) hown' hbrk'
        rw [hjeq] at hf hv
        exact ⟨hf, Or.inl hv, ⟨fun _ => Or.inr ⟨t, ht, htk, js, hjs, hjo, htok⟩, fun _ => hv⟩⟩
      · -- another ordinary token
        obtain ⟨hf, hv⟩ := gate_mark_neg hK heps hd hsh x y1 p anc feats ordAt hin hanc hfeat hord vq hvA hvF rows t.1 hk
          (colsOf t.2.1) (gOf t.2.1 t.2.2) (featsH.getD t.1.head []) hsubU (hchk t ht) (fun c => hwfin ⟨t.1.k, hk⟩ hk5 c)
          (hw ⟨t.1.k, hk⟩ hk5) js hjs (Or.inl ⟨hjo, rowOf (tokAt js), hx js hjo, hgok js hjo t ht (fun h => htok h.symm)⟩)
        rw [hjeq] at hf hv
        refine ⟨hf, Or.inr hv, ⟨fun h => absurd h (by linarith), fun h => ?_⟩⟩
        rcases h with h | ⟨t', ht', hk', js', hjs', hjo', htok'⟩
        · exact absurd h hj4
        · have := huniq t' ht' hk'
          subst this
          have := hjsu js' hjs'
          subst this
          exact absurd htok' htok
    · -- a mark at the place
      obtain ⟨hf, hv⟩ := gate_mark_neg hK heps hd hsh x y1 p anc feats ordAt hin hanc hfeat hord vq hvA hvF rows t.1 hk
        (colsOf t.2.1) (gOf t.2.1 t.2.2) (featsH.getD t.1.head []) hsubU (hchk t ht) (fun c => hwfin ⟨t.1.k, hk⟩ hk5 c)
        (hw ⟨t.1.k, hk⟩ hk5) js hjs (Or.inr hjo)
      rw [hjeq] at hf hv
      refine ⟨hf, Or.inr hv, ⟨fun h => absurd h (by linarith), fun h => ?_⟩⟩
      rcases h with h | ⟨t', ht', hk', js', hjs', hjo', -⟩
      · exact absurd h hj4
      · have := huniq t' ht' hk'
        subst this
        have := hjsu js' hjs'
        subst this
        exact absurd hjo' hjo

end VC.TB
