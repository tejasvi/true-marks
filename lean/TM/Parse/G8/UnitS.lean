/-
TM.Parse.G8.UnitS: the gate of one name unit of a slot layer (layers 8 and 9 of the true-marks file) at a MARK.

The gate row of a name unit of slot s reads, besides the anchors and the features of its slot's head (as a class unit of the joint
paper's read layer), the first 31 selection columns of the slot, each with weight 2^19 (the flag entries, `flagE s`), and one more
anchor part, -32.  At a MARK the normed row is the hand-over `TM.Parse.NormInS`: 16 at the anchors, z_c 2^-10 at the code columns,
and 16 2^o hbar at the feature columns of head h, hbar the normalised entry of the row `selPlace z (h + base)` places before the
MARK (0 when that row is a MARK's).  So the exact gate sum is the joint paper's class-unit sum plus 512 (flag - 1):
* the own token at the selected place: exactly 128 when flag = 1, exactly -384 when flag = 0 (`ownChkS`: the joint paper's own
  check with the sum -384 instead of 128 and the flag part in the size);
* another ordinary token, or a MARK: at most -128 (the joint paper's gate_neg with the flag part in A0 and A1, `hdataChkS`).
`gate_unit_sel` is the statement for one unit; it uses the joint paper's lemmas (VC.TB, copied unchanged) and no new kernel rule.
-/
import TM.Parse.G1.Unit

open scoped BigOperators
open B16 NetSem NetSem2

namespace TM.Parse.G8

open VC.TB TM.Parse.G1

/-! ## Flags and the selected place -/

theorem sum_nonneg01 (z : ℕ → ℤ) : ∀ L : List ℕ, (∀ c ∈ L, z c = 0 ∨ z c = 1) → 0 ≤ (L.map z).sum
  | [], _ => by simp
  | c :: L, h => by
    simp only [List.map_cons, List.sum_cons]
    have h1 := h c List.mem_cons_self
    have h2 := sum_nonneg01 z L (fun d hd => h d (List.mem_cons_of_mem _ hd))
    rcases h1 with h1 | h1 <;> rw [h1] <;> omega

theorem sum_abs01 (z : ℕ → ℤ) : ∀ L : List ℕ, (∀ c ∈ L, z c = 0 ∨ z c = 1) →
    (L.map fun c => |(512 : ℝ) * (z c : ℝ)|).sum = 512 * (((L.map z).sum : ℤ) : ℝ)
  | [], _ => by simp
  | c :: L, h => by
    simp only [List.map_cons, List.sum_cons, Int.cast_add]
    have h1 := h c List.mem_cons_self
    rw [sum_abs01 z L (fun d hd => h d (List.mem_cons_of_mem _ hd))]
    rcases h1 with h1 | h1 <;> rw [h1] <;> norm_num <;> ring

theorem sum_mul512 (z : ℕ → ℤ) : ∀ L : List ℕ, (L.map fun c => (512 : ℝ) * (z c : ℝ)).sum = 512 * (((L.map z).sum : ℤ) : ℝ)
  | [] => by simp
  | c :: L => by
    simp only [List.map_cons, List.sum_cons, Int.cast_add]
    rw [sum_mul512 z L]
    ring

/-- the flag of a slot whose selection codes are one-hot is 0 or 1 -/
theorem flag01 (z : ℕ → ℤ) (s : ℕ) (h01 : ∀ c ∈ selCols.getD s [], z c = 0 ∨ z c = 1)
    (hsum : ((selCols.getD s []).map z).sum = 1) : flag z s = 0 ∨ flag z s = 1 := by
  unfold flag
  have hsplit : ((selCols.getD s []).map z).sum =
      (((selCols.getD s []).take 31).map z).sum + (((selCols.getD s []).drop 31).map z).sum := by
    rw [← List.sum_append, ← List.map_append, List.take_append_drop]
  have h1 := sum_nonneg01 z ((selCols.getD s []).take 31) (fun c hc => h01 c (List.mem_of_mem_take hc))
  have h2 := sum_nonneg01 z ((selCols.getD s []).drop 31) (fun c hc => h01 c (List.mem_of_mem_drop hc))
  omega

/-- the selected place is at most 32 when the slot has at most 32 selection columns -/
theorem selPlace_le (z : ℕ → ℤ) (s : ℕ) (hlen : (selCols.getD s []).length ≤ 32) : selPlace z s ≤ 32 := by
  unfold selPlace
  cases h : (selCols.getD s []).findIdx? (fun c => z c == 1) with
  | none => simp
  | some i =>
    have := (List.findIdx?_eq_some_iff_findIdx_eq.mp h).1
    simp only [Option.map_some, Option.getD_some]
    omega

/-! ## Small bounds -/

/-- an ordinary row's stored normalised entry is at most 2600 in size (norm_ones_err and q_le) -/
theorem norm_le_2600 {K : Kernel} {eps : ℝ} {m0 Tmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}
    (hK : K.Ok2 eps m0 Tmax Ws Ns) (he : 0 < eps) {I : Type} (x : I → Fin 2560 → B16) (i : I) (hsz : Sz2 Ns 2560)
    (hfin : ∀ c, (x i c).fin) (hbig : ∀ c, |(x i c).val| ≤ (2:ℝ) ^ (56:ℤ)) (c : Fin 2560) :
    |(K.norm (fun _ => Cert.bv 16256) x i c).val| ≤ 2600 := by
  have hsz' : Sz2 Ns (Fintype.card (Fin 2560)) := by rw [Fintype.card_fin]; exact hsz
  obtain ⟨-, herr⟩ := norm_ones_err hK he x i hsz' hfin hbig c
  have hq := q_le eps he (x i) c
  rw [Fintype.card_fin] at hq
  have e7 : (2:ℝ) ^ (-7:ℤ) = 1 / 128 := by norm_num [zpow_neg]
  have e134 : (2:ℝ) ^ (-134:ℤ) ≤ 1 := by norm_num [zpow_neg]
  rw [e7] at herr
  have h1 := abs_sub_abs_le_abs_sub (K.norm (fun _ => Cert.bv 16256) x i c).val ((x i c).val / rho eps (x i))
  have hq' : |(x i c).val / rho eps (x i)| ≤ 2561 := by push_cast at hq; linarith
  linarith

/-- a feature value 16 2^o v with o <= -45 and |v| <= 2600 is at most 16 in size -/
theorem feat_small (o : ℤ) (ho : o ≤ -45) (v : ℝ) (hv : |v| ≤ 2600) : |16 * (2:ℝ) ^ o * v| ≤ 16 := by
  have h2 : (2:ℝ) ^ o ≤ (2:ℝ) ^ (-45:ℤ) := zpow_le_zpow_right₀ (by norm_num) ho
  have h2p : (0:ℝ) < (2:ℝ) ^ o := by positivity
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 16), abs_of_pos h2p]
  calc 16 * (2:ℝ) ^ o * |v| ≤ 16 * (2:ℝ) ^ (-45:ℤ) * 2600 := by gcongr
    _ ≤ 16 := by norm_num [zpow_neg]

/-- the size of the exact sum of a name unit's own token: (A + F) 2^-133 + 512 flag <= 2^24 2^e -/
theorem own_size (A F : ℤ) (e : ℤ) (he : -126 ≤ e) (fl : ℝ) (hfl : fl ≤ 1)
    (h : A + F + 512 * 2 ^ 133 ≤ 2 ^ (157 + e).toNat) :
    ((A : ℤ) : ℝ) * (2:ℝ) ^ (-133:ℤ) + 512 * fl + ((F : ℤ) : ℝ) * (2:ℝ) ^ (-133:ℤ) ≤ (2:ℝ) ^ (24:ℤ) * (2:ℝ) ^ e := by
  have hr : ((A : ℤ) : ℝ) + (F : ℝ) + 512 * 2 ^ 133 ≤ (2:ℝ) ^ ((157 + e).toNat : ℕ) := by exact_mod_cast h
  rw [pow_toNat _ (by omega)] at hr
  have hp : (0:ℝ) < (2:ℝ) ^ (-133:ℤ) := by positivity
  have hm := mul_le_mul_of_nonneg_right hr hp.le
  have e1 : ((A : ℝ) + (F : ℝ) + 512 * 2 ^ 133) * (2:ℝ) ^ (-133:ℤ) =
      (A : ℝ) * (2:ℝ) ^ (-133:ℤ) + (F : ℝ) * (2:ℝ) ^ (-133:ℤ) + 512 := by
    rw [add_mul, add_mul]
    congr 1
    norm_num [zpow_neg]
  have e24 : (2:ℝ) ^ (157 + e) * (2:ℝ) ^ (-133:ℤ) = (2:ℝ) ^ (24:ℤ) * (2:ℝ) ^ e := by
    rw [← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), show 157 + e + -133 = 24 + e by ring]
  rw [e1, e24] at hm
  linarith

/-- a flag value (0 or 1) is at most 1 -/
theorem flag_le1 (fv : ℤ) (h : fv = 0 ∨ fv = 1) : ((fv : ℤ) : ℝ) ≤ 1 := by
  rcases h with h | h
  · rw [h]; norm_num
  · rw [h]; norm_num

/-! ## A MARK at the selected place -/

/-- in a feature list with distinct sources, the feature of a source is found by its source -/
theorem find_src {fs : List FeatCol} (hnd : (fs.map (·.src)).Nodup) {f : FeatCol} (hf : f ∈ fs) :
    fs.find? (fun f' => f'.src == f.src) = some f := by
  induction fs with
  | nil => simp at hf
  | cons a as ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hf with rfl | h
    · simp [List.find?_cons]
    · have hne : a.src ≠ f.src := fun he => hnd.1 (he ▸ List.mem_map_of_mem h)
      rw [List.find?_cons_of_neg (by simpa using hne)]
      exact ih hnd.2 h

/-- the per-class check for a MARK at the selected place: (1 + κ) Σ |Lam| / 4 <= Bs / 2^40, in whole numbers -/
def markChk (g : GSpec) : Bool := Nat.ble (33153 * (g.terms.map fun x => x.jabs * 2 ^ x.sh).sum * 2 ^ 40) (131072 * g.bs)

theorem sum_abs_tw : ∀ L : List GTerm, (L.map fun x => |(tw x : ℝ)|).sum = (((L.map fun x => x.jabs * 2 ^ x.sh).sum : ℕ) : ℝ)
  | [] => by simp
  | x :: xs => by
    simp only [List.map_cons, List.sum_cons]
    rw [sum_abs_tw xs]
    unfold tw
    push_cast
    split_ifs <;> simp [abs_mul, abs_neg]

theorem sum_div4 : ∀ L : List GTerm, (L.map fun x => |(tw x : ℝ)| / 4).sum = (L.map fun x => |(tw x : ℝ)|).sum / 4
  | [] => by simp
  | x :: xs => by
    simp only [List.map_cons, List.sum_cons]
    rw [sum_div4 xs]
    ring

theorem mark_row (g : GSpec) (h : markChk g = true) (q : GTerm → ℝ) (hq : ∀ x ∈ g.terms, |q x| ≤ 1 / 4) :
    (g.terms.map fun x => (tw x : ℝ) * q x).sum + 385 / 32768 * (g.terms.map fun x => |(tw x : ℝ) * q x|).sum ≤
      (g.bs : ℝ) / 2 ^ 40 := by
  have h1 : (g.terms.map fun x => (tw x : ℝ) * q x).sum ≤ (g.terms.map fun x => |(tw x : ℝ)| / 4).sum := by
    apply List.sum_le_sum
    intro x hx
    have hqx := hq x hx
    calc (tw x : ℝ) * q x ≤ |(tw x : ℝ) * q x| := le_abs_self _
      _ = |(tw x : ℝ)| * |q x| := abs_mul _ _
      _ ≤ |(tw x : ℝ)| * (1 / 4) := mul_le_mul_of_nonneg_left hqx (abs_nonneg _)
      _ = |(tw x : ℝ)| / 4 := by ring
  have h2 : (g.terms.map fun x => |(tw x : ℝ) * q x|).sum ≤ (g.terms.map fun x => |(tw x : ℝ)| / 4).sum := by
    apply List.sum_le_sum
    intro x hx
    have hqx := hq x hx
    rw [abs_mul]
    calc |(tw x : ℝ)| * |q x| ≤ |(tw x : ℝ)| * (1 / 4) := mul_le_mul_of_nonneg_left hqx (abs_nonneg _)
      _ = |(tw x : ℝ)| / 4 := by ring
  have e4 : (g.terms.map fun x => |(tw x : ℝ)| / 4).sum = (g.terms.map fun x => |(tw x : ℝ)|).sum / 4 := sum_div4 g.terms
  rw [e4, sum_abs_tw] at h1 h2
  unfold markChk at h
  rw [Nat.ble_eq] at h
  have hr : (33153 : ℝ) * (((g.terms.map fun x => x.jabs * 2 ^ x.sh).sum : ℕ) : ℝ) * 2 ^ 40 ≤ 131072 * (g.bs : ℝ) := by
    exact_mod_cast h
  have h40 : (0:ℝ) < 2 ^ 40 := by positivity
  rw [le_div_iff₀ h40]
  nlinarith [h1, h2]

/-! ## The checks -/

/-- the flag entries of slot s: its first 31 selection columns, each with 2^19 (bits 18688) -/
def flagE (s : Nat) : List (Nat × Nat) := ((selCols.getD s []).take 31).map fun c => (c, 18688)

theorem val_flagbits : (Cert.bv 18688).val = 2 ^ 19 := by
  have h : fval (18688 % 65536) = 2 ^ 152 := by decide
  rw [val_bv, h]
  norm_num [zpow_neg]

theorem nrm_flagbits : nrmB 18688 = true := by decide

/-- the class data at the anchors with the flag part: A0 + 512 + (A1 + 512) / 256 + Bs / 2^40 <= -128 - 2^-40, in whole numbers -/
def hdataChkS (g : GSpec) (anch : List (ℕ × ℕ)) : Bool :=
  Nat.ble (257 * (anch.map fun e => if (e.2 % 65536) / 32768 = 1 then 0 else Cert.magOf (e.2 % 65536)).sum +
      (g.bs + 1) * 2 ^ 97 + 2 ^ 144 + 514 * 2 ^ 137)
    (255 * (anch.map fun e => if (e.2 % 65536) / 32768 = 1 then Cert.magOf (e.2 % 65536) else 0).sum)

theorem hdataS_sound (g : GSpec) (anch : List (ℕ × ℕ)) (h : hdataChkS g anch = true) :
    (anch.map fun e => (Cert.bv e.2).val * 16).sum + 514 + (anch.map fun e => |(Cert.bv e.2).val * 16|).sum / 256 +
      (g.bs : ℝ) / 2 ^ 40 ≤ -128 - 1 / 2 ^ 40 := by
  obtain ⟨h1, h2⟩ := anch_sums anch
  rw [h1, h2]
  unfold hdataChkS at h
  rw [Nat.ble_eq] at h
  set pos := (anch.map fun e => if (e.2 % 65536) / 32768 = 1 then 0 else Cert.magOf (e.2 % 65536)).sum
  set neg := (anch.map fun e => if (e.2 % 65536) / 32768 = 1 then Cert.magOf (e.2 % 65536) else 0).sum
  have hR : (257 * (pos : ℝ) + ((g.bs : ℝ) + 1) * 2 ^ 97 + 2 ^ 144 + 514 * 2 ^ 137) ≤ 255 * (neg : ℝ) := by exact_mod_cast h
  have e133 : (2:ℝ) ^ (-133:ℤ) = 1 / 2 ^ 133 := by norm_num [zpow_neg]
  rw [e133]
  have h137 : (0:ℝ) < 2 ^ 137 := by positivity
  rw [← sub_nonneg]
  have key : (-128 - 1 / 2 ^ 40) - (((pos : ℝ) - neg) * (16 * (1 / 2 ^ 133)) + 514 +
      ((pos : ℝ) + neg) * (16 * (1 / 2 ^ 133)) / 256 + (g.bs : ℝ) / 2 ^ 40) =
      (255 * (neg : ℝ) - (257 * (pos : ℝ) + ((g.bs : ℝ) + 1) * 2 ^ 97 + 2 ^ 144 + 514 * 2 ^ 137)) / 2 ^ 137 := by
    field_simp
    ring
  rw [key]
  exact div_nonneg (by linarith) h137.le

/-- **the check of a name unit against the gate matrix**: the joint paper's unitChk with the flag entries fl among the row's listed
entries (fl = flagE s: 2^19 at the slot's first 31 selection columns; that these are no anchors and no feature columns is
checked once per slot), the feature entries not subnormal, and hdataChkS for the class data -/
def unitChkS (rows : List Cert.RowSpec) (anc : List Nat) (feats : List FeatCol) (cols : List Nat) (g : GSpec) (u : UnitG)
    (fl : List (Nat × Nat)) : Bool :=
  match rows.find? (fun r => r.i == u.k) with
  | none => false
  | some r =>
    r.rest.isPerm (u.anch ++ u.feat ++ fl) && decide ((r.rest.map (·.1)).Nodup) && r.rest.all (fun e => decide (e.1 < 2560)) &&
    u.anch.all (fun e => anc.contains e.1) && u.feat.length == g.terms.length &&
    (g.terms.zip u.feat).all (fun q => feats.any fun f => f.col == q.2.1 && f.head == u.head && f.src == cols.getD q.1.idx 0 &&
      decide (f.oe ≤ 129) && termBits f.oe q.1 q.2.2) &&
    u.feat.all (fun f => nrmB f.2) &&
    hdataChkS g u.anch && htwChk g

theorem unitChkS_sound {rows : List Cert.RowSpec} {anc : List Nat} {feats : List FeatCol} {cols : List Nat} {g : GSpec}
    {u : UnitG} {fl : List (Nat × Nat)} (h : unitChkS rows anc feats cols g u fl = true) :
    ∃ r, rows.find? (fun r => r.i == u.k) = some r ∧ r.rest.Perm (u.anch ++ u.feat ++ fl) ∧ (r.rest.map (·.1)).Nodup ∧
      (∀ e ∈ r.rest, e.1 < 2560) ∧ (∀ e ∈ u.anch, e.1 ∈ anc) ∧ u.feat.length = g.terms.length ∧
      (∀ q ∈ g.terms.zip u.feat, ∃ f ∈ feats, f.col = q.2.1 ∧ f.head = u.head ∧ f.src = cols.getD q.1.idx 0 ∧ f.oe ≤ 129 ∧
        termBits f.oe q.1 q.2.2 = true) ∧
      (∀ f ∈ u.feat, nrmB f.2 = true) ∧
      hdataChkS g u.anch = true ∧ htwChk g = true := by
  unfold unitChkS at h
  cases hf : rows.find? (fun r => r.i == u.k) with
  | none => rw [hf] at h; exact absurd h (by simp)
  | some r =>
    rw [hf] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true, beq_iff_eq, List.contains_iff_mem,
      List.isPerm_iff] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hp, hnd⟩, hlt⟩, hanc⟩, hlen⟩, hfe⟩, hfl⟩, hd⟩, ht⟩ := h
    refine ⟨r, rfl, hp, hnd, hlt, fun e he => ?_, hlen, fun q hq => ?_, hfl, hd, ht⟩
    · have := hanc e he
      simpa using this
    · obtain ⟨f, hf, h1⟩ := hfe q hq
      exact ⟨f, hf, by simpa [and_assoc] using h1⟩

/-- **the own check of a name unit** (row P of 2560 entries, bracket od.R checked by brkChk): the joint paper's ownChk with the exact
sum -384 (so that the gate is 128 exactly when the flag is 1) and the flag part (512) in the size bound -/
def ownChkS (P : Nat) (cols : List Nat) (g : GSpec) (anch : List (Nat × Nat)) (od : OwnData) : Bool :=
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
  anch.all (fun a => decide ((2:ℤ) ^ (129 + od.e).toNat ∣ fval (a.2 % 65536)) && nrmB a.2) &&
  decide (((g.terms.zip od.bits).map fun q => tw q.1 * fval (q.2 % 65536)).sum +
    16 * (anch.map fun a => fval (a.2 % 65536)).sum = -384 * 2 ^ 133) &&
  decide (((g.terms.zip od.bits).map fun q => |tw q.1 * fval (q.2 % 65536)|).sum +
    16 * (anch.map fun a => |fval (a.2 % 65536)|).sum + 512 * 2 ^ 133 ≤ 2 ^ (157 + od.e).toNat)

theorem ownChkS_sound {P : Nat} {cols : List Nat} {g : GSpec} {anch : List (Nat × Nat)} {od : OwnData}
    (h : ownChkS P cols g anch od = true) :
    -126 ≤ od.e ∧ od.e ≤ 0 ∧ od.bits.length = g.terms.length ∧
    (∀ q ∈ g.terms.zip od.bits, Cert.finB q.2 = true ∧ 2 ≤ (q.2 % 65536) / 128 % 256 ∧
      (2 * (65536 * max |fval (Cert.fld P (cols.getD q.1.idx 0)) * 2 ^ 40 - fval (q.2 % 65536) * (od.R : ℤ)|
        |fval (Cert.fld P (cols.getD q.1.idx 0)) * 2 ^ 40 - fval (q.2 % 65536) * ((od.R : ℤ) + 1)| +
        |fval (Cert.fld P (cols.getD q.1.idx 0))| * 2 ^ 40) < lgapN q.2 * (od.R : ℤ) * 65536 ∨
        outerOk (fval (Cert.fld P (cols.getD q.1.idx 0))) (fval (q.2 % 65536)) ((q.2 % 65536) / 128 % 256) (od.R : ℤ) = true) ∧
      ((od.R : ℤ) + 1) * 2 ^ 7 ≤ |fval (Cert.fld P (cols.getD q.1.idx 0))| * 2 ^ 40 ∧
      (2:ℤ) ^ (133 + od.e).toNat ∣ tw q.1 * fval (q.2 % 65536)) ∧
    (∀ a ∈ anch, (2:ℤ) ^ (129 + od.e).toNat ∣ fval (a.2 % 65536) ∧ nrmB a.2 = true) ∧
    ((g.terms.zip od.bits).map fun q => tw q.1 * fval (q.2 % 65536)).sum +
      16 * (anch.map fun a => fval (a.2 % 65536)).sum = -384 * 2 ^ 133 ∧
    ((g.terms.zip od.bits).map fun q => |tw q.1 * fval (q.2 % 65536)|).sum +
      16 * (anch.map fun a => |fval (a.2 % 65536)|).sum + 512 * 2 ^ 133 ≤ 2 ^ (157 + od.e).toNat := by
  unfold ownChkS at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, and_assoc] at h
  obtain ⟨h4, h5, h6, h7, h8, h10, h11⟩ := h
  refine ⟨h4, h5, h6, fun q hq => ?_, fun a ha => ?_, h10, h11⟩
  · have := h7 q hq
    simpa [and_assoc] using this
  · have := h8 a ha
    simpa [and_assoc] using this

/-- the flag entries of a slot: bits 18688 at its first 31 selection columns -/
theorem flagE_mem {s : ℕ} {e : ℕ × ℕ} (h : e ∈ flagE s) : e.2 = 18688 ∧ e.1 ∈ (selCols.getD s []).take 31 := by
  unfold flagE at h
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
  exact ⟨rfl, hc⟩

/-! ## The gate sum with the flag entries -/

theorem gate_sums_S {rows : List Cert.RowSpec} {anc : List Nat} {feats : List FeatCol} {cols : List Nat} {g : GSpec}
    {u : UnitG} {fl : List (ℕ × ℕ)} (hchk : unitChkS rows anc feats cols g u fl = true) (vq : ℕ) (yv : Fin 2560 → ℝ)
    (hz0 : ∀ c : Fin 2560, Cert.fld vq c.val % 32768 ≠ 0 → yv c = 0)
    (hzA : ∀ e ∈ u.anch, ext yv e.1 = 16) (hb : GTerm → ℝ)
    (hzF : ∀ q ∈ g.terms.zip u.feat, ∀ f ∈ feats, f.col = q.2.1 → f.head = u.head → f.src = cols.getD q.1.idx 0 →
      ext yv q.2.1 = 16 * (2:ℝ) ^ f.oe * hb q.1) (φ : ℝ → ℝ) (hφ : φ 0 = 0) :
    ∑ c : Fin 2560, φ ((Cert.bentry rows vq u.k c.val).val * yv c) =
        (u.anch.map fun e => φ ((Cert.bv e.2).val * 16)).sum + (g.terms.map fun x => φ ((tw x : ℝ) * hb x)).sum +
        (fl.map fun e => φ ((Cert.bv e.2).val * ext yv e.1)).sum := by
  obtain ⟨r, hr, hperm, hnd, hlt, -, hlen, hfe, -, -, -⟩ := unitChkS_sound hchk
  have hfeat_prod : ∀ q ∈ g.terms.zip u.feat, (Cert.bv q.2.2).val * ext yv q.2.1 = (tw q.1 : ℝ) * hb q.1 := by
    intro q hq
    obtain ⟨f, hf, h1, h2, h3, h4, h5⟩ := hfe q hq
    rw [hzF q hq f hf h1 h2 h3]
    have := termBits_sound f.oe q.1 q.2.2 h4 h5
    rw [← this]
    ring
  have hA : (u.anch.map fun e => φ ((Cert.bv e.2).val * ext yv e.1)) = (u.anch.map fun e => φ ((Cert.bv e.2).val * 16)) := by
    apply List.map_congr_left
    intro e he
    rw [hzA e he]
  have hfz : ∀ q ∈ g.terms.zip u.feat, (fun e : ℕ × ℕ => φ ((Cert.bv e.2).val * ext yv e.1)) q.2 =
      (fun xx : GTerm => φ ((tw xx : ℝ) * hb xx)) q.1 := by
    intro q hq
    show φ ((Cert.bv q.2.2).val * ext yv q.2.1) = φ ((tw q.1 : ℝ) * hb q.1)
    rw [hfeat_prod q hq]
  have hF : (u.feat.map fun e : ℕ × ℕ => φ ((Cert.bv e.2).val * ext yv e.1)).sum =
      (g.terms.map fun xx : GTerm => φ ((tw xx : ℝ) * hb xx)).sum :=
    sum_zip (α := GTerm) (β := ℕ × ℕ) (fun e : ℕ × ℕ => φ ((Cert.bv e.2).val * ext yv e.1))
      (fun xx : GTerm => φ ((tw xx : ℝ) * hb xx)) g.terms u.feat hlen hfz
  have hP : (r.rest.map fun e : ℕ × ℕ => φ ((Cert.bv e.2).val * ext yv e.1)).sum =
      ((u.anch ++ u.feat ++ fl).map fun e : ℕ × ℕ => φ ((Cert.bv e.2).val * ext yv e.1)).sum :=
    (hperm.map (fun e : ℕ × ℕ => φ ((Cert.bv e.2).val * ext yv e.1))).sum_eq
  rw [sum_bentry_phi φ hφ rows vq u.k r hr yv hz0, sum_restAt_phi φ hφ yv r.rest hnd hlt, hP, List.map_append,
    List.map_append, List.sum_append, List.sum_append, hA, hF]

/-- the flag entries of slot s read at a row with z_c 2^-10 at its selection columns: 512 z_c each -/
theorem flag_map (yv : Fin 2560 → ℝ) (z : ℕ → ℤ) (s : ℕ) (φ : ℝ → ℝ)
    (hS : ∀ e ∈ flagE s, ext yv e.1 = (z e.1 : ℝ) * (2:ℝ) ^ (-10:ℤ)) :
    ((flagE s).map fun e => φ ((Cert.bv e.2).val * ext yv e.1)) =
      ((selCols.getD s []).take 31).map fun c => φ (512 * (z c : ℝ)) := by
  unfold flagE
  rw [List.map_map]
  apply List.map_congr_left
  intro c hc
  simp only [Function.comp]
  rw [hS (c, 18688) (List.mem_map.mpr ⟨c, hc, rfl⟩), val_flagbits]
  congr 1
  rw [show (2:ℝ) ^ 19 * ((z c : ℝ) * (2:ℝ) ^ (-10:ℤ)) = (z c : ℝ) * ((2:ℝ) ^ 19 * (2:ℝ) ^ (-10:ℤ)) by ring]
  rw [show (2:ℝ) ^ 19 * (2:ℝ) ^ (-10:ℤ) = 512 by norm_num [zpow_neg]]
  ring

end TM.Parse.G8
