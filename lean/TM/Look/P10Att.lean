/-
TM.Look.P10Att: the head of layer 10 (head 0 of group 0, the distance-1 copy head) at a MARK, YES or GIVEN row p.
* every key of group 0 at a position j <= p is exactly -1 (TM.Look.P10K): at a MARK's row after the parse (normalised 16 at
  column 1, 0 on the support of v40), at YES and GIVEN (PYES: 9/8 at column 1, TM.Look.P10Y), and at every other row (the host
  fact v40 with the margin K40);
* the query of head 0 at p has the bits R1.H4B.H0.qy (TM.Look.P10Q);
* so the joint paper's design-(A) reading head (R1.HeadG4A.head4Ag) with the verified compiler's distance-1 profile
  certificate (R1.H4B.H0.nums) returns at p exactly the value of p - 1 in every dimension whose value is normal or 0
  (`head0_pick`);
* the value rows of group 0 copy column 17, DF, DB and DV (dimension k reads column srcL[k], weight 1): the value of a
  position is its normalised entry there, exactly, when that entry is 0 or of exponent field at least 8 (`val_one`);
* every head output of the layer is finite (`heads_bd`, from NetSem2.Quiet2.attn_quiet2).
-/
import TM.Look.P10Y
import TM.Look.P10Q
import TM.Look.P10K
import TM.Look.P10Chk
import R1.HeadG4A
import TM.Parse.Norm16

set_option maxRecDepth 100000

open scoped BigOperators
open B16 NetSem NetSem2 TM.System1

namespace TM.Look.P10A

open Cert NetSem2.M3 TM.Look.P10C Models.Qwen3_4B

variable {K : Kernel} {eps base : ℝ} {m0 Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}

/-! ## 1. Sizes and exponents -/

/-- a bf16 number of size at least 2^(k - 127) has exponent field at least k (k >= 2) -/
theorem ex_ge (b : B16) (k : ℕ) (hk : 2 ≤ k) (h : (2:ℝ) ^ ((k:ℤ) - 127) ≤ |b.val|) : k ≤ b.ex := by
  by_contra hlt
  push_neg at hlt
  have hfr := b.fr_lt
  have hmagN : b.mag ≤ 255 * 2 ^ (k - 2) := by
    unfold B16.mag
    split_ifs with h0
    · rw [h0]
      have h1 : 1 ≤ 2 ^ (k - 2) := Nat.one_le_two_pow
      simp only [Nat.zero_sub, pow_zero, mul_one]
      omega
    · have e2 : 2 ^ (b.ex - 1) ≤ 2 ^ (k - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact Nat.mul_le_mul (by omega) e2
  have hmag : (b.mag : ℝ) ≤ 255 * 2 ^ (k - 2) := by exact_mod_cast hmagN
  have hv : |b.val| = (b.mag : ℝ) * (2:ℝ) ^ (-133:ℤ) := by
    unfold B16.val; rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < (2:ℝ) ^ (-133:ℤ))]
    rw [show |(b.ival : ℝ)| = ((b.mag : ℤ) : ℝ) by rw [← B16.abs_ival]; push_cast; rfl]; push_cast; rfl
  rw [hv] at h
  have h3 : (b.mag : ℝ) * (2:ℝ) ^ (-133:ℤ) ≤ 255 * 2 ^ (k - 2) * (2:ℝ) ^ (-133:ℤ) :=
    mul_le_mul_of_nonneg_right hmag (by positivity)
  have e : (2:ℝ) ^ ((k:ℤ) - 127) = 2 ^ (k - 2) * (2:ℝ) ^ (-125:ℤ) := by
    rw [show ((k:ℤ) - 127) = ((k - 2 : ℕ) : ℤ) + (-125) by push_cast [Nat.cast_sub hk]; ring, zpow_add₀ two_ne_zero,
      zpow_natCast]
  have e2 : (2:ℝ) ^ (-125:ℤ) = 256 * (2:ℝ) ^ (-133:ℤ) := by norm_num [zpow_neg]
  rw [e, e2] at h
  have hp : (0:ℝ) < 2 ^ (k - 2) * (2:ℝ) ^ (-133:ℤ) := by positivity
  nlinarith

/-- a bf16 number below 2 in size has exponent field at most 127 -/
theorem ex_le127 (b : B16) (h : |b.val| < 2) : b.ex ≤ 127 := by
  by_contra hlt
  push_neg at hlt
  have hv : |b.val| = (b.mag : ℝ) * (2:ℝ) ^ (-133:ℤ) := by
    unfold B16.val; rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < (2:ℝ) ^ (-133:ℤ))]
    rw [show |(b.ival : ℝ)| = ((b.mag : ℤ) : ℝ) by rw [← B16.abs_ival]; push_cast; rfl]; push_cast; rfl
  have hmag : (2:ℝ) ^ 134 ≤ b.mag := by
    unfold B16.mag
    rw [if_neg (by omega)]
    have e1 : (128 : ℝ) ≤ ((128 + b.fr : ℕ) : ℝ) := by exact_mod_cast (by omega : 128 ≤ 128 + b.fr)
    have e2 : (2:ℝ) ^ 127 ≤ 2 ^ (b.ex - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    push_cast
    calc (2:ℝ) ^ 134 = 128 * 2 ^ 127 := by norm_num
      _ ≤ ((128 : ℝ) + b.fr) * 2 ^ (b.ex - 1) := mul_le_mul (by exact_mod_cast e1) e2 (by positivity) (by positivity)
  rw [hv] at h
  have : (2:ℝ) ^ 134 * (2:ℝ) ^ (-133:ℤ) = 2 := by rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]; norm_num
  nlinarith [show (0:ℝ) < (2:ℝ) ^ (-133:ℤ) by positivity]

/-- an entry of a row of width 2560 is at most 50.6 times the row's scale -/
theorem xrho_le (heps : 0 < eps) (x : Fin 2560 → B16) (c : Fin 2560) : |(x c).val / rho eps x| ≤ 506 / 10 := by
  have hr := rho_pos heps x
  rw [abs_div, abs_of_pos hr, div_le_iff₀ hr]
  have h1 : (x c).val ^ 2 ≤ ∑ c', (x c').val ^ 2 := Finset.single_le_sum (fun c' _ => sq_nonneg ((x c').val)) (Finset.mem_univ c)
  have h2 := rho_sq heps x
  rw [Fintype.card_fin] at h2
  have h3 : (x c).val ^ 2 ≤ (506 / 10 * rho eps x) ^ 2 := by
    have : (∑ c', (x c').val ^ 2) ≤ 2560 * rho eps x ^ 2 := by
      rw [h2]; have : (2560:ℝ) * eps ≥ 0 := by positivity
      push_cast; linarith
    nlinarith
  exact (abs_le_of_sq_le_sq' h3 (by positivity)).2 |> fun h => abs_le.mpr ⟨(abs_le_of_sq_le_sq' h3 (by positivity)).1, h⟩

/-! ## 2. The value rows -/

/-- the source column of value dimension k: column 17, DF, DB, DV -/
def srcL : List ℕ := 17 :: payloadCols

/-- the value row of dimension i: no veto part, the single entry 1.0 at its source column -/
def vOK (i : ℕ) : Bool := match TM.Look.Data.L10.v.find? (fun r => r.i == i) with
  | some r => r.vexp.isNone && r.rest == [(srcL.getD i 0, 16256)]
  | none => false

theorem chk_v : (List.range 60).all vOK = true ∧ TM.Look.Data.L10.v.all (fun r => decide (r.i < 60)) = true ∧
    srcL.length = 60 ∧ srcL.all (fun c => decide (c < 2560)) = true := by decide +kernel

theorem v_entry (f : HD 64) (c : Fin 2560) :
    TM.Look.A10.v ((0 : Fin 8), f) c = bentry TM.Look.Data.L10.v vq40 (flatF f) c.val := by
  show bentry TM.Look.Data.L10.v vq40 (flatQ ((0 : Fin 8), f)) c.val = _
  rw [flatQ_eq']; simp

/-- **the value of a position in dimension f** (f < 60): its normalised entry at the source column, exactly, when that entry
is 0 or of exponent field at least 8; every other dimension has the value 0 -/
theorem val_one (hK : K.Ok3 eps base m0 Tmax Pmax Ws Ns) (hsk : Sh2 Ws (Fin 8 × HD 64) (Fin 2560))
    (hvf0 : ∀ i c, (TM.Look.A10.v i c).fin) {T : ℕ} (a : Fin T → Fin 2560 → B16) (j : Fin T) (haf : ∀ c, (a j c).fin ∧ |(a j c).val| ≤ 2 * 2560) (f : HD 64) :
    (flatF f < 60 → ∀ s : Fin 2560, s.val = srcL.getD (flatF f) 0 → ((a j s).val = 0 ∨ 8 ≤ (a j s).ex) →
      (K.lin TM.Look.A10.v a j ((0 : Fin 8), f)).fin ∧ (K.lin TM.Look.A10.v a j ((0 : Fin 8), f)).val = (a j s).val) ∧
    (60 ≤ flatF f → (K.lin TM.Look.A10.v a j ((0 : Fin 8), f)).fin ∧ (K.lin TM.Look.A10.v a j ((0 : Fin 8), f)).val = 0) := by
  obtain ⟨hv60, hvlt, -, -⟩ := chk_v
  have hvf : ∀ c, (TM.Look.A10.v ((0 : Fin 8), f) c).fin := fun c => hvf0 _ c
  constructor
  · intro hf60 s hs hs0
    have hok := all_range hv60 (flatF f) hf60
    unfold vOK at hok
    cases hf : TM.Look.Data.L10.v.find? (fun r => r.i == flatF f) with
    | none => rw [hf] at hok; exact absurd hok (by simp)
    | some r =>
      rw [hf] at hok
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, beq_iff_eq] at hok
      have hent : ∀ c : Fin 2560, TM.Look.A10.v ((0 : Fin 8), f) c = bv (if c.val = s.val then 16256 else 0) := by
        intro c; rw [v_entry]; unfold bentry entryBits; rw [hf]; simp only [hok.1, hok.2, restAt, ← hs]
        by_cases hc : c.val = s.val
        · rw [if_pos hc.symm, if_pos hc]
        · rw [if_neg (fun h => hc h.symm), if_neg hc]
      have hz : ∀ c, c ≠ s → (TM.Look.A10.v ((0 : Fin 8), f) c).val * (a j c).val = 0 := by
        intro c hc
        rw [hent c, if_neg (fun h => hc (Fin.ext h)), bv_zero, NetSem2.val_zero16, zero_mul]
      have hone : (TM.Look.A10.v ((0 : Fin 8), f) s).val = 1 := by rw [hent s, if_pos rfl]; exact bv_one.2
      rcases hs0 with h0 | h8
      · have hall : ∀ c, (TM.Look.A10.v ((0 : Fin 8), f) c).val * (a j c).val = 0 := by
          intro c
          by_cases hc : c = s
          · rw [hc, h0, mul_zero]
          · exact hz c hc
        obtain ⟨h1, h2⟩ := lin_zero2 hK.toOk2 TM.Look.A10.v a j ((0 : Fin 8), f) hsk hvf (fun c => (haf c).1) hall
        exact ⟨h1, by rw [h2, h0]⟩
      · have hbig : ∑ c, |(TM.Look.A10.v ((0 : Fin 8), f) c).val * (a j c).val| ≤ (2:ℝ) ^ (120:ℤ) := by
          have : ∑ c, |(TM.Look.A10.v ((0 : Fin 8), f) c).val * (a j c).val| = |(a j s).val| := by
            rw [Finset.sum_eq_single s (fun c _ hc => by rw [hz c hc, abs_zero]) (by simp), hone, one_mul]
          rw [this]; exact (haf s).2.trans (by norm_num)
        exact lin_one hK.toOk2 TM.Look.A10.v a j ((0 : Fin 8), f) hsk hvf (fun c => (haf c).1) hbig s hz (a j s)
          (haf s).1 h8 (by rw [hone, one_mul]) ⟨Or.inr (by rw [hone]; norm_num [zpow_neg]), nrm_of_ex (by omega)⟩
  · intro hf60
    have hnone : TM.Look.Data.L10.v.find? (fun r => r.i == flatF f) = none := by
      rw [List.find?_eq_none]
      intro r hr
      have := List.all_eq_true.mp hvlt r hr
      simp only [decide_eq_true_eq] at this
      simp only [beq_iff_eq]; omega
    have hall : ∀ c, (TM.Look.A10.v ((0 : Fin 8), f) c).val * (a j c).val = 0 := by
      intro c; rw [v_entry]; unfold bentry entryBits; rw [hnone]
      show (bv 0).val * _ = 0
      rw [bv_zero, NetSem2.val_zero16, zero_mul]
    exact lin_zero2 hK.toOk2 TM.Look.A10.v a j ((0 : Fin 8), f) hsk hvf (fun c => (haf c).1) hall

/-! ## 3. Every head output is finite -/

/-- every head output of layer 10 at any position is finite and at most 2 (2 beta + 2^-90) in size (the bounds of
NetSem2.Quiet2.attn_quiet2, from the block conditions) -/
theorem heads_bd (hK : K.Ok2 eps 64 Tmax Ws Ns) (heps : 0 < eps) {grp : Fin 32 → Fin 8} {β : ℝ} {v : Fin 2560 → ℝ} {Kv : ℝ}
    {thr : Fin 2560 → B16} (hB : BlockOK Ws Ns TM.Look.A10 β v Kv thr) {T : ℕ} (x : Fin T → Fin 2560 → B16) (p : Fin T)
    (hT : T ≤ Tmax) (hall : ∀ j c, (x j c).fin ∧ |(x j c).val| ≤ 2 ^ 20) :
    ∀ i : Fin 32 × HD 64, (K.heads grp TM.Look.A10 (K.norm TM.Look.A10.n1 x) i.1 p i.2).fin ∧
      |(K.heads grp TM.Look.A10 (K.norm TM.Look.A10.n1 x) i.1 p i.2).val| ≤ 2 * (2 * β + (2:ℝ) ^ ((34:ℤ) - 124)) := by
  have dR : ((2560 : ℕ) : ℝ) ≤ 2 ^ 16 := hB.dsz.real
  have hd1 : (1:ℝ) ≤ ((2560 : ℕ) : ℝ) := by norm_num
  have ha : ∀ j c, (K.norm TM.Look.A10.n1 x j c).fin ∧ |(K.norm TM.Look.A10.n1 x j c).val| ≤ 2 * ((2560 : ℕ) : ℝ) := fun j c =>
    let h := ord_norm2 hK heps hB.n1 hB.dpos hB.dsz x j (hall j) c
    ⟨h.1, h.2.1⟩
  have hin := fun j => inner_bd2 hK heps true TM.Look.A10 hB.dpos hB.dsz hB.msz hB.hsz hB.sq hB.sk hB.q hB.qb hB.k hB.kb
    hB.qn hB.kn (K.norm TM.Look.A10.n1 x) j (ha j)
  have hβ0 : 0 < β := lt_of_lt_of_le (by positivity) hB.βlo
  have hs90 : (2:ℝ) ^ ((34:ℤ) - 124) ≤ 1 / 2 := two_zpow_small (by norm_num)
  have hv : ∀ h j f, (K.vRows grp TM.Look.A10 (K.norm TM.Look.A10.n1 x) h j f).fin ∧
      |(K.vRows grp TM.Look.A10 (K.norm TM.Look.A10.n1 x) h j f).val| ≤ 2 * β + (2:ℝ) ^ ((34:ℤ) - 124) := by
    intro h j f
    have h1 : ∑ c, |(TM.Look.A10.v (grp h, f) c).val * (K.norm TM.Look.A10.n1 x j c).val| ≤ β :=
      (sum_abs_mul_le (fun c => (TM.Look.A10.v (grp h, f) c).val) (fun c => (K.norm TM.Look.A10.n1 x j c).val)
        (fun c => (ha j c).2)).trans (hB.vb _)
    have hvs : ∑ c, |(TM.Look.A10.v (grp h, f) c).val| ≤ 2 ^ 29 := by
      have h2 := hB.vb (grp h, f); have h3 := hB.βhi
      have h4 : 0 ≤ ∑ c, |(TM.Look.A10.v (grp h, f) c).val| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      have h5 := mul_le_mul_of_nonneg_left (show (2:ℝ) ≤ 2 * ((2560 : ℕ) : ℝ) by linarith) h4
      linarith
    have h2 : ∑ c, (|(TM.Look.A10.v (grp h, f) c).val| + |(K.norm TM.Look.A10.n1 x j c).val|) ≤ (2:ℝ) ^ (34:ℤ) := by
      have h3 := size_le2 (TM.Look.A10.v (grp h, f)) (K.norm TM.Look.A10.n1 x j) hvs (fun c => (ha j c).2)
      rw [Fintype.card_fin] at h3
      have h34 : (2:ℝ) ^ (34:ℤ) = 2 ^ 34 := by norm_num
      have h5 : ((2560 : ℕ) : ℝ) * (2 * ((2560 : ℕ) : ℝ)) ≤ 2 ^ 16 * (2 * 2 ^ 16) :=
        mul_le_mul dR (by linarith) (by positivity) (by positivity)
      rw [h34]; linarith
    exact lin_bd2 hK TM.Look.A10.v (K.norm TM.Look.A10.n1 x) j (grp h, f) hB.sk (fun c => hB.vf _ c) (fun c => (ha j c).1) h1
      (by have := hB.βhi; linarith) (by norm_num) (by norm_num) h2
  intro i
  refine hK.attn_bd _ _ _ (cardHD 64) (by rw [cardHD]; exact hB.hsz) hT ?_ ?_ ?_ i.1 p i.2 _ ?_
  · exact fun a j f => ⟨((hin j).1 a f).1, ((hin j).1 a f).2.trans (by norm_num)⟩
  · exact fun a j f => ⟨((hin j).2 (grp a) f).1, ((hin j).2 (grp a) f).2.trans (by norm_num)⟩
  · intro a j f
    refine ⟨(hv a j f).1, (hv a j f).2.trans ?_⟩
    calc 2 * β + (2:ℝ) ^ ((34:ℤ) - 124) ≤ 2 * 2 ^ 30 + 1 / 2 :=
          add_le_add (mul_le_mul_of_nonneg_left hB.βhi (by norm_num)) hs90
      _ ≤ (2:ℝ) ^ (100:ℤ) := by norm_num
  · exact fun j _ => (hv i.1 j i.2).2

end TM.Look.P10A
