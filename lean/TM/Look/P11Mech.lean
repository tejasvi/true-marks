/-
TM.Look.P11Mech: layer 11 at a MARK row, from the outputs of its heads to the row after the layer (`Mark11`).

Layer 11's output matrix has at the column LL_temp[f][k] the single entry w = 2^-47 or 2^-48 at head f, dimension k, and no other
entry; it has no MLP.  So if the head outputs at the MARK p are finite, and the output of head f at dimension k is 0 or
127/2048, the attention part at LL_temp[f][k] is exactly w times it (a single product, 24-bit exact), 0 off POOL_A; the MARK row
holds 0 on POOL_A after layer 10, so the residual additions are exact, and the row after the layer is `Mark11` with
ll f k = llW A11 f k times the head output.
-/
import TM.Look.P11Quiet

set_option maxRecDepth 100000

open scoped BigOperators
open NetSem NetSem2 B16

namespace TM.Look.L11

open Cert TM.Parse TM.Gen

/-! ## 1. The output rows -/

theorem pool_nodup : Q4.colPoolA.Nodup := by decide
theorem pool_len : Q4.colPoolA.length = 518 := by decide
theorem pool_lt : Q4.colPoolA.all (· < 2560) = true := by decide

theorem cLLN_lt (f k : ℕ) (hf : f < 14) (hk : k < 37) : cLLN f k < 2560 := by
  have ht : 37 * f + k < Q4.colPoolA.length := by rw [pool_len]; omega
  have := List.all_eq_true.mp pool_lt (Q4.colPoolA[37 * f + k]) (List.getElem_mem ht)
  unfold cLLN; rw [List.getD_eq_getElem _ _ ht]; simpa using this

/-- the output row of the column LL_temp[f][k]: the single entry 2^-47 or 2^-48 (bits b) at head f, dimension k -/
theorem o_find (f k : ℕ) (hf : f < 14) (hk : k < 37) : ∃ b, (b = 10240 ∨ b = 10112) ∧
    ∀ i, entryBits B.o TM.Look.vq40 (cLLN f k) i = restAt [(f * 128 + k, b)] i := by
  have ht : 37 * f + k < Q4.colPoolA.length := by rw [pool_len]; omega
  have hc : cLLN f k = Q4.colPoolA[37 * f + k] := by unfold cLLN; rw [List.getD_eq_getElem _ _ ht]
  have hin : cLLN f k ∈ B.o.map (·.i) := by
    have h := List.all_eq_true.mp o_idx (37 * f + k) (List.mem_range.mpr (by omega))
    rw [List.contains_iff_mem] at h
    exact h
  obtain ⟨x, hx, hxi⟩ := List.mem_map.mp hin
  have hfind : B.o.find? (fun r => r.i == cLLN f k) = some x := by
    rw [← hxi]; exact find_self o_sorted x hx
  have hrow := List.all_eq_true.mp o_rows x hx
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hrow
  obtain ⟨⟨hnv, -⟩, hok⟩ := hrow
  have hidx : Q4.colPoolA.idxOf x.i = 37 * f + k := by
    rw [hxi, hc]; exact List.Nodup.idxOf_getElem pool_nodup _ ht
  rw [hidx, show (37 * f + k) / 37 = f by omega, show (37 * f + k) % 37 = k by omega] at hok
  unfold oRowOK at hok
  split at hok
  · rename_i idx b hrest
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
    obtain ⟨hidx', hb⟩ := hok
    refine ⟨b, hb, fun i => ?_⟩
    unfold entryBits
    rw [hfind]
    simp only [Option.isNone_iff_eq_none] at hnv
    simp only [hnv, hrest, hidx']
  · exact absurd hok (by simp)

theorem val_10240 : (bv 10240).val = (2 : ℝ) ^ (-47 : ℤ) := by
  rw [show (bv 10240).val = ((bv 10240).ival : ℝ) * (2 : ℝ) ^ (-133 : ℤ) from rfl]
  rw [show (bv 10240).ival = 2 ^ 86 by decide]
  rw [show ((2 ^ 86 : ℤ) : ℝ) = (2 : ℝ) ^ (86 : ℤ) by norm_num, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  norm_num

theorem val_10112 : (bv 10112).val = (2 : ℝ) ^ (-48 : ℤ) := by
  rw [show (bv 10112).val = ((bv 10112).ival : ℝ) * (2 : ℝ) ^ (-133 : ℤ) from rfl]
  rw [show (bv 10112).ival = 2 ^ 85 by decide]
  rw [show ((2 ^ 85 : ℤ) : ℝ) = (2 : ℝ) ^ (85 : ℤ) by norm_num, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  norm_num

/-! ## 2. The layer at a MARK row -/

/-- the kernel rules of the host's shapes, contract v3 part -/
abbrev KR3 (K : Kernel) : Prop := K.Ok3 (1 / 1000000) 1000000 mq 4096 4096 (shapes Vq dq Hq Gq mq Fq) (normLens dq mq)

/-- the head outputs of layer 11 on a stream y -/
def hd11 (K : Kernel) (grp : Fin Hq → Fin Gq) {T : ℕ} (y : Fin T → Fin dq → B16) : Fin Hq → Fin T → HD mq → B16 :=
  K.heads grp A11 (K.norm A11.n1 y)

/-- head f < 14 as a head of the host -/
def hF (f : Fin 14) : Fin Hq := ⟨f.val, lt_of_lt_of_le f.isLt (by decide)⟩

/-- dimension k < 37 of the first half -/
def dK (k : Fin 37) : HD mq := (0, ⟨k.val, lt_of_lt_of_le k.isLt (by decide)⟩)

theorem sh_o : Sh2 (shapes Vq dq Hq Gq mq Fq) (Fin dq) (Fin Hq × HD mq) :=
  ⟨by simp [Fintype.card_prod, HD, Hq, mq], by simp [shapes, Fintype.card_prod, HD, Vq, dq, Hq, Gq, mq, Fq]⟩
theorem sh_g : Sh2 (shapes Vq dq Hq Gq mq Fq) (Fin Fq) (Fin dq) := ⟨by simp [dq], by simp [shapes, Vq, dq, Hq, Gq, mq, Fq]⟩
theorem sh_d : Sh2 (shapes Vq dq Hq Gq mq Fq) (Fin dq) (Fin Fq) := ⟨by simp [Fq], by simp [shapes, Vq, dq, Hq, Gq, mq, Fq]⟩
theorem sz_d : Sz2 (normLens dq mq) (Fintype.card (Fin dq)) := ⟨by simp [dq], by simp [normLens, dq, mq]⟩

/-- the entries of layer 11's output matrix at the column LL_temp[f][k] -/
theorem A11_o_pool (f : Fin 14) (k : Fin 37) : ∃ b, (b = 10240 ∨ b = 10112) ∧ ∀ i : Fin Hq × HD mq,
    A11.o ⟨cLL f k, cLLN_lt f.val k.val f.isLt k.isLt⟩ i = if i = (hF f, dK k) then bv b else 0#16 := by
  obtain ⟨b, hb, hent⟩ := o_find f.val k.val f.isLt k.isLt
  refine ⟨b, hb, fun i => ?_⟩
  show bv (entryBits B.o TM.Look.vq40 (cLLN f.val k.val) (flatQ i)) = _
  rw [hent]
  obtain ⟨h, ⟨a, ix⟩⟩ := i
  have e1 : flatQ (h, (a, ix)) = h.val * 128 + a.val * 64 + ix.val := rfl
  have hk : k.val < 37 := k.isLt
  have hix : ix.val < 64 := ix.isLt
  have ha : a.val < 2 := a.isLt
  have hiff : (f.val * 128 + k.val = h.val * 128 + a.val * 64 + ix.val) ↔ ((h, (a, ix)) = (hF f, dK k)) := by
    constructor
    · intro he
      have ha0 : a.val = 0 := by omega
      have hh' : h.val = f.val := by omega
      have hi' : ix.val = k.val := by omega
      simp only [hF, dK, Prod.mk.injEq]
      exact ⟨Fin.ext hh', Fin.ext ha0, Fin.ext hi'⟩
    · intro he
      simp only [hF, dK, Prod.mk.injEq] at he
      obtain ⟨h1, h2, h3⟩ := he
      subst h1 h2 h3
      simp
  rw [show restAt [(f.val * 128 + k.val, b)] (flatQ (h, (a, ix))) =
      if f.val * 128 + k.val = flatQ (h, (a, ix)) then b else 0 from rfl, e1]
  by_cases he : f.val * 128 + k.val = h.val * 128 + a.val * 64 + ix.val
  · have he2 := hiff.mp he
    simp only [he, he2, if_true]
  · have he2 : ¬ (h, (a, ix)) = (hF f, dK k) := fun h' => he (hiff.mpr h')
    simp only [he, he2, if_false]
    rfl

/-- the value of an output weight of layer 11 -/
theorem bvo_val {b : ℕ} (hb : b = 10240 ∨ b = 10112) :
    (bv b).fin ∧ ((bv b).val = (2 : ℝ) ^ (-47 : ℤ) ∨ (bv b).val = (2 : ℝ) ^ (-48 : ℤ)) := by
  rcases hb with rfl | rfl
  · exact ⟨by decide, Or.inl val_10240⟩
  · exact ⟨by decide, Or.inr val_10112⟩

/-- **the attention part of layer 11 at LL_temp[f][k]**: the output weight times the output of head f at dimension k, when that
output is 0 or 127/2048 -/
theorem attn11_pool {K : Kernel} (hK : KR3 K) (grp : Fin Hq → Fin Gq) {T : ℕ} (y : Fin T → Fin dq → B16) (p : Fin T)
    (hfin : ∀ i : Fin Hq × HD mq, (hd11 K grp y i.1 p i.2).fin) (f : Fin 14) (k : Fin 37)
    (hv : (hd11 K grp y (hF f) p (dK k)).val = 0 ∨ (hd11 K grp y (hF f) p (dK k)).val = 127 / 2048) :
    (K.attnPart grp A11 y p ⟨cLL f k, cLLN_lt f.val k.val f.isLt k.isLt⟩).fin ∧
      (K.attnPart grp A11 y p ⟨cLL f k, cLLN_lt f.val k.val f.isLt k.isLt⟩).val =
        llW A11 f k * (hd11 K grp y (hF f) p (dK k)).val := by
  obtain ⟨b, hb, hent⟩ := A11_o_pool f k
  obtain ⟨hbf, hbv⟩ := bvo_val hb
  set c : Fin dq := ⟨cLL f k, cLLN_lt f.val k.val f.isLt k.isLt⟩ with hc
  set X : Fin T → Fin Hq × HD mq → B16 := fun p i => hd11 K grp y i.1 p i.2 with hX
  have hW : llW A11 f k = (bv b).val := by
    have hlt : cLL f k < dq := cLLN_lt f.val k.val f.isLt k.isLt
    unfold llW
    rw [dif_pos hlt]
    have := hent (hF f, dK k)
    simp only [if_true] at this
    exact congrArg B16.val this
  have hwf : ∀ i, (A11.o c i).fin := fun i => by
    rw [hent i]; split_ifs
    · exact hbf
    · decide
  have hprod : ∀ i, (A11.o c i).val * (X p i).val =
      if i = (hF f, dK k) then (bv b).val * (hd11 K grp y (hF f) p (dK k)).val else 0 := fun i => by
    rw [hent i]
    split_ifs with h
    · rw [h]
    · rw [val_zero16, zero_mul]
  show (K.lin A11.o X p c).fin ∧ (K.lin A11.o X p c).val = _
  rw [hW]
  rcases hv with h0 | h1
  · have hz := lin_zero2 hK.toOk2 A11.o X p c sh_o hwf (fun i => hfin i) (fun i => by
      rw [hprod i]; split_ifs
      · rw [h0, mul_zero]
      · rfl)
    exact ⟨hz.1, by rw [hz.2, h0, mul_zero]⟩
  · -- one product, 127 2^e with e = -58 or -59: 24-bit exact
    have hsum : ∑ i, (A11.o c i).val * (X p i).val = (bv b).val * (127 / 2048) := by
      rw [Finset.sum_congr rfl fun i _ => hprod i, Finset.sum_ite_eq' Finset.univ (hF f, dK k), if_pos (Finset.mem_univ _),
        h1]
    rcases hbv with hw | hw
    · have hsz : (bv b).val * (127 / 2048) = (127 : ℤ) * (2 : ℝ) ^ (-58 : ℤ) := by
        rw [hw]; push_cast
        rw [show (127 : ℝ) / 2048 = 127 * (2 : ℝ) ^ (-11 : ℤ) by norm_num, show (-58 : ℤ) = -47 + -11 by norm_num,
          zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        ring
      have hr := hK.lin_exact24 A11.o X p c sh_o hwf (fun i => hfin i) (-58) (by norm_num)
        (fun i => by
          rw [hent i]; split_ifs with h
          · right
            refine ⟨?_, ?_⟩
            · right; rw [hw, abs_of_pos (by positivity)]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
            · subst h; right; rw [h1]; norm_num
          · left; rw [val_zero16, zero_mul])
        (fun i => by
          rw [hprod i]; split_ifs
          · refine ⟨127, ?_⟩; rw [h1, ← hsz]
          · exact ⟨0, by simp⟩)
        (by
          rw [Finset.sum_congr rfl fun i _ => by rw [hprod i],
            show (∑ i : Fin Hq × HD mq, |if i = (hF f, dK k) then (bv b).val * (hd11 K grp y (hF f) p (dK k)).val else 0|) =
              |(bv b).val * (127 / 2048)| by
                rw [Finset.sum_congr rfl fun i _ => by rw [apply_ite (fun x => |x|), abs_zero],
                  Finset.sum_ite_eq' Finset.univ (hF f, dK k), if_pos (Finset.mem_univ _), h1]]
          rw [hsz, abs_mul, abs_of_pos (by positivity)]
          push_cast
          rw [abs_of_pos (by norm_num)]
          nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (-58 : ℤ) by positivity, show (127 : ℝ) ≤ 2 ^ (24 : ℤ) by norm_num])
        (by
          rw [Finset.sum_congr rfl fun i _ => by rw [hprod i],
            show (∑ i : Fin Hq × HD mq, |if i = (hF f, dK k) then (bv b).val * (hd11 K grp y (hF f) p (dK k)).val else 0|) =
              |(bv b).val * (127 / 2048)| by
                rw [Finset.sum_congr rfl fun i _ => by rw [apply_ite (fun x => |x|), abs_zero],
                  Finset.sum_ite_eq' Finset.univ (hF f, dK k), if_pos (Finset.mem_univ _), h1]]
          rw [hw, abs_of_pos (by positivity)]
          have : (2 : ℝ) ^ (-47 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
          have h120 : (1 : ℝ) ≤ 2 ^ (120 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
          nlinarith)
      refine ⟨hr.fin, ?_⟩
      rw [hsum] at hr
      rw [hr.of_int 127 (-58) (by norm_num) (by norm_num) (by norm_num) hsz, ← hsz, h1]
    · have hsz : (bv b).val * (127 / 2048) = (127 : ℤ) * (2 : ℝ) ^ (-59 : ℤ) := by
        rw [hw]; push_cast
        rw [show (127 : ℝ) / 2048 = 127 * (2 : ℝ) ^ (-11 : ℤ) by norm_num, show (-59 : ℤ) = -48 + -11 by norm_num,
          zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        ring
      have hr := hK.lin_exact24 A11.o X p c sh_o hwf (fun i => hfin i) (-59) (by norm_num)
        (fun i => by
          rw [hent i]; split_ifs with h
          · right
            refine ⟨?_, ?_⟩
            · right; rw [hw, abs_of_pos (by positivity)]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
            · subst h; right; rw [h1]; norm_num
          · left; rw [val_zero16, zero_mul])
        (fun i => by
          rw [hprod i]; split_ifs
          · refine ⟨127, ?_⟩; rw [h1, ← hsz]
          · exact ⟨0, by simp⟩)
        (by
          rw [Finset.sum_congr rfl fun i _ => by rw [hprod i],
            show (∑ i : Fin Hq × HD mq, |if i = (hF f, dK k) then (bv b).val * (hd11 K grp y (hF f) p (dK k)).val else 0|) =
              |(bv b).val * (127 / 2048)| by
                rw [Finset.sum_congr rfl fun i _ => by rw [apply_ite (fun x => |x|), abs_zero],
                  Finset.sum_ite_eq' Finset.univ (hF f, dK k), if_pos (Finset.mem_univ _), h1]]
          rw [hsz, abs_mul, abs_of_pos (by positivity)]
          push_cast
          rw [abs_of_pos (by norm_num)]
          nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (-59 : ℤ) by positivity, show (127 : ℝ) ≤ 2 ^ (24 : ℤ) by norm_num])
        (by
          rw [Finset.sum_congr rfl fun i _ => by rw [hprod i],
            show (∑ i : Fin Hq × HD mq, |if i = (hF f, dK k) then (bv b).val * (hd11 K grp y (hF f) p (dK k)).val else 0|) =
              |(bv b).val * (127 / 2048)| by
                rw [Finset.sum_congr rfl fun i _ => by rw [apply_ite (fun x => |x|), abs_zero],
                  Finset.sum_ite_eq' Finset.univ (hF f, dK k), if_pos (Finset.mem_univ _), h1]]
          rw [hw, abs_of_pos (by positivity)]
          have : (2 : ℝ) ^ (-48 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
          have h120 : (1 : ℝ) ≤ 2 ^ (120 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
          nlinarith)
      refine ⟨hr.fin, ?_⟩
      rw [hsum] at hr
      rw [hr.of_int 127 (-59) (by norm_num) (by norm_num) (by norm_num) hsz, ← hsz, h1]

/-- the attention part of layer 11 is 0 off POOL_A -/
theorem attn11_off {K : Kernel} (hK : KR3 K) (grp : Fin Hq → Fin Gq) {T : ℕ} (y : Fin T → Fin dq → B16) (p : Fin T)
    (hfin : ∀ i : Fin Hq × HD mq, (hd11 K grp y i.1 p i.2).fin) (c : Fin dq) (hc : c.val ∉ Q4.colPoolA) :
    (K.attnPart grp A11 y p c).fin ∧ (K.attnPart grp A11 y p c).val = 0 :=
  lin_zero2 hK.toOk2 A11.o (fun p (i : Fin Hq × HD mq) => hd11 K grp y i.1 p i.2) p c sh_o
    (fun i => by rw [A11_o_zero_off c hc i]; decide) (fun i => hfin i)
    (fun i => by rw [A11_o_zero_off c hc i, val_zero16, zero_mul])

/-- layer 11 has no MLP: its MLP part is 0 on every row with finite entries of moderate size -/
theorem mlp11_zero {K : Kernel} (hK : KR3 K) {T : ℕ} (z : Fin T → Fin dq → B16) (p : Fin T) (hzf : ∀ c, (z p c).fin)
    (hzb : ∀ c, |(z p c).val| ≤ (2 : ℝ) ^ (56 : ℤ)) (c : Fin dq) :
    (K.mlpPart A11 z p c).fin ∧ (K.mlpPart A11 z p c).val = 0 := by
  have heps : (0 : ℝ) < 1 / 1000000 := by norm_num
  set b := K.norm A11.n2 z with hbdef
  have hbf : ∀ c, (b p c).fin := fun c =>
    (norm_one2 hK.toOk2 heps A11.n2 z p c (Cert.bv_one) hzf hzb sz_d).1
  have hg : ∀ j : Fin Fq, (K.lin A11.g b p j).fin ∧ (K.lin A11.g b p j).val = 0 := fun j =>
    lin_zero2 hK.toOk2 A11.g b p j sh_g (fun c => by rw [A11_g_zero j c]; decide) hbf
      (fun c => by rw [A11_g_zero j c, val_zero16, zero_mul])
  have hu0 : ∀ (j : Fin Fq) (c : Fin dq), A11.u j c = 0#16 := fun j c => rfl
  have hu : ∀ j : Fin Fq, (K.lin A11.u b p j).fin ∧ (K.lin A11.u b p j).val = 0 := fun j =>
    lin_zero2 hK.toOk2 A11.u b p j sh_g (fun c => by rw [hu0 j c]; decide) hbf
      (fun c => by rw [hu0 j c, val_zero16, zero_mul])
  have hh : ∀ j : Fin Fq, (K.hidden A11 b p j).fin := fun j => by
    have hs := hK.silu_zero (fun i : Fin T × Fin Fq => K.lin A11.g b i.1 i.2) (p, j) (hg j).1 (hg j).2
    have hm := hK.mul_ok (K.silu (fun i : Fin T × Fin Fq => K.lin A11.g b i.1 i.2))
      (fun i : Fin T × Fin Fq => K.lin A11.u b i.1 i.2) (p, j) hs.1 (hu j).1 (by
        show |(K.silu (fun i : Fin T × Fin Fq => K.lin A11.g b i.1 i.2) (p, j)).val * (K.lin A11.u b p j).val| ≤ _
        rw [hs.2, zero_mul, abs_zero]; positivity)
    exact hm.fin
  have hd0 : ∀ (c : Fin dq) (j : Fin Fq), A11.dn c j = 0#16 := fun c j => rfl
  exact lin_zero2 hK.toOk2 A11.dn (K.hidden A11 b) p c sh_d (fun j => by rw [hd0 c j]; decide) hh
    (fun j => by rw [hd0 c j, val_zero16, zero_mul])

/-- **the MARK row after layer 11, from its head outputs**: if every head output at the MARK p is finite, the outputs of heads
f < 14 at dimensions k < 37 are 0 or 127/2048, and the row before holds 0 on POOL_A and finite entries of moderate size, then the
row after the layer is `Mark11` with ll f k = llW A11 f k times the output of head f at dimension k -/
theorem mark11_of_heads {K : Kernel} (hK : KR3 K) (grp : Fin Hq → Fin Gq) {T : ℕ} (y : Fin T → Fin dq → B16) (p : Fin T)
    (hfin : ∀ i : Fin Hq × HD mq, (hd11 K grp y i.1 p i.2).fin)
    (hv : ∀ f k, (hd11 K grp y (hF f) p (dK k)).val = 0 ∨ (hd11 K grp y (hF f) p (dK k)).val = 127 / 2048)
    (hyf : ∀ c, (y p c).fin) (hyb : ∀ c, |(y p c).val| ≤ 2 ^ 20)
    (hpool : ∀ c : Fin dq, c.val ∈ Q4.colPoolA → (y p c).val = 0) :
    Mark11 (y p) (K.layer grp A11 y p) (fun f k => llW A11 f k * (hd11 K grp y (hF f) p (dK k)).val) := by
  set a := K.attnPart grp A11 y with ha
  set r := K.res y a with hr
  -- the attention part: finite, exact on POOL_A, 0 elsewhere, at most 2^-40 in size
  have hafin : ∀ c, (a p c).fin ∧ |(a p c).val| ≤ 1 := by
    intro c
    by_cases hc : c.val ∈ Q4.colPoolA
    · obtain ⟨t, ht, he⟩ := List.getElem_of_mem hc
      have ht' : t < 518 := by rw [pool_len] at ht; exact ht
      set f : Fin 14 := ⟨t / 37, by omega⟩
      set k : Fin 37 := ⟨t % 37, by omega⟩
      have hcf : c = ⟨cLL f k, cLLN_lt f.val k.val f.isLt k.isLt⟩ := by
        apply Fin.ext
        show c.val = Q4.colPoolA.getD (37 * (t / 37) + t % 37) 0
        rw [show 37 * (t / 37) + t % 37 = t by omega, List.getD_eq_getElem _ _ ht, he]
      obtain ⟨h1, h2⟩ := attn11_pool hK grp y p hfin f k (hv f k)
      rw [hcf]
      refine ⟨h1, ?_⟩
      rw [h2]
      obtain ⟨b, hb, hent⟩ := A11_o_pool f k
      have hW : |llW A11 f k| ≤ 1 := by
        have hlt : cLL f k < dq := cLLN_lt f.val k.val f.isLt k.isLt
        unfold llW; rw [dif_pos hlt]
        have := hent (hF f, dK k)
        simp only [if_true] at this
        rw [show (A11.o ⟨cLL f k, hlt⟩ (⟨f.val, lt_of_lt_of_le f.isLt (by decide)⟩,
          (0, ⟨k.val, lt_of_lt_of_le k.isLt (by decide)⟩))) = bv b from this]
        rcases (bvo_val hb).2 with h | h <;> rw [h, abs_of_pos (by positivity)] <;>
          exact zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
      rw [abs_mul]
      rcases hv f k with h0 | h0
      · rw [h0]; norm_num
      · rw [h0, abs_of_pos (by norm_num : (0 : ℝ) < 127 / 2048)]
        nlinarith [abs_nonneg (llW A11 f k)]
    · obtain ⟨h1, h2⟩ := attn11_off hK grp y p hfin c hc
      exact ⟨h1, by rw [h2]; norm_num⟩
  have h120 : (2 : ℝ) ^ (120 : ℤ) = 2 ^ 120 := by norm_num
  -- the residual after the attention
  have hres : ∀ c, IsRound ((y p c).val + (a p c).val) (r p c) := fun c =>
    hK.add_ok (fun i : Fin T × Fin dq => y i.1 i.2) (fun i => a i.1 i.2) (p, c) (hyf c) (hafin c).1 (by
      have := hyb c; have := (hafin c).2
      show |(y p c).val + (a p c).val| ≤ (2 : ℝ) ^ (120 : ℤ)
      rw [h120]; refine (abs_add_le _ _).trans ?_; linarith [show (2 : ℝ) ^ 20 + 1 ≤ 2 ^ 120 by norm_num])
  have hrf : ∀ c, (r p c).fin := fun c => (hres c).fin
  have hrv : ∀ c, (r p c).val = (y p c).val + (a p c).val := by
    intro c
    by_cases hc : c.val ∈ Q4.colPoolA
    · have h0 := hpool c hc
      have h1 := hres c
      rw [h0, zero_add] at h1
      rw [h0, zero_add]
      exact h1.exact (hafin c).1 rfl
    · have h0 := (attn11_off hK grp y p hfin c hc).2
      have := (hres c)
      rw [h0, add_zero] at this ⊢
      exact this.exact (hyf c) rfl
  have hrb : ∀ c, |(r p c).val| ≤ (2 : ℝ) ^ (56 : ℤ) := fun c => by
    rw [hrv c]
    refine (abs_add_le _ _).trans ?_
    have := hyb c; have := (hafin c).2
    have h56 : (2 : ℝ) ^ (56 : ℤ) = 2 ^ 56 := by norm_num
    rw [h56]; linarith [show (2 : ℝ) ^ 20 + 1 ≤ 2 ^ 56 by norm_num]
  -- the MLP part is 0, and the last addition exact
  have hm := mlp11_zero hK r p hrf hrb
  have hlay : ∀ c, (K.layer grp A11 y p c).fin ∧ (K.layer grp A11 y p c).val = (r p c).val := fun c => by
    have h := hK.add_ok (fun i : Fin T × Fin dq => r i.1 i.2) (fun i => K.mlpPart A11 r i.1 i.2) (p, c) (hrf c) (hm c).1 (by
      show |(r p c).val + (K.mlpPart A11 r p c).val| ≤ (2 : ℝ) ^ (120 : ℤ)
      rw [(hm c).2, add_zero, h120]
      have := hrb c
      have h56 : (2 : ℝ) ^ (56 : ℤ) = 2 ^ 56 := by norm_num
      rw [h56] at this; linarith [show (2 : ℝ) ^ 56 ≤ 2 ^ 120 by norm_num])
    have h' : IsRound ((r p c).val + (K.mlpPart A11 r p c).val) (K.layer grp A11 y p c) := h
    rw [(hm c).2, add_zero] at h'
    exact ⟨h'.fin, h'.exact (hrf c) rfl⟩
  refine ⟨fun c => (hlay c).1, fun c hc => ?_, fun f k => ?_⟩
  · rw [(hlay c).2, hrv c, (attn11_off hK grp y p hfin c hc).2, add_zero]
  · have hlt : cLL f k < dq := cLLN_lt f.val k.val f.isLt k.isLt
    rw [show at' (K.layer grp A11 y p) (cLL f k) = (K.layer grp A11 y p ⟨cLL f k, hlt⟩).val by
      unfold at'; rw [dif_pos hlt]]
    rw [(hlay _).2, hrv, hpool _ (by
      show cLL f k ∈ Q4.colPoolA
      unfold cLL
      rw [List.getD_eq_getElem _ _ (by rw [pool_len]; have := f.isLt; have := k.isLt; omega)]
      exact List.getElem_mem _), zero_add]
    exact (attn11_pool hK grp y p hfin f k (hv f k)).2

end TM.Look.L11
