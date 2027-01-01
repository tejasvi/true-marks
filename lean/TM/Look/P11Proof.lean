/-
TM.Look.P11Proof: **P11, the part of layer 11** (lemma L): on every text of the shape, layer 11 turns the stream after layer 10
into one with `Stream11` for the weights llW A11: every row but a MARK's unchanged (TM.Look.L11.p11_ord); at a MARK, the row after
the layer holds the look-ups of its line (TM.Look.L11.mark11_of_heads with the heads of TM.Look.L11.headNamed / headEmpty and
the records of TM.Look.recSem), every looked-up value below 10^9.  The facts OrdKeys, YesNorm, CodeDist and CodeWeight are the
proven TM.Look.L11.ordKeys, TM.Look.L11.yesNorm, TM.Look.Codes.codeDist and TM.Look.Codes.codeWeight.
-/
import TM.Look.L11Heads
import TM.Look.P11SemPf
import TM.Look.YesNorm
import TM.Look.OrdKeys
import TM.Look.P11CodesPf
import TM.System1.Iface

set_option maxRecDepth 100000

open NetSem NetSem2 B16

namespace TM.Look.L11

open Cert TM.Parse TM TM.System1

variable {K : Kernel}

/-! ## The look-up values -/

theorem llVal_cases (o : Option ℕ) (k : Fin 37) : llVal o k = 0 ∨ llVal o k = 127 / 2048 := by
  unfold llVal
  cases o with
  | none => left; rfl
  | some v =>
    simp only
    split_ifs
    · right; rfl
    · left; rfl

theorem llTarget_llVal (w : Fin 14 → Fin 37 → ℝ) (lk : Fin 14 → Option ℕ) (f : Fin 14) (k : Fin 37) :
    w f k * llVal (lk f) k = llTarget w lk f k := by
  unfold llTarget llVal
  cases lk f with
  | none => simp
  | some v =>
    simp only
    split_ifs <;> ring

/-- a network record's value is below 10^9: the line that defines it is one the interface holds -/
theorem recAt_lt {parse : List (Fin Vq) → Option (Line Nm)} {T : ℕ} {ts : Fin T → Fin Vq} {q : Fin T}
    (hq : ts q = q4.YES ∨ ts q = q4.GIVEN) {n : Nm} {v : ℕ} (h : recAt parse ts q = some (n, v)) : v < 10 ^ 9 := by
  obtain ⟨r, hr⟩ := TM.Look.RS.rec_of_recAt parse ts q hq h
  rw [TM.Look.RS.recAt_of_rec parse ts q hr] at h
  obtain ⟨L, hL, hd⟩ := Option.bind_eq_some_iff.mp h
  have hv := (TM.System1.lineOk_parts (TM.System1.okParse_some parse hL).2).2.1
  unfold lineDefines at hd
  split at hd
  all_goals first
    | (simp only [Option.some.injEq, Prod.mk.injEq] at hd; rw [← hd.2]; exact hv)
    | (simp at hd)

/-! ## The MARK row after layer 11 -/

theorem pool_off : ∀ c ∈ Q4.colPoolA, c ∉ Q4.colCopy ∧ c ∉ payloadCols := by decide

/-- **the MARK row after layer 11** for look-ups lk whose heads return llVal -/
theorem mark11_lk {host : Net Vq dq Hq Gq mq Fq} {rowE : Fin Vq → Fin dq → B16} (hK : KernelRules K 1000000 host)
    (hHF : HostFacts host rowE) {parse : List (Fin Vq) → Option (Line Nm)} {T : ℕ} {ts : Fin T → Fin Vq}
    {x y : Fin T → Fin dq → B16} (hsh : Shape q4 ts) (hx : ParseOK host parse rowE ts x) (h10 : Stream10 parse ts x y)
    (j : Fin T) (hj : ts j = q4.MARK) (lk : Fin 14 → Option ℕ)
    (hhd : ∀ f k, (hd11 K host.grp y (hF f) j (dK k)).val = llVal (lk f) k) :
    Mark11 (y j) (K.layer host.grp A11 y j) (llTarget (llW A11) lk) := by
  obtain ⟨hK3, -⟩ := hK
  obtain ⟨hT, -⟩ := hsh
  have hall := stream10_bound hHF hx h10
  have hM10 := h10.mark j hj
  have hPR := hx.marks j hj
  have hpool : ∀ c : Fin dq, c.val ∈ Q4.colPoolA → (y j c).val = 0 := by
    intro c hc
    obtain ⟨h1, h2⟩ := pool_off c.val hc
    rw [hM10.keep c h1 h2]
    have := hPR.pool c.val hc
    unfold at' at this
    rw [dif_pos c.isLt] at this
    exact this
  have hM := mark11_of_heads hK3 host.grp y j (fun i => hd11_fin hK3 hT y hall host.grp i.1 j i.2)
    (fun f k => by rw [hhd f k]; exact llVal_cases (lk f) k) (fun c => (hall j c).1) (fun c => (hall j c).2) hpool
  have he : (fun f k => llW A11 f k * (hd11 K host.grp y (hF f) j (dK k)).val) = llTarget (llW A11) lk := by
    funext f k
    rw [hhd f k]
    exact llTarget_llVal (llW A11) lk f k
  rw [he] at hM
  exact hM

/-! ## The look-ups of a line the interface does not hold -/

open Classical in
/-- the look-ups at a MARK whose line the interface does not hold: for a slot with the name flag and the signed code word of a
name, the look-up of that name on the records rs; none otherwise -/
noncomputable def lkNone {Env : Type} (R : RuleSystem Vq Nm ℕ Env) (rs : List (Record Vq)) (r : Fin dq → B16) :
    Fin 14 → Option ℕ := fun f =>
  if h : ∃ n : Nm, at' r (cName f) = cv true ∧ ∀ b, at' r (cCode f b) = sv (codeBit n b) then R.lookup rs (Classical.choose h)
  else none

theorem cv_true_ne : cv true ≠ 0 := by unfold cv; norm_num

/-! ## P11 -/

/-- **P11**: layer 11 of the file turns every stream with Stream10 over a stream with ParseOK into one with Stream11 -/
theorem p11 : P11 A11 (llW A11) := by
  intro host rowE hHF hY K hK Env parse R hdef hchk honce T ts hsh hmade x hx y h10
  refine ⟨fun j hj => p11_ord hHF hK hsh hx h10 j hj, fun j hj => ?_⟩
  have hA : AtMark host rowE K parse ts x y j := ⟨hHF, hY, hK, hsh, hx, h10, hj⟩
  have hRS := recSem parse R hdef hchk honce T ts hmade
  have hNamed := headNamed ordKeys yesNorm codeDist codeWeight
  have hEmpty := headEmpty ordKeys yesNorm
  have hP := hx.marks j hj
  revert hP
  cases hL : okParse parse (lineAt q4 ts j.val) with
  | some L =>
    intro hP
    have hlk : lookupsAt parse R ts j.val = lookups R (recordsBefore q4 ts j.val) L := by
      unfold lookupsAt; rw [hL]
    rw [hlk]
    refine ⟨mark11_lk hK hHF hsh hx h10 j hj _ (fun f k => ?_), fun s v hs => ?_⟩
    · have hsc : ∀ b, at' (x j) (cCode f b) = (match lineSlot L f with | some (.name n) => sv (codeBit n b) | _ => 0) :=
        hP.slotCode f
      cases hs : lineSlot L f with
      | none =>
        have hc : ∀ b, at' (x j) (cCode f b) = 0 := fun b => by have := hsc b; rw [hs] at this; exact this
        rw [hEmpty host rowE K parse T ts x y j hA f hc k]
        unfold lookups; rw [hs]; rfl
      | some o =>
        cases o with
        | name n =>
          have hc : ∀ b, at' (x j) (cCode f b) = sv (codeBit n b) := fun b => by
            have := hsc b; rw [hs] at this; exact this
          rw [hNamed host rowE K parse T ts x y j hA f n hc (hRS n).1 (R.lookup (recordsBefore q4 ts j.val) n)
            (fun v => (hRS n).2 j v) k]
          unfold lookups; rw [hs]
        | num k' =>
          have hc : ∀ b, at' (x j) (cCode f b) = 0 := fun b => by have := hsc b; rw [hs] at this; exact this
          rw [hEmpty host rowE K parse T ts x y j hA f hc k]
          unfold lookups; rw [hs]; rfl
    · unfold lookups at hs
      cases hsl : lineSlot L s with
      | none => rw [hsl] at hs; cases hs
      | some o =>
        cases o with
        | name n =>
          rw [hsl] at hs
          obtain ⟨q, -, hq, hrq⟩ := ((hRS n).2 j v).mp hs
          exact recAt_lt hq hrq
        | num k' => rw [hsl] at hs; cases hs
  | none =>
    intro hP
    refine ⟨lkNone R (recordsBefore q4 ts j.val) (x j), fun f hf => ?_, mark11_lk hK hHF hsh hx h10 j hj _ (fun f k => ?_)⟩
    · unfold lkNone
      rw [dif_neg]
      rintro ⟨n, hn, -⟩
      rw [hf] at hn
      exact cv_true_ne hn.symm
    · by_cases h : ∃ n : Nm, at' (x j) (cName f) = cv true ∧ ∀ b, at' (x j) (cCode f b) = sv (codeBit n b)
      · have hn := Classical.choose_spec h
        have e : lkNone R (recordsBefore q4 ts j.val) (x j) f =
            R.lookup (recordsBefore q4 ts j.val) (Classical.choose h) := by unfold lkNone; rw [dif_pos h]
        rw [e]
        exact hNamed host rowE K parse T ts x y j hA f (Classical.choose h) hn.2 (hRS _).1 _ (fun v => (hRS _).2 j v) k
      · have e : lkNone R (recordsBefore q4 ts j.val) (x j) f = none := by unfold lkNone; rw [dif_neg h]
        rw [e]
        have hsc := hP.slotCode f
        rcases hsc with ⟨-, hc⟩ | ⟨hfl, n, hc⟩
        · exact hEmpty host rowE K parse T ts x y j hA f hc k
        · exact absurd ⟨n, hfl, hc⟩ h

end TM.Look.L11
