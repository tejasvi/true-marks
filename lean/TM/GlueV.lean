/-
TM.GlueV (true-marks): lemma (V) of `TM.Interface` from the verdict-gap certificates.  For a host whose 36 layers carry
the joint paper's layer certificates (`LayerCertW` with a bound Bd <= 9950623), whose final norm is the stored one, and whose head
with the file's new rows is the stored head of the gap certificates, `LemmaV host base rowH 260` holds: whatever the stream at the
input of the host's first layer, if it holds `DecideOK` at p for the verdict v, the logits at p decide the token of v with the gap
260 (every logit finite and at most 2^20 in size).  The three verdicts use `Models.TMG_YES.gap_main`, `Models.TMG_NO.gap_main` and
`Models.TMG_GIVEN.gap_main` (kernel-checked chunks of the head), the mark vectors of the interface are the stored ones
(`uVec_*`, by ten kernel checks of 256 columns each), and `KernelRules` gives contract v2 and the shapes.
-/
import TM.Interface
import Models.TMG_YES.Main
import Models.TMG_NO.Main
import Models.TMG_GIVEN.Main

open scoped BigOperators
open B16 NetSem NetSem2

namespace TM

/-- the stored fields a, a+1, ..., a+n-1 of u in Q agree with the lists pos/neg: +63 on pos, -63 on neg, 0 elsewhere -/
def uagreeR (Q : Nat) (pos neg : List Nat) (a : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => uagreeR Q pos neg a n &&
      (if pos.elem (a + n) then CertL.fw 32 Q (a + n) / 65536 % 65536 == 63
       else if neg.elem (a + n) then CertL.fw 32 Q (a + n) / 65536 % 65536 == 32831
       else CertL.fw 32 Q (a + n) / 65536 % 65536 % 32768 == 0)

theorem uagree_one (Q : Nat) (pos neg : List Nat) (c : Nat)
    (h2 : (if pos.elem c then CertL.fw 32 Q c / 65536 % 65536 == 63
       else if neg.elem c then CertL.fw 32 Q c / 65536 % 65536 == 32831
       else CertL.fw 32 Q c / 65536 % 65536 % 32768 == 0) = true) :
    CertL.udec (CertL.fw 32 Q c / 65536 % 65536) = (if c ∈ pos then 63 else if c ∈ neg then -63 else 0) := by
  by_cases hp : c ∈ pos
  · have e : pos.elem c = true := List.elem_iff.mpr hp
    rw [if_pos e] at h2
    rw [if_pos hp, beq_iff_eq.mp h2]
    decide
  · have e : pos.elem c = false := by
      rcases Bool.eq_false_or_eq_true (pos.elem c) with h' | h'
      · exact absurd (List.elem_iff.mp h') hp
      · exact h'
    rw [if_neg (by rw [e]; decide)] at h2
    rw [if_neg hp]
    by_cases hn : c ∈ neg
    · have e2 : neg.elem c = true := List.elem_iff.mpr hn
      rw [if_pos e2] at h2
      rw [if_pos hn, beq_iff_eq.mp h2]
      decide
    · have e2 : neg.elem c = false := by
        rcases Bool.eq_false_or_eq_true (neg.elem c) with h' | h'
        · exact absurd (List.elem_iff.mp h') hn
        · exact h'
      rw [if_neg (by rw [e2]; decide)] at h2
      rw [if_neg hn]
      have h0 := beq_iff_eq.mp h2
      unfold CertL.udec
      split_ifs
      · simp [h0]
      · simp [h0]

theorem uagreeR_spec (Q : Nat) (pos neg : List Nat) (a : Nat) : ∀ n, uagreeR Q pos neg a n = true → ∀ c, a ≤ c → c < a + n →
    CertL.udec (CertL.fw 32 Q c / 65536 % 65536) = (if c ∈ pos then 63 else if c ∈ neg then -63 else 0)
  | 0, _, c, h1, h2 => absurd h2 (by omega)
  | n + 1, h, c, h1, h2 => by
    simp only [uagreeR, Bool.and_eq_true] at h
    obtain ⟨h1', h2'⟩ := h
    rcases Nat.lt_or_ge c (a + n) with hc | hc
    · exact uagreeR_spec Q pos neg a n h1' c h1 hc
    · have e : c = a + n := by omega
      subst e
      exact uagree_one Q pos neg (a + n) h2'

/-- the ten 256-column checks give the agreement on all 2,560 columns -/
theorem uagree_all (Q : Nat) (pos neg : List Nat)
    (h0 : uagreeR Q pos neg 0 256 = true) (h1 : uagreeR Q pos neg 256 256 = true) (h2 : uagreeR Q pos neg 512 256 = true)
    (h3 : uagreeR Q pos neg 768 256 = true) (h4 : uagreeR Q pos neg 1024 256 = true) (h5 : uagreeR Q pos neg 1280 256 = true)
    (h6 : uagreeR Q pos neg 1536 256 = true) (h7 : uagreeR Q pos neg 1792 256 = true) (h8 : uagreeR Q pos neg 2048 256 = true)
    (h9 : uagreeR Q pos neg 2304 256 = true) : ∀ c < 2560,
    CertL.udec (CertL.fw 32 Q c / 65536 % 65536) = (if c ∈ pos then 63 else if c ∈ neg then -63 else 0) := by
  intro c hc
  by_cases c1 : c < 256
  · exact uagreeR_spec Q pos neg 0 256 h0 c (by omega) (by omega)
  by_cases c2 : c < 512
  · exact uagreeR_spec Q pos neg 256 256 h1 c (by omega) (by omega)
  by_cases c3 : c < 768
  · exact uagreeR_spec Q pos neg 512 256 h2 c (by omega) (by omega)
  by_cases c4 : c < 1024
  · exact uagreeR_spec Q pos neg 768 256 h3 c (by omega) (by omega)
  by_cases c5 : c < 1280
  · exact uagreeR_spec Q pos neg 1024 256 h4 c (by omega) (by omega)
  by_cases c6 : c < 1536
  · exact uagreeR_spec Q pos neg 1280 256 h5 c (by omega) (by omega)
  by_cases c7 : c < 1792
  · exact uagreeR_spec Q pos neg 1536 256 h6 c (by omega) (by omega)
  by_cases c8 : c < 2048
  · exact uagreeR_spec Q pos neg 1792 256 h7 c (by omega) (by omega)
  by_cases c9 : c < 2304
  · exact uagreeR_spec Q pos neg 2048 256 h8 c (by omega) (by omega)
  · exact uagreeR_spec Q pos neg 2304 256 h9 c (by omega) (by omega)

theorem ua_yes0 : uagreeR Models.TMG_YES.Q Q4.uPosYES Q4.uNegYES 0 256 = true := by decide +kernel
theorem ua_yes1 : uagreeR Models.TMG_YES.Q Q4.uPosYES Q4.uNegYES 256 256 = true := by decide +kernel
theorem ua_yes2 : uagreeR Models.TMG_YES.Q Q4.uPosYES Q4.uNegYES 512 256 = true := by decide +kernel
theorem ua_yes3 : uagreeR Models.TMG_YES.Q Q4.uPosYES Q4.uNegYES 768 256 = true := by decide +kernel
theorem ua_yes4 : uagreeR Models.TMG_YES.Q Q4.uPosYES Q4.uNegYES 1024 256 = true := by decide +kernel
theorem ua_yes5 : uagreeR Models.TMG_YES.Q Q4.uPosYES Q4.uNegYES 1280 256 = true := by decide +kernel
theorem ua_yes6 : uagreeR Models.TMG_YES.Q Q4.uPosYES Q4.uNegYES 1536 256 = true := by decide +kernel
theorem ua_yes7 : uagreeR Models.TMG_YES.Q Q4.uPosYES Q4.uNegYES 1792 256 = true := by decide +kernel
theorem ua_yes8 : uagreeR Models.TMG_YES.Q Q4.uPosYES Q4.uNegYES 2048 256 = true := by decide +kernel
theorem ua_yes9 : uagreeR Models.TMG_YES.Q Q4.uPosYES Q4.uNegYES 2304 256 = true := by decide +kernel

theorem uVec_yes : uVec .yes = CertL4B.uOf4 Models.TMG_YES.Q := by
  funext c
  have h := uagree_all _ _ _ ua_yes0 ua_yes1 ua_yes2 ua_yes3 ua_yes4 ua_yes5 ua_yes6 ua_yes7 ua_yes8 ua_yes9 c.val c.isLt
  show (if c.val ∈ Q4.uPosYES then 63 else if c.val ∈ Q4.uNegYES then -63 else 0) = CertL.udec (CertL.fw 32 Models.TMG_YES.Q c.val / 65536 % 65536)
  rw [h]

theorem ua_no0 : uagreeR Models.TMG_NO.Q Q4.uPosNO Q4.uNegNO 0 256 = true := by decide +kernel
theorem ua_no1 : uagreeR Models.TMG_NO.Q Q4.uPosNO Q4.uNegNO 256 256 = true := by decide +kernel
theorem ua_no2 : uagreeR Models.TMG_NO.Q Q4.uPosNO Q4.uNegNO 512 256 = true := by decide +kernel
theorem ua_no3 : uagreeR Models.TMG_NO.Q Q4.uPosNO Q4.uNegNO 768 256 = true := by decide +kernel
theorem ua_no4 : uagreeR Models.TMG_NO.Q Q4.uPosNO Q4.uNegNO 1024 256 = true := by decide +kernel
theorem ua_no5 : uagreeR Models.TMG_NO.Q Q4.uPosNO Q4.uNegNO 1280 256 = true := by decide +kernel
theorem ua_no6 : uagreeR Models.TMG_NO.Q Q4.uPosNO Q4.uNegNO 1536 256 = true := by decide +kernel
theorem ua_no7 : uagreeR Models.TMG_NO.Q Q4.uPosNO Q4.uNegNO 1792 256 = true := by decide +kernel
theorem ua_no8 : uagreeR Models.TMG_NO.Q Q4.uPosNO Q4.uNegNO 2048 256 = true := by decide +kernel
theorem ua_no9 : uagreeR Models.TMG_NO.Q Q4.uPosNO Q4.uNegNO 2304 256 = true := by decide +kernel

theorem uVec_no : uVec .no = CertL4B.uOf4 Models.TMG_NO.Q := by
  funext c
  have h := uagree_all _ _ _ ua_no0 ua_no1 ua_no2 ua_no3 ua_no4 ua_no5 ua_no6 ua_no7 ua_no8 ua_no9 c.val c.isLt
  show (if c.val ∈ Q4.uPosNO then 63 else if c.val ∈ Q4.uNegNO then -63 else 0) = CertL.udec (CertL.fw 32 Models.TMG_NO.Q c.val / 65536 % 65536)
  rw [h]

theorem ua_given0 : uagreeR Models.TMG_GIVEN.Q Q4.uPosGIVEN Q4.uNegGIVEN 0 256 = true := by decide +kernel
theorem ua_given1 : uagreeR Models.TMG_GIVEN.Q Q4.uPosGIVEN Q4.uNegGIVEN 256 256 = true := by decide +kernel
theorem ua_given2 : uagreeR Models.TMG_GIVEN.Q Q4.uPosGIVEN Q4.uNegGIVEN 512 256 = true := by decide +kernel
theorem ua_given3 : uagreeR Models.TMG_GIVEN.Q Q4.uPosGIVEN Q4.uNegGIVEN 768 256 = true := by decide +kernel
theorem ua_given4 : uagreeR Models.TMG_GIVEN.Q Q4.uPosGIVEN Q4.uNegGIVEN 1024 256 = true := by decide +kernel
theorem ua_given5 : uagreeR Models.TMG_GIVEN.Q Q4.uPosGIVEN Q4.uNegGIVEN 1280 256 = true := by decide +kernel
theorem ua_given6 : uagreeR Models.TMG_GIVEN.Q Q4.uPosGIVEN Q4.uNegGIVEN 1536 256 = true := by decide +kernel
theorem ua_given7 : uagreeR Models.TMG_GIVEN.Q Q4.uPosGIVEN Q4.uNegGIVEN 1792 256 = true := by decide +kernel
theorem ua_given8 : uagreeR Models.TMG_GIVEN.Q Q4.uPosGIVEN Q4.uNegGIVEN 2048 256 = true := by decide +kernel
theorem ua_given9 : uagreeR Models.TMG_GIVEN.Q Q4.uPosGIVEN Q4.uNegGIVEN 2304 256 = true := by decide +kernel

theorem uVec_given : uVec .given = CertL4B.uOf4 Models.TMG_GIVEN.Q := by
  funext c
  have h := uagree_all _ _ _ ua_given0 ua_given1 ua_given2 ua_given3 ua_given4 ua_given5 ua_given6 ua_given7 ua_given8 ua_given9 c.val c.isLt
  show (if c.val ∈ Q4.uPosGIVEN then 63 else if c.val ∈ Q4.uNegGIVEN then -63 else 0) = CertL.udec (CertL.fw 32 Models.TMG_GIVEN.Q c.val / 65536 % 65536)
  rw [h]

/-- DecideOK gives the `Held` of the gap theorems -/
theorem held_of_decideOK {T : ℕ} {x : Fin T → Fin dq → B16} {p : Fin T} {u : Fin dq → ℤ}
    (h : MarkHeld x p u (Q4.markExp : ℤ) (63 * 2 ^ 49 + 2 ^ 20) ((2 : ℝ) ^ (35 : ℤ))) :
    Held x p u 49 (63 * (2:ℝ) ^ (49:ℤ) + 2 ^ 20) ((2 : ℝ) ^ (35 : ℤ)) := by
  have hX : (63 * 2 ^ 49 + 2 ^ 20 : ℝ) = 63 * (2:ℝ) ^ (49:ℤ) + 2 ^ 20 := by norm_num
  have hE : ((Q4.markExp : ℕ) : ℤ) = 49 := rfl
  obtain ⟨hall, hon, hoff⟩ := h
  refine ⟨fun j c => ?_, fun c hc => ?_, fun c hc => hoff c hc⟩
  · rw [← hX]; exact hall j c
  · have := hon c hc; rw [hE] at this; exact this

/-- the contract and the shapes that `KernelRules` gives the gap theorems -/
theorem rules_facts {K : Kernel} {base : ℝ} {host : Net Vq dq Hq Gq mq Fq} (hK : KernelRules K base host) :
    K.Ok2 (1 / 1000000) mq 4096 (shapes Vq dq Hq Gq mq Fq) (normLens dq mq) ∧
    Sz2 (normLens dq mq) 2560 ∧ Sz2 (normLens dq mq) (2 * mq) ∧
    Sh2 (shapes Vq dq Hq Gq mq Fq) (Fin Hq × HD mq) (Fin 2560) ∧ Sh2 (shapes Vq dq Hq Gq mq Fq) (Fin Gq × HD mq) (Fin 2560) ∧
    Sh2 (shapes Vq dq Hq Gq mq Fq) (Fin 2560) (Fin Hq × HD mq) ∧ Sh2 (shapes Vq dq Hq Gq mq Fq) (Fin Fq) (Fin 2560) ∧
    Sh2 (shapes Vq dq Hq Gq mq Fq) (Fin 2560) (Fin Fq) ∧ Sh2 (shapes Vq dq Hq Gq mq Fq) (Fin 151936) (Fin 2560) := by
  refine ⟨hK.1.toOk2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Sz2, Sh2, shapes, normLens, Fintype.card_prod, Fintype.card_fin, HD, Vq, dq, Hq, Gq, mq, Fq]

/-- **Lemma (V)** from the verdict-gap certificates. -/
theorem lemmaV_of_certs (host : Net Vq dq Hq Gq mq Fq) (base : ℝ) (rowH : Fin Vq → Fin dq → B16)
    {Bd : ℝ} (hB0 : 0 ≤ Bd) (hB : Bd ≤ 9950623) (hLs : ∀ L ∈ host.layers, LayerCertW host.grp L Bd)
    (hlen : host.layers.length = 36) (hfn : host.fnorm = CertL4B.fnOf4 Models.TMG_YES.FN)
    (hfnN : Models.TMG_NO.FN = Models.TMG_YES.FN) (hfnG : Models.TMG_GIVEN.FN = Models.TMG_YES.FN)
    (hhY : (tailNet host rowH).head = CertL4B.headOf4 Models.TMG_YES.HC)
    (hhN : (tailNet host rowH).head = CertL4B.headOf4 Models.TMG_NO.HC)
    (hhG : (tailNet host rowH).head = CertL4B.headOf4 Models.TMG_GIVEN.HC) :
    LemmaV host base rowH 260 := by
  intro K hK T x p v hT hD
  obtain ⟨hK2, hd, hm, hsq, hsk, hso, hsg, hsd, hhd⟩ := rules_facts hK
  have heps : (0:ℝ) < 1 / 1000000 := by norm_num
  have heps1 : (1:ℝ) / 1000000 ≤ 1 := by norm_num
  have hm2 : 2 * mq ≤ 1024 := by norm_num
  have hY0 : (0:ℝ) ≤ (2:ℝ) ^ (35:ℤ) := by positivity
  have hY : (2:ℝ) ^ (35:ℤ) ≤ 2 ^ 35 := by norm_num
  cases v with
  | yes =>
    have hH := held_of_decideOK hD
    rw [uVec_yes] at hH
    have r := Models.TMG_YES.gap_main hK2 heps heps1 (tailNet host rowH) hd hm hm2 hsq hsk hso hsg hsd hhd hB0 hB hLs hlen
      hhY hfn x p hT hY0 hY hH
    exact r
  | no =>
    have hH := held_of_decideOK hD
    rw [uVec_no] at hH
    have r := Models.TMG_NO.gap_main hK2 heps heps1 (tailNet host rowH) hd hm hm2 hsq hsk hso hsg hsd hhd hB0 hB hLs hlen
      hhN (by rw [hfnN]; exact hfn) x p hT hY0 hY hH
    exact r
  | given =>
    have hH := held_of_decideOK hD
    rw [uVec_given] at hH
    have r := Models.TMG_GIVEN.gap_main hK2 heps heps1 (tailNet host rowH) hd hm hm2 hsq hsk hso hsg hsd hhd hB0 hB hLs hlen
      hhG (by rw [hfnG]; exact hfn) x p hT hY0 hY hH
    exact r

end TM
