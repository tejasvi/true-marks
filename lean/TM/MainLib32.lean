/-
TM.MainLib32: the main theorem for the released file (TM.main_real_core) with the sum and norm clauses of the kernel rules
replaced by the proven computer's plain statement about 32-bit libraries (Chip.Lib32, copied unchanged into Chip/):
* the library adds and multiplies in 32 bits, in any order; each rounding is exact where 24 bits suffice, and otherwise off by
  at most 2^-23 relative; a 32-bit result is rounded to 16 bits to the nearest number (`TM.Lib32.LinLib`, `TM.Lib32.NormLib`);
* one condition for the long norms (`TM.Lib32.NormDepth`, D = 200): for vectors of more than 200 entries, every square passes
  through at most 200 roundings on its way into the sum of the squares.  For the 128-entry norms it holds by itself (a tree over
  128 terms is never deeper than 128, `TM.Lib32.libNormD_of_le`); a balanced tree over 2560 entries has depth 12
  (`TM.Lib32.balanced_2560`).  Without it the claim is false: a row of 2560 bf16 entries added one by one, in order, with every
  addition rounded to nearest, loses every square but the first, the sum of the squares is low by 1.51e-4 and 1/rho by 7.5e-5,
  and some normalised entries get a wrong bf16 value (tools/lib32_counterexample.py);
* the floor of the range (`TM.Lib32.RmsFloor`): for normalised results within a factor 2 above the smallest normal number the
  norm clause stays an assumption, because the model's limits of the format (`Lim`) let a product just below the range become 0.
The attention clauses of contract v3 are kept as they are (`AttnRules`), and so are the other rules of contract v2 (`Kernel.Ok2`)
and `EqRowsW`.
Two caveats of the library model: its operations carry the limits of the formats only through `Lim`, and below 2^-126 a result
may become 0, so squares of very small numbers become 0 in 32 bits (harmless here: they are covered by the floor term of the sum
and by eps); and the statement is false on ARM Neoverse-V2 with PyTorch 2.6-2.11.
-/
import TM.MainRealCore
import TM.Lib32Norm

open NetSem NetSem2 TM.System1

namespace TM

/-- **the attention clauses of contract v3**, word for word (rope_ok, attn_pick, attn_near, attn_zero of `Kernel.Ok3`) -/
structure AttnRules (K : Kernel) (base : ℝ) (m0 Tmax Pmax : ℕ) : Prop where
  rope_ok : ∀ {T H : ℕ} (x : Fin H → Fin T → HD m0 → B16) (a : Fin H) (p : Fin T), p.val < Pmax → (∀ f, (x a p f).fin) →
    (∀ f, |(x a p f).val| ≤ (2:ℝ) ^ (40:ℤ)) → ∀ f, |(K.rope x a p f).val - ropeR base (fun f => (x a p f).val) p f| ≤
      3 / 256 * (|(x a p (0, f.2)).val| + |(x a p (1, f.2)).val|) + (2:ℝ) ^ (-130:ℤ)
  attn_pick : ∀ {T H : ℕ} {κ : Type} [Fintype κ] (q k v : Fin H → Fin T → κ → B16), Fintype.card κ = 2 * m0 →
    Fintype.card κ ≤ 1024 → T ≤ Tmax →
    (∀ a j f, (q a j f).fin ∧ |(q a j f).val| ≤ (2:ℝ) ^ (40:ℤ)) → (∀ a j f, (k a j f).fin ∧ |(k a j f).val| ≤ (2:ℝ) ^ (40:ℤ)) →
    (∀ a j f, (v a j f).fin ∧ |(v a j f).val| ≤ (2:ℝ) ^ (100:ℤ)) →
    ∀ (a : Fin H) (p js : Fin T), js ≤ p → (∀ j ≤ p, ∑ f, |(q a p f).val * (k a j f).val| ≤ 4096 * Real.sqrt (Fintype.card κ)) →
    (∀ j ≤ p, j ≠ js → score (q a p) (k a j) + 200 ≤ score (q a p) (k a js)) →
    ∀ f, Nrm (v a js f) → (K.attn q k v a p f).fin ∧ (K.attn q k v a p f).val = (v a js f).val
  /-- attention returns a shared value to within one bf16 step (2^-7 relative) when every position within 200 of the top score carries
  that value vector (tested on A100, L4, Intel, all paths, flag False: largest error one step) -/
  attn_near : ∀ {T H : ℕ} {κ : Type} [Fintype κ] (q k v : Fin H → Fin T → κ → B16), Fintype.card κ = 2 * m0 →
    Fintype.card κ ≤ 1024 → T ≤ Tmax →
    (∀ a j f, (q a j f).fin ∧ |(q a j f).val| ≤ (2:ℝ) ^ (40:ℤ)) → (∀ a j f, (k a j f).fin ∧ |(k a j f).val| ≤ (2:ℝ) ^ (40:ℤ)) →
    (∀ a j f, (v a j f).fin ∧ |(v a j f).val| ≤ (2:ℝ) ^ (100:ℤ)) →
    ∀ (a : Fin H) (p js : Fin T), js ≤ p → (∀ j ≤ p, ∑ f, |(q a p f).val * (k a j f).val| ≤ 4096 * Real.sqrt (Fintype.card κ)) →
    (∀ j ≤ p, score (q a p) (k a j) ≤ score (q a p) (k a js)) →
    (∀ j ≤ p, score (q a p) (k a js) < score (q a p) (k a j) + 200 → ∀ f, v a j f = v a js f) →
    ∀ f, ((v a js f).val = 0 ∨ (2:ℝ) ^ (-100:ℤ) ≤ |(v a js f).val|) →
      (K.attn q k v a p f).fin ∧ |(K.attn q k v a p f).val - (v a js f).val| ≤ (2:ℝ) ^ (-7:ℤ) * |(v a js f).val| + (2:ℝ) ^ (-120:ℤ)
  /-- attention returns zero when every position within 200 of the top score has a zero value in that component (tested on A100, L4,
  Intel, all paths, flag False: never a nonzero result; A100 flash can return -0, so only the value is claimed) -/
  attn_zero : ∀ {T H : ℕ} {κ : Type} [Fintype κ] (q k v : Fin H → Fin T → κ → B16), Fintype.card κ = 2 * m0 →
    Fintype.card κ ≤ 1024 → T ≤ Tmax →
    (∀ a j f, (q a j f).fin ∧ |(q a j f).val| ≤ (2:ℝ) ^ (40:ℤ)) → (∀ a j f, (k a j f).fin ∧ |(k a j f).val| ≤ (2:ℝ) ^ (40:ℤ)) →
    (∀ a j f, (v a j f).fin ∧ |(v a j f).val| ≤ (2:ℝ) ^ (100:ℤ)) →
    ∀ (a : Fin H) (p js : Fin T), js ≤ p → (∀ j ≤ p, ∑ f, |(q a p f).val * (k a j f).val| ≤ 4096 * Real.sqrt (Fintype.card κ)) →
    (∀ j ≤ p, score (q a p) (k a j) ≤ score (q a p) (k a js)) →
    ∀ f, (∀ j ≤ p, score (q a p) (k a js) < score (q a p) (k a j) + 200 → (v a j f).val = 0) →
      (K.attn q k v a p f).fin ∧ (K.attn q k v a p f).val = 0

/-- **contract v3 from the library**: contract v2, the attention clauses, the library's rows and norms, the depth condition for
the long norms and the floor of the range give contract v3 (at eps = 10^-6, for norm lengths of at most 4096) -/
theorem ok3_of_lib {K : Kernel} {base : ℝ} {m0 Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ} {L : Chip.Lib}
    (hNs : ∀ n ∈ Ns, n ≤ 4096) (hOk2 : K.Ok2 (1 / 1000000) m0 Tmax Ws Ns) (hA : AttnRules K base m0 Tmax Pmax)
    (hL : TM.Lib32.LinLib K Ws) (hN : TM.Lib32.NormLib K L Ns) (hD : TM.Lib32.NormDepth K L 200 Ns)
    (hF : TM.Lib32.RmsFloor K Ns) : K.Ok3 (1 / 1000000) base m0 Tmax Pmax Ws Ns :=
  { toOk2 := hOk2
    rms_tight := TM.Lib32.rms_tight_of_lib hNs hN hD hF
    lin_exact24 := TM.Lib32.lin_exact24_of_lib hL
    rope_ok := hA.rope_ok
    attn_pick := hA.attn_pick
    attn_near := hA.attn_near
    attn_zero := hA.attn_zero
    lin_fp32 := TM.Lib32.lin_fp32_of_lib hL }

theorem normLens_le : ∀ n ∈ normLens dq mq, n ≤ 4096 := by
  intro n hn
  simp [normLens, dq, mq] at hn
  omega

/-- **the main theorem for the released file, up to lemma (V), with the library's statement in place of the sum and norm
clauses**: as `main_real_core`, where the kernel rules are replaced by contract v2, the attention clauses, `EqRowsW`, the
library's rows and norms (Chip.Lib32 for the library `L`), the depth condition for the norms of more than 200 entries (the
2560-entry norms) and the floor of the range -/
theorem main_real_core_lib32 (host : Net Vq dq Hq Gq mq Fq) (tf : TMFile)
    (hemb : ∀ t : Fin Vq, host.emb t = Models.Qwen3_4B.E t) (hgrp : host.grp = grp4)
    (htP : tf.parseL = TM.Parse.parseL)
    (htL : tf.lookL = [TM.Look.A10, TM.Look.P12.A11f, TM.Look.P12.A12f])
    (htA : tf.arithL = TM.Arith.arithL)
    (hmark : ∀ c : Fin dq, tf.rowE q4.MARK c = if c.val ∈ Q4.anchors then 16256#16 else 0#16)
    (hyes : tf.rowE q4.YES = Cert.rowE TM.Parse.PYES 2560)
    (hgiven : tf.rowE q4.GIVEN = Cert.rowE TM.Parse.PYES 2560)
    (hno : tf.rowE q4.NO = host.emb ⟨902, by decide⟩)
    (hV : LemmaV host 1000000 tf.rowH 260)
    (hP5 : TM.Parse.LemmaP5 TM.Parse.Sem.BsQ Models.Qwen3_4B.vq TM.Parse.Sem.parseQ)
    (hHZ : TM.Parse.HcolsZero TM.Parse.Sem.parseQ)
    (hGF : TM.Parse.GateFacts host tf.rowE)
    (hN : TM.Parse.HInst1.NumsAll)
    (hS8 : TM.Parse.SlotStepP TM.Parse.Data.L08.B TM.Parse.featL8 0 host tf.rowE)
    (hS9 : TM.Parse.SlotStepP TM.Parse.Data.L09.B TM.Parse.featL9 7 host tf.rowE)
    (h11 : TM.Look.P11 TM.Look.P12.A11f (TM.Look.llW TM.Look.P12.A11f))
    (K : Kernel) (hOk2 : K.Ok2 (1 / 1000000) mq 4096 (shapes Vq dq Hq Gq mq Fq) (normLens dq mq))
    (hAttn : AttnRules K 1000000 mq 4096 4096) (hEq : EqRowsW K (shapes Vq dq Hq Gq mq Fq) 4096)
    (L : Chip.Lib) (hLin : TM.Lib32.LinLib K (shapes Vq dq Hq Gq mq Fq))
    (hNorm : TM.Lib32.NormLib K L (normLens dq mq)) (hDepth : TM.Lib32.NormDepth K L 200 (normLens dq mq))
    (hFloor : TM.Lib32.RmsFloor K (normLens dq mq))
    (S : Sampler) (T0 : ℝ) (hS : SamplerRules S T0) (hT0 : 0 ≤ T0) (hgap : needGap T0 ≤ 260)
    {T : ℕ} (ts : Fin T → Fin Vq) (hts : Domain q4 S T0 ((fullPass host q4 1000000).logits K tf.file) ts)
    (p q : Fin T) (hp : ts p = q4.MARK) (hq : q.val = p.val + 1) (hyq : ts q = q4.YES) :
    (ifaceSystem TM.Parse.Sem.parseQ).check (recordsBefore q4 ts p.val) (lineAt q4 ts p.val) = .yes ∧
      ∀ env : Nm → ℕ, (ifaceSystem TM.Parse.Sem.parseQ).GivensHold (recordsBefore q4 ts p.val) env →
        (ifaceSystem TM.Parse.Sem.parseQ).meaning (recordsBefore q4 ts p.val) (lineAt q4 ts p.val) env :=
  main_real_core host tf hemb hgrp htP htL htA hmark hyes hgiven hno hV hP5 hHZ hGF hN hS8 hS9 h11 K
    ⟨ok3_of_lib normLens_le hOk2 hAttn hLin hNorm hDepth hFloor, hEq⟩ S T0 hS hT0 hgap ts hts p q hp hq hyq

end TM
