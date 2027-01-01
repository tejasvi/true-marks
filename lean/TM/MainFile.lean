/-
TM.MainFile: the main theorem for System 1 and the true-marks file on Qwen3-4B.  It is Statement.lean's `main` with the
concrete compiler `compiler1`, whose specification `TM.glueCorrect` proves from the host facts, the four lemmas of the layer
groups and the facts of System 1.  What remains open for the real file is exactly the list of hypotheses of `main_file`
(HYPOTHESES.md).
-/
import TM.Glue

open NetSem NetSem2 TM.System1

namespace TM

variable {Env : Type}

/-- the compiler of System 1 accepts System 1, with the compiled file -/
theorem compile1_self (R1 : RuleSystem Vq Nm ℕ Env) (tf : TMFile) (g : ℝ) :
    (compiler1 R1 tf g).compile R1 = some (compiled1 tf g) := by
  unfold compiler1
  simp

/-- **THE MAIN THEOREM FOR THE TRUE-MARKS FILE** (one full pass over the text for each new token).  For a rule system R1 with
the facts of System 1 for the parse `parse`, and sound; the file tf on the host, with the host facts and the four lemmas of its
layer groups ((P), (L), (G), (V) with the gap g); every kernel that meets the machine's kernel rules; every sampler that meets
the sampler rules up to the temperature T0, with g at least the gap they need; every text of at most 4,096 tokens with no new
token among its first 32 positions in which every new token is one the sampler can take from the file's logits at its place;
and every mark p in it with YES directly after it: the checker approves the line of p from the records before p, and the line
is true, given that the givens are as written. -/
theorem main_file (host : Net Vq dq Hq Gq mq Fq) (base : ℝ) (parse : List (Fin Vq) → Option (Line Nm))
    (R1 : RuleSystem Vq Nm ℕ Env) (tf : TMFile) (g : ℝ)
    (hH : HostFacts host tf.rowE) (hP : LemmaP host base parse tf.parseL tf.rowE)
    (hL : LemmaL host base parse R1 tf.lookL tf.rowE) (hG : LemmaG host base parse R1 tf.arithL tf.rowE)
    (hV : LemmaV host base tf.rowH g) (hS1 : System1Facts parse R1) (hR : R1.Sound)
    (K : Kernel) (hK : KernelRules K base host)
    (S : Sampler) (T0 : ℝ) (hS : SamplerRules S T0) (hT0 : 0 ≤ T0) (hgap : needGap T0 ≤ g)
    {T : ℕ} (ts : Fin T → Fin Vq) (hts : Domain q4 S T0 ((fullPass host q4 base).logits K tf.file) ts)
    (p q : Fin T) (hp : ts p = q4.MARK) (hq : q.val = p.val + 1) (hyes : ts q = q4.YES) :
    R1.check (recordsBefore q4 ts p.val) (lineAt q4 ts p.val) = .yes ∧
      ∀ env : Env, R1.GivensHold (recordsBefore q4 ts p.val) env →
        R1.meaning (recordsBefore q4 ts p.val) (lineAt q4 ts p.val) env :=
  main (compiler1 R1 tf g) (glueCorrect host base parse R1 tf g hH hP hL hG hV hS1) R1 hR (compiled1 tf g)
    (compile1_self R1 tf g) K hK S T0 hS hT0 hgap ts hts p q hp hq hyes

end TM
