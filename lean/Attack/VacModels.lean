/-
Vacuity check of TM/Statement.lean, elaborated against version 0.3 (sha256 7d10f516...); the attack itself read version 0.1
(sha256 ef975dc2...).  Independent reader's file, not part of the statement.

(1) The kernel side of the machine rules has a model: a kernel that meets contract v3 (`Kernel.Ok3`) for every choice of
    its parameters with the statement's norm constant 10^-6, and EqRowsW, hence version 0.3's `KernelRules`; it also has the
    joint paper's row locality (RowLocalW).  Nearest rounding of the exact value for add, mul, lin, rms and rope, +0 for an
    exact zero sum, SiLU 0 strictly between -128 and 128, and hard-max attention (the value of a position with the largest
    score).  Every look-up or gate lemma must therefore hold for this kernel too: a proof may use only the clauses.
(2) Two illustrations: the compiler abstraction reduces to obligations on one rule system (the compiler that accepts
    exactly R is correct as soon as R and c meet them); a rule system whose meaning is "the checker says YES" is sound
    for every checker, so `R.Sound` alone carries no truth.
-/
import TM.Statement

open NetSem NetSem2 TM

namespace Vac

/-! ## Nearest rounding and a largest score exist -/

theorem fin_zero16 : B16.fin (0#16) := by decide

theorem exists_near (t : ℝ) : ∃ r : B16, B16.IsRound t r := by
  classical
  let s : Finset B16 := ((Finset.univ : Finset (Fin (2 ^ 16))).image BitVec.ofFin).filter fun b => b.fin
  have hmem : ∀ b : B16, b.fin → b ∈ s := fun b hb =>
    Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨b.toFin, Finset.mem_univ _, rfl⟩, hb⟩
  obtain ⟨r, hr, hmin⟩ := s.exists_min_image (fun b => |t - b.val|) ⟨0#16, hmem _ fin_zero16⟩
  exact ⟨r, (Finset.mem_filter.mp hr).2, fun b hb => hmin b (hmem b hb)⟩

/-- a nearest finite bfloat16 to t -/
noncomputable def near (t : ℝ) : B16 := Classical.choose (exists_near t)

theorem near_round (t : ℝ) : B16.IsRound t (near t) := Classical.choose_spec (exists_near t)

theorem round_zero : B16.IsRound 0 0#16 :=
  ⟨fin_zero16, fun b _ => by rw [val_zero16]; simp⟩

theorem exists_top {T : ℕ} (sc : Fin T → ℝ) (p : Fin T) :
    ∃ j : Fin T, j ≤ p ∧ ∀ i : Fin T, i ≤ p → sc i ≤ sc j := by
  classical
  obtain ⟨j, hj, hmax⟩ := (Finset.univ.filter fun i : Fin T => i ≤ p).exists_max_image sc
    ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_refl p⟩⟩
  exact ⟨j, (Finset.mem_filter.mp hj).2, fun i hi => hmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)⟩

/-- a position at or before p with the largest score -/
noncomputable def top {T : ℕ} (sc : Fin T → ℝ) (p : Fin T) : Fin T := Classical.choose (exists_top sc p)

theorem top_spec {T : ℕ} (sc : Fin T → ℝ) (p : Fin T) :
    top sc p ≤ p ∧ ∀ i : Fin T, i ≤ p → sc i ≤ sc (top sc p) :=
  Classical.choose_spec (exists_top sc p)

/-- the exact rotation is at most the sum of the sizes of its pair -/
theorem ropeR_abs (base : ℝ) {m : ℕ} (x : HD m → ℝ) (p : ℕ) (f : HD m) :
    |ropeR base x p f| ≤ |x (0, f.2)| + |x (1, f.2)| := by
  have hc := Real.abs_cos_le_one ((p : ℝ) * theta base m f.2)
  have hs := Real.abs_sin_le_one ((p : ℝ) * theta base m f.2)
  have h0c : |x (0, f.2) * Real.cos ((p : ℝ) * theta base m f.2)| ≤ |x (0, f.2)| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hc
  have h1s : |x (1, f.2) * Real.sin ((p : ℝ) * theta base m f.2)| ≤ |x (1, f.2)| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hs
  have h1c : |x (1, f.2) * Real.cos ((p : ℝ) * theta base m f.2)| ≤ |x (1, f.2)| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hc
  have h0s : |x (0, f.2) * Real.sin ((p : ℝ) * theta base m f.2)| ≤ |x (0, f.2)| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hs
  simp only [ropeR]
  split_ifs
  · obtain ⟨h1, h2⟩ := abs_le.mp h0c
    obtain ⟨h3, h4⟩ := abs_le.mp h1s
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · obtain ⟨h1, h2⟩ := abs_le.mp h1c
    obtain ⟨h3, h4⟩ := abs_le.mp h0s
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-! ## The model kernel -/

noncomputable def kAdd {I : Type} (x y : I → B16) (i : I) : B16 :=
  if (x i).val + (y i).val = 0 then 0#16 else near ((x i).val + (y i).val)

noncomputable def kSilu {I : Type} (x : I → B16) (i : I) : B16 :=
  if (x i).val ≤ -128 then 0#16 else if 128 ≤ (x i).val then x i else 0#16

noncomputable def kRope (base : ℝ) {T H m : ℕ} (x : Fin H → Fin T → HD m → B16) (a : Fin H) (p : Fin T) (f : HD m) : B16 :=
  near (ropeR base (fun g => (x a p g).val) p.val f)

noncomputable def kAttn {T H : ℕ} {κ : Type} [Fintype κ] (q k v : Fin H → Fin T → κ → B16) (a : Fin H) (p : Fin T)
    (f : κ) : B16 :=
  v a (top (fun j => score (q a p) (k a j)) p) f

noncomputable def kLin {T : ℕ} {ι κ : Type} [Fintype κ] (w : ι → κ → B16) (x : Fin T → κ → B16) (p : Fin T) (i : ι) : B16 :=
  near (∑ j, (w i j).val * (x p j).val)

noncomputable def kRms {I κ : Type} [Fintype κ] (x : I → κ → B16) (i : I) (c : κ) : B16 :=
  near ((x i c).val / rho (1 / 1000000) (x i))

noncomputable def kMul {I : Type} (x y : I → B16) (i : I) : B16 := near ((x i).val * (y i).val)

noncomputable def modelK (base : ℝ) : Kernel where
  lin := kLin
  rms := kRms
  mul := kMul
  add := kAdd
  silu := kSilu
  rope := kRope base
  attn := kAttn

theorem rope_bound (base : ℝ) {T H m : ℕ} (x : Fin H → Fin T → HD m → B16) (a : Fin H) (p : Fin T)
    (hb : ∀ f, |(x a p f).val| ≤ (2:ℝ) ^ (40:ℤ)) (f : HD m) :
    (kRope base x a p f).fin ∧
    |(kRope base x a p f).val - ropeR base (fun g => (x a p g).val) p.val f| ≤
      (|(x a p (0, f.2)).val| + |(x a p (1, f.2)).val|) / 256 + (2:ℝ) ^ (-134:ℤ) ∧
    |ropeR base (fun g => (x a p g).val) p.val f| ≤ |(x a p (0, f.2)).val| + |(x a p (1, f.2)).val| := by
  have hR : |ropeR base (fun g => (x a p g).val) p.val f| ≤ |(x a p (0, f.2)).val| + |(x a p (1, f.2)).val| :=
    ropeR_abs base (fun g => (x a p g).val) p.val f
  have hr := near_round (ropeR base (fun g => (x a p g).val) p.val f)
  have h0 := hb (0, f.2)
  have h1 := hb (1, f.2)
  have hsm : |ropeR base (fun g => (x a p g).val) p.val f| ≤ (2:ℝ) ^ (120:ℤ) := by
    have : (2:ℝ) ^ (40:ℤ) + (2:ℝ) ^ (40:ℤ) ≤ (2:ℝ) ^ (120:ℤ) := by norm_num
    linarith
  have he := hr.err hsm
  refine ⟨hr.1, ?_, hR⟩
  show |(near (ropeR base (fun g => (x a p g).val) p.val f)).val - ropeR base (fun g => (x a p g).val) p.val f| ≤ _
  linarith

theorem modelK_ok3 (base : ℝ) (m0 Tmax Pmax : ℕ) (Ws : Finset (ℕ × ℕ)) (Ns : Finset ℕ) :
    (modelK base).Ok3 (1 / 1000000) base m0 Tmax Pmax Ws Ns where
  add_ok := by
    intro I x y i _ _ _
    show B16.IsRound _ (kAdd x y i)
    unfold kAdd
    split_ifs with h
    · rw [h]; exact round_zero
    · exact near_round _
  add_pz := by
    intro I x y i hx _ hy
    show kAdd x y i = 0#16
    unfold kAdd
    rw [ite_eq_left (show (x i).val + (y i).val = 0 by simp [hx, val_zero16, hy])]
  mul_ok := by
    intro I x y i _ _ _
    exact near_round _
  lin_ok := by
    intro T ι κ _ _ w x p i _ _ _ _
    refine ⟨∑ j, (w i j).val * (x p j).val, ⟨?_, fun h => Finset.sum_eq_zero fun j _ => h j,
      fun _ _ _ _ _ => rfl⟩, near_round _⟩
    rw [sub_self, abs_zero]
    positivity
  rms_ok := by
    intro I κ _ x i _ _ _ c
    exact ⟨(x i c).val / rho (1 / 1000000) (x i), by rw [sub_self, abs_zero]; positivity, near_round _⟩
  silu_neg := by
    intro I x i _ h
    show (kSilu x i).fin ∧ (kSilu x i).val = 0
    unfold kSilu
    rw [ite_eq_left h]
    exact ⟨fin_zero16, val_zero16⟩
  silu_zero := by
    intro I x i _ h
    show (kSilu x i).fin ∧ (kSilu x i).val = 0
    unfold kSilu
    rw [ite_eq_right (show ¬ ((x i).val ≤ -128) by rw [h]; norm_num),
      ite_eq_right (show ¬ ((128 : ℝ) ≤ (x i).val) by rw [h]; norm_num)]
    exact ⟨fin_zero16, val_zero16⟩
  silu_pos := by
    intro I x i hf h
    show (kSilu x i).fin ∧ (kSilu x i).val = (x i).val
    unfold kSilu
    rw [ite_eq_right (show ¬ ((x i).val ≤ -128) by linarith), ite_eq_left h]
    exact ⟨hf, rfl⟩
  silu_bd := by
    intro I x i hf
    show (kSilu x i).fin ∧ |(kSilu x i).val| ≤ |(x i).val| + 1
    unfold kSilu
    split_ifs
    · exact ⟨fin_zero16, by rw [val_zero16, abs_zero]; positivity⟩
    · exact ⟨hf, by linarith⟩
    · exact ⟨fin_zero16, by rw [val_zero16, abs_zero]; positivity⟩
  rope_bd := by
    intro T H m x a p _ hb f
    obtain ⟨hfin, he, hR⟩ := rope_bound base x a p hb f
    refine ⟨hfin, ?_⟩
    show |(kRope base x a p f).val| ≤ _
    have ht := abs_sub_abs_le_abs_sub (kRope base x a p f).val (ropeR base (fun g => (x a p g).val) p.val f)
    have hp : (2:ℝ) ^ (-134:ℤ) ≤ (2:ℝ) ^ (-130:ℤ) := by norm_num
    have hS : 0 ≤ |(x a p (0, f.2)).val| + |(x a p (1, f.2)).val| := by positivity
    linarith
  attn_bd := by
    intro T H κ _ q k v _ _ _ _ _ hv a p f B hB
    obtain ⟨hle, _⟩ := top_spec (fun j => score (q a p) (k a j)) p
    have h1 := hB _ hle
    have h0 : 0 ≤ B := le_trans (abs_nonneg _) h1
    refine ⟨(hv a _ f).1, ?_⟩
    show |(v a (top (fun j => score (q a p) (k a j)) p) f).val| ≤ 2 * B
    linarith
  rms_tight := by
    intro I κ _ x i _ _ _ c _
    exact ⟨(x i c).val / rho (1 / 1000000) (x i), by rw [sub_self, abs_zero]; positivity, near_round _⟩
  lin_exact24 := by
    intros
    exact near_round _
  rope_ok := by
    intro T H x a p _ _ hb f
    obtain ⟨_, he, hR⟩ := rope_bound base x a p hb f
    show |(kRope base x a p f).val - ropeR base (fun g => (x a p g).val) p.val f| ≤ _
    have hp : (2:ℝ) ^ (-134:ℤ) ≤ (2:ℝ) ^ (-130:ℤ) := by norm_num
    have hS : 0 ≤ |(x a p (0, f.2)).val| + |(x a p (1, f.2)).val| := by positivity
    linarith
  attn_pick := by
    intro T H κ _ q k v _ _ _ _ _ hv a p js hjs _ hlead f _
    obtain ⟨hle, hmax⟩ := top_spec (fun j => score (q a p) (k a j)) p
    have heq : top (fun j => score (q a p) (k a j)) p = js := by
      by_contra hne
      have h1 := hlead _ hle hne
      have h2 : score (q a p) (k a js) ≤ score (q a p) (k a (top (fun j => score (q a p) (k a j)) p)) :=
        hmax js hjs
      linarith
    show (kAttn q k v a p f).fin ∧ (kAttn q k v a p f).val = (v a js f).val
    unfold kAttn
    rw [heq]
    exact ⟨(hv a js f).1, rfl⟩
  attn_near := by
    intro T H κ _ q k v _ _ _ _ _ hv a p js hjs _ _ hsame f _
    obtain ⟨hle, hmax⟩ := top_spec (fun j => score (q a p) (k a j)) p
    have h2 : score (q a p) (k a js) ≤ score (q a p) (k a (top (fun j => score (q a p) (k a j)) p)) :=
      hmax js hjs
    have h3 := hsame _ hle (by linarith) f
    show (kAttn q k v a p f).fin ∧ |(kAttn q k v a p f).val - (v a js f).val| ≤ _
    unfold kAttn
    rw [h3, sub_self, abs_zero]
    exact ⟨(hv a js f).1, by positivity⟩
  attn_zero := by
    intro T H κ _ q k v _ _ _ _ _ hv a p js hjs _ _ f hzero
    obtain ⟨hle, hmax⟩ := top_spec (fun j => score (q a p) (k a j)) p
    have h2 : score (q a p) (k a js) ≤ score (q a p) (k a (top (fun j => score (q a p) (k a j)) p)) :=
      hmax js hjs
    exact ⟨(hv a _ f).1, hzero _ hle (by linarith)⟩
  lin_fp32 := by
    intro T ι κ _ _ w x p i _ _ _ _ _
    refine ⟨∑ j, (w i j).val * (x p j).val, ?_, near_round _⟩
    rw [sub_self, abs_zero]
    positivity

/-- the model meets the statement's EqRowsW (version 0.3: a clause of `KernelRules`) -/
theorem modelK_eqRows (base : ℝ) (Ws : Finset (ℕ × ℕ)) (Tmax : ℕ) : TM.EqRowsW (modelK base) Ws Tmax := by
  intro T ι κ _ _ w x p i i' _ _ h
  show kLin w x p i = kLin w x p i'
  unfold kLin
  rw [h]

/-- **the statement's kernel rules (version 0.3: contract v3 and EqRowsW) have a model**, for every host and every rotary
base: `KernelRules` is not empty, so the look-up and gate lemmas, which quantify over the kernels that meet it, are not
vacuously true -/
theorem kernelRules_model {V d H G m F : ℕ} (base : ℝ) (host : Net V d H G m F) :
    TM.KernelRules (modelK base) base host :=
  ⟨modelK_ok3 base _ _ _ _ _, modelK_eqRows base _ _⟩

theorem kernelRules_nonempty {V d H G m F : ℕ} (base : ℝ) (host : Net V d H G m F) :
    ∃ K : Kernel, TM.KernelRules K base host :=
  ⟨modelK base, kernelRules_model base host⟩

/-- **one sampler and one kernel meet all the machine rules at once**: the statement's model sampler (version 0.3,
`rnSampler`, rules S1 to S7) and the model kernel (contract v3 and EqRowsW) -/
theorem machine_rules_nonempty {V d H G m F : ℕ} (base T0 : ℝ) (host : Net V d H G m F) :
    ∃ (S : Sampler) (K : Kernel), SamplerRules S T0 ∧ KernelRules K base host :=
  ⟨rnSampler, modelK base, rnSampler_rules T0, kernelRules_model base host⟩

/-- rule S0 for the model sampler: a token drawn by inverse transform sampling (uniform number u >= 0) from its probabilities
at a temperature of the claim is one the sampler can take -/
theorem draw_canTake {V : ℕ} {T0 : ℝ} {θ : F32} (hθ : Temp T0 θ) (z : Fin V → B16) {u : ℝ} (hu : 0 ≤ u) {t : Fin V}
    (h : Draws (fun s => (rnSampler.probs θ z s).val) u t) : CanTake rnSampler T0 z t :=
  Or.inl ⟨θ, hθ, draws_ne_zero hu h⟩

/-- the joint paper's row locality (VC.Statement `RowLocalW`, needed for "nothing else changes") holds for the model too -/
theorem modelK_rowLocal (base : ℝ) {T : ℕ} {ι κ : Type} [Fintype κ] (w w' : ι → κ → B16) (x : Fin T → κ → B16)
    (p : Fin T) (i : ι) (h : w i = w' i) : (modelK base).lin w x p i = (modelK base).lin w' x p i := by
  show kLin w x p i = kLin w' x p i
  unfold kLin
  rw [h]

/-! ## The compiler abstraction reduces to obligations on one rule system -/

section Compiler

variable {V d H G m F : ℕ} {Name Val Env : Type} [DecidableEq Name]

/-- the compiler that accepts exactly the rule system R and returns c for it -/
noncomputable def single (R : RuleSystem V Name Val Env) (c : Compiled V d H G m F Val) :
    Compiler V d H G m F Name Val Env := by
  classical
  exact ⟨fun R' => if R' = R then some c else none⟩

omit [DecidableEq Name] in
theorem single_compile {R R' : RuleSystem V Name Val Env} {c c' : Compiled V d H G m F Val}
    (h : (single R c).compile R' = some c') : R' = R ∧ c' = c := by
  classical
  by_cases hR : R' = R
  · subst hR
    have e : (single R' c).compile R' = some c := by unfold single; simp
    rw [e] at h
    exact ⟨rfl, (Option.some.inj h).symm⟩
  · have e : (single R c).compile R' = none := by unfold single; simp [hR]
    rw [e] at h
    simp at h

/-- `Compiler.Correct` is met by the one-system compiler as soon as R and c meet the four obligations: the words "for
every rule system that the compiler accepts" add nothing to the statement for one rule system and one file -/
theorem single_correct {Fm : TM.Format V} {pass : Pass V d H G m F} (R : RuleSystem V Name Val Env)
    (c : Compiled V d H G m F Val) (h1 : R.ByName) (h2 : R.DefinesOnce)
    (h3 : ∀ K : Kernel, pass.rules K → ∀ (T : ℕ) (ts : Fin T → Fin V), Shape Fm ts →
      ∀ p : Fin T, ts p = Fm.MARK → R.Made (recordsBefore Fm ts p.val) → LookUpsRight Fm pass K R c ts p)
    (h4 : ∀ K : Kernel, pass.rules K → ∀ (T : ℕ) (ts : Fin T → Fin V), Shape Fm ts →
      ∀ p : Fin T, ts p = Fm.MARK → R.Made (recordsBefore Fm ts p.val) → LookUpsRight Fm pass K R c ts p →
        Decides (pass.logits K c.file ts p)
          (Fm.tok (R.check (recordsBefore Fm ts p.val) (lineAt Fm ts p.val))) c.gap) :
    (single R c).Correct Fm pass := by
  refine ⟨fun R' c' h => ?_, fun R' c' h => ?_, fun R' c' h => ?_, fun R' c' h => ?_⟩
  · obtain ⟨rfl, rfl⟩ := single_compile h; exact h1
  · obtain ⟨rfl, rfl⟩ := single_compile h; exact h2
  · obtain ⟨rfl, rfl⟩ := single_compile h; exact h3
  · obtain ⟨rfl, rfl⟩ := single_compile h; exact h4

end Compiler

/-! ## Soundness alone carries no truth -/

/-- a rule system whose meaning is "the checker says YES" is sound, whatever the checker does -/
theorem sound_of_meaning_is_check {V : ℕ} {Name Val Env : Type}
    (ck : List (TM.Record V) → List (Fin V) → TM.Verdict)
    (df : List (Fin V) → Option (Name × Val)) (us : List (Fin V) → List Name) :
    (⟨ck, fun rs l _ => ck rs l = .yes, df, us⟩ : RuleSystem V Name Val Env).Sound :=
  fun _ _ _ _ h _ => h

end Vac

#print axioms Vac.kernelRules_model
#print axioms Vac.kernelRules_nonempty
#print axioms Vac.machine_rules_nonempty
#print axioms Vac.draw_canTake
#print axioms Vac.modelK_rowLocal
#print axioms Vac.single_correct
#print axioms Vac.sound_of_meaning_is_check
