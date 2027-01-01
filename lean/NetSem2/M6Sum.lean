/-
NetSem2.M6Sum: what "an M6 sum-design block is RIGHT" claims, and the generic assembly (no data).

An M6 block is one added layer A in front of the original layers and a new input row `mrow` for the marker token mk (NetSem.Net.edit).
The sum design (code/m6/blockkit_v2.py): head k of the block reads the token at distance dist k before the marker, which must lie in
the domain of its value table val k; the block writes the answer for S = the sum of the n values.
* `SumClaim`: on every text of at most L tokens with exactly one marker, at position p, whose token at distance dist k is in the
  domain of val k (value vs k), the patched network gives ans (S) the strictly largest logit at p, all logits finite.
* `Kernel.EqRows`: the contract clause "identical weight rows give identical outputs in one call" (lin_eq_rows; tested:
  0 of 2.1e11 differ on A100, L4, Intel; results/contract3/REPORT.md section 5f).  Kept as a separate hypothesis.
* `IMk`: the facts at the marker that the block's own proof gives: after the block the marker row is finite and at most X in size,
  exactly u_c 2^eZ where u_c /= 0 and at most Y in size where u_c = 0.
* `sum_of_marker`: SumClaim from IMk at the marker, the block's silence at every other position, bounded original rows, and the
  survival of every answer vector through the original layers.
-/
import NetSem2.M3Spec
import NetSem.Orig

open NetSem

namespace NetSem

/-- **lin_eq_rows**: in one call of the matrix product, two identical weight rows give identical outputs -/
def Kernel.EqRows (K : Kernel) : Prop :=
  ∀ {T : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] (w : ι → κ → B16) (x : Fin T → κ → B16) (p : Fin T) (i i' : ι),
    w i = w i' → K.lin w x p i = K.lin w x p i'

end NetSem

namespace NetSem2.M6

variable {V d H G m F : ℕ}

/-- the input rows of the edited network on the text `ts`: the marker row at the marker, the original rows elsewhere -/
def rowsIn (mk : Fin V) (mrow : Fin d → B16) (E : Fin V → Fin d → B16) {T : ℕ} (ts : Fin T → Fin V) : Fin T → Fin d → B16 :=
  fun q => if ts q = mk then mrow else E (ts q)

/-- the rows after the added layer -/
def rowsB (K : Kernel) (grp : Fin H → Fin G) (A : Layer d H G m F) (mk : Fin V) (mrow : Fin d → B16) (E : Fin V → Fin d → B16)
    {T : ℕ} (ts : Fin T → Fin V) : Fin T → Fin d → B16 :=
  K.layer grp A (rowsIn mk mrow E ts)

/-- the logits of the edited network are the original tail applied to the rows after the added layer -/
theorem logits_edit2 (K : Kernel) (N : Net V d H G m F) (A : Layer d H G m F) (mk : Fin V) (mrow : Fin d → B16) {T : ℕ}
    (ts : Fin T → Fin V) : K.logits (N.edit A mk mrow) ts = K.tail N (rowsB K N.grp A mk mrow N.emb ts) := rfl

/-- the texts the claim speaks about: at most L tokens, the marker at p and nowhere else, the token at distance dist k before the
marker in the domain of val k with value vs k -/
def SumText (mk : Fin V) {n : ℕ} (dist : Fin n → ℕ) (val : Fin n → Fin V → Option ℤ) (L : ℕ) {T : ℕ} (ts : Fin T → Fin V) (p : Fin T)
    (vs : Fin n → ℤ) : Prop :=
  T ≤ L ∧ ts p = mk ∧ (∀ j, j ≠ p → ts j ≠ mk) ∧
    ∀ k, ∃ hk : dist k ≤ p.val, val k (ts ⟨p.val - dist k, by have := p.isLt; omega⟩) = some (vs k)

/-- **M6, sum design**: the block's answer for the sum of the values read has the strictly largest logit at the marker -/
def SumClaim (K : Kernel) (N' : Net V d H G m F) (mk : Fin V) {n : ℕ} (dist : Fin n → ℕ) (val : Fin n → Fin V → Option ℤ)
    (ans : ℤ → Fin V) (L : ℕ) : Prop :=
  ∀ (T : ℕ) (ts : Fin T → Fin V) (p : Fin T) (vs : Fin n → ℤ), SumText mk dist val L ts p vs →
    ∀ t, t ≠ ans (∑ k, vs k) → (K.logits N' ts p t).fin ∧ (K.logits N' ts p (ans (∑ k, vs k))).fin ∧
      (K.logits N' ts p t).val < (K.logits N' ts p (ans (∑ k, vs k))).val

/-- the facts at the marker: after the block the marker row is finite and at most X in size, exactly u_c 2^eZ where u_c /= 0, at
most Y in size where u_c = 0 -/
def IMk (K : Kernel) (grp : Fin H → Fin G) (A : Layer d H G m F) (mk : Fin V) (mrow : Fin d → B16) (E : Fin V → Fin d → B16)
    {T : ℕ} (ts : Fin T → Fin V) (p : Fin T) (u : Fin d → ℤ) (eZ : ℤ) (X Y : ℝ) : Prop :=
  (∀ c, (rowsB K grp A mk mrow E ts p c).fin ∧ |(rowsB K grp A mk mrow E ts p c).val| ≤ X) ∧
  (∀ c, u c ≠ 0 → (rowsB K grp A mk mrow E ts p c).val = (u c : ℝ) * (2:ℝ) ^ eZ) ∧
  (∀ c, u c = 0 → |(rowsB K grp A mk mrow E ts p c).val| ≤ Y)

/-- **the attention fact at the marker** (the target of the exact digit reading): every column c of the attention part of the added
layer at the marker is finite, with value sgn c * S, where S is the sum of the values read by the heads and sgn c is the block's
signal weight of column c (sign(v_c) 2^e_c U on the signal columns of the kit, 0 on every other column).  With the marker row this
gives the row after attention (`res` with the marker row, exact), the input of the MLP at the marker. -/
def IAm (K : Kernel) (grp : Fin H → Fin G) (A : Layer d H G m F) (mk : Fin V) (mrow : Fin d → B16) (E : Fin V → Fin d → B16)
    {T : ℕ} (ts : Fin T → Fin V) (p : Fin T) (sgn : Fin d → ℝ) (S : ℤ) : Prop :=
  ∀ c, (K.attnPart grp A (rowsIn mk mrow E ts) p c).fin ∧ (K.attnPart grp A (rowsIn mk mrow E ts) p c).val = sgn c * S

/-- the attention fact on every text the claim speaks about (the hypothesis the MLP side takes; proved per block) -/
def IAmAll (K : Kernel) (grp : Fin H → Fin G) (A : Layer d H G m F) (mk : Fin V) (mrow : Fin d → B16) (E : Fin V → Fin d → B16)
    {n : ℕ} (dist : Fin n → ℕ) (val : Fin n → Fin V → Option ℤ) (L : ℕ) (sgn : Fin d → ℝ) : Prop :=
  ∀ (T : ℕ) (ts : Fin T → Fin V) (p : Fin T) (vs : Fin n → ℤ), SumText mk dist val L ts p vs →
    IAm K grp A mk mrow E ts p sgn (∑ k, vs k)

/-- **Assembly**: SumClaim from the facts at the marker (`hIM`), the silence of the block at every other position (`hsil`), the
bound on the original rows (`hE`) and the survival of the answer vector of every answer (`hsurv`). -/
theorem sum_of_marker (K : Kernel) (N : Net V d H G m F) (A : Layer d H G m F) (mk : Fin V) (mrow : Fin d → B16) {n : ℕ}
    (dist : Fin n → ℕ) (val : Fin n → Fin V → Option ℤ) (ans : ℤ → Fin V) (L : ℕ) (U : Fin V → Fin d → ℤ) (eZ : ℤ) (X Y : ℝ)
    (hsil : ∀ (T : ℕ) (ts : Fin T → Fin V) (p : Fin T) (vs : Fin n → ℤ), SumText mk dist val L ts p vs →
      ∀ j, j ≠ p → rowsB K N.grp A mk mrow N.emb ts j = N.emb (ts j))
    (hE : ∀ t, t ≠ mk → ∀ c, (N.emb t c).fin ∧ |(N.emb t c).val| ≤ X)
    (hIM : ∀ (T : ℕ) (ts : Fin T → Fin V) (p : Fin T) (vs : Fin n → ℤ), SumText mk dist val L ts p vs →
      IMk K N.grp A mk mrow N.emb ts p (U (ans (∑ k, vs k))) eZ X Y)
    (hsurv : ∀ (T : ℕ) (x : Fin T → Fin d → B16) (p : Fin T) (vs : Fin n → ℤ), T ≤ L →
      Held x p (U (ans (∑ k, vs k))) eZ X Y → ∀ t, t ≠ ans (∑ k, vs k) →
        (K.tail N x p t).fin ∧ (K.tail N x p (ans (∑ k, vs k))).fin ∧ (K.tail N x p t).val < (K.tail N x p (ans (∑ k, vs k))).val) :
    SumClaim K (N.edit A mk mrow) mk dist val ans L := by
  intro T ts p vs hS t ht
  rw [logits_edit2]
  obtain ⟨hall, hon, hoff⟩ := hIM T ts p vs hS
  have hall' : ∀ j c, (rowsB K N.grp A mk mrow N.emb ts j c).fin ∧ |(rowsB K N.grp A mk mrow N.emb ts j c).val| ≤ X := by
    intro j c
    by_cases hj : j = p
    · subst hj
      exact hall c
    · rw [hsil T ts p vs hS j hj]
      exact hE (ts j) (hS.2.2.1 j hj) c
  have hH : Held (rowsB K N.grp A mk mrow N.emb ts) p (U (ans (∑ k, vs k))) eZ X Y := ⟨hall', hon, hoff⟩
  exact hsurv T _ p vs hS.1 hH t ht

end NetSem2.M6
