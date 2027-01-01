/-
TM.Arith.Role14: the role link of layer 14 (piece (a) of lemma G). At codes y in their ranges (`Range14`), the tables of
layer 14 write exactly A2's outputs: for every column o, the sum over the tables of `tabSum (-14) T y o` is
`LinZ.coef (a2list y) o` (`role14`).
* `D14`: the families of the tables, each with its output column, function, argument blocks and kill form: the product test
  (modulus i, x_B code k), the sum test i, LT (pair p, group g), GT g, EQ, the cut j; `desc14` lists them in the order of
  the layer, `D14.val` is what each writes (the summands of TM.Arith.Spec's A2 outputs).
* `match14_len`, `match14`, `fam14`: the kernel checks that the tables of layer 14 are these families, one by one.
* `r14_tab_val`: a table that matches its family writes [o = its column] times the family's value (`table_on`; for a
  product test, the kill form is 0 exactly when the x_B bits spell k).
* `r14_sum_zip`, `r14_desc_sum`: summed over the tables, that is A2's output at o.
* `On14`, `layer14_on`: the same from the tables' own domain facts (every block holds, every kill column is 0 or 1), the form
  lemma G's assembly uses; `on14_of_range`: `Range14` gives `On14`.
-/
import TM.Arith.TableOut
import TM.Arith.Spec
import TM.Arith.Data.A14
import TM.Arith.Data.Ok14

open scoped BigOperators

namespace TM.Arith

open TM.Arith.Data

deriving instance DecidableEq for Fn
deriving instance DecidableEq for ArgBlock

/-! ### The families -/

/-- the families of the tables of layer 14 -/
inductive D14
  | tp (i k : ℕ)
  | ts (i : ℕ)
  | lt (p g : ℕ)
  | gt (g : ℕ)
  | eq
  | cut (j : ℕ)

/-- the columns (lt, eq) of comparison pair p: (V2, s2), (V1, s2), (s0, s1) -/
def r14cmp (p : ℕ) : List (ℕ × ℕ) := [colCmpV2s2, colCmpV1s2, colCmps0s1].getD p []
def r14ltc (p g : ℕ) : ℕ := ((r14cmp p).getD g (0, 0)).1
def r14eqc (p g : ℕ) : ℕ := ((r14cmp p).getD g (0, 0)).2
/-- the output column of LT of pair p -/
def r14ltOut (p : ℕ) : ℕ := [colLTV2s2, colLTV1s2, colLTs0s1].getD p 0
/-- the length column and the output column of cut j -/
def r14cutX (j : ℕ) : ℕ := [colTs1, colTV1, colTV2].getD j 0
def r14cutOut (j : ℕ) : ℕ := [colCutP, colCutE, colCutR].getD j 0
/-- bit b of the x_B code of modulus number i, and the number of bits -/
def r14xb (i b : ℕ) : ℕ := (colXB.getD i []).getD b 0
def r14nb (i : ℕ) : ℕ := (colXB.getD i []).length
/-- h of modulus number i, as a natural number -/
def r14h (i : ℕ) : ℕ := (hM (mods.getD i 0)).toNat
/-- the groups above g -/
def r14above (g : ℕ) : List ℕ := (List.range 5).filter (g < ·)

/-- the output column of a family -/
def D14.col : D14 → ℕ
  | .tp i _ => colTP.getD i 0
  | .ts i => colTS.getD i 0
  | .lt p _ => r14ltOut p
  | .gt _ => colGTs0s1
  | .eq => colEQs0s1
  | .cut j => r14cutOut j

/-- the function a family writes -/
def D14.fn : D14 → Fn
  | .tp i _ => .comb (mods.getD i 0)
  | .ts i => .comb (mods.getD i 0)
  | .lt _ g => .geK (1 + ((4 - g : ℕ) : ℤ))
  | .gt g => .geK ((4 - g : ℕ) : ℤ)
  | .eq => .geK 5
  | .cut _ => .geK 9

/-- the argument blocks of a family -/
def D14.blocks : D14 → List ArgBlock
  | .tp i k => .rng (colXL.getD i 0) 1 (-(2 * hM (mods.getD i 0))) (2 * hM (mods.getD i 0)) ::
      (if (k : ℤ) - hM (mods.getD i 0) = 0 then [] else
        [.rng (colXX.getD i 0) ((k : ℤ) - hM (mods.getD i 0)) (-hM (mods.getD i 0)) (hM (mods.getD i 0))])
  | .ts i => [.rng (colZS.getD i 0) 1 (-(14 * hM (mods.getD i 0))) (14 * hM (mods.getD i 0))]
  | .lt p g => .rng (r14ltc p g) 1 0 1 :: (r14above g).map fun g' => .rng (r14eqc p g') 1 0 1
  | .gt g => .rng (r14eqc 2 g) (-1) 0 1 :: .rng (r14ltc 2 g) (-1) 0 1 ::
      (r14above g).map fun g' => .rng (r14eqc 2 g') 1 0 1
  | .eq => (List.range 5).map fun g => .rng (r14eqc 2 g) 1 0 1
  | .cut j => [.rng (r14cutX j) 1 0 8, .rng colTs2 1 0 8]

/-- what a family writes at the codes y: the summands of A2's outputs (TM.Arith.Spec) -/
def D14.val (y : ℕ → ℤ) : D14 → ℤ
  | .tp i k =>
    let r : ℤ := (k : ℤ) - hM (mods.getD i 0)
    if xBcode y i = r + hM (mods.getD i 0) then
      (if (r * y (colXX.getD i 0) + y (colXL.getD i 0)) % (mods.getD i 0 : ℤ) = 0 then 1 else 0)
    else 0
  | .ts i => a2ts y i
  | .lt p g =>
    if y (r14ltc p g) + (r14above g).foldl (fun a g' => a + y (r14eqc p g')) 0 ≥ 1 + (4 - g : ℕ) then 1 else 0
  | .gt g =>
    if -y (r14ltc 2 g) - y (r14eqc 2 g) + (r14above g).foldl (fun a g' => a + y (r14eqc 2 g')) 0 ≥ ((4 - g : ℕ) : ℤ)
      then 1 else 0
  | .eq => if (List.range 5).foldl (fun a g => a + y (r14eqc 2 g)) 0 ≥ 5 then 1 else 0
  | .cut j => a2cut y (r14cutX j)

/-- whether a family is a product test -/
def D14.isTp : D14 → Bool
  | .tp _ _ => true
  | _ => false

/-- the families in the order of the layer: per modulus the product tests (k = 0 .. 2h) and the sum test, then LT of the
three pairs, GT, EQ and the three cuts -/
def desc14 : List D14 :=
  ((List.range 8).flatMap fun i => ((List.range (2 * r14h i + 1)).map (D14.tp i)) ++ [D14.ts i]) ++
    ((List.range 3).flatMap fun p => (List.range 5).map (D14.lt p)) ++ ((List.range 5).map D14.gt) ++ [D14.eq] ++
    ((List.range 3).map D14.cut)

/-! ### The checks -/

/-- the kill sign of bit b for the code k -/
def r14sgn (k b : ℕ) : ℤ := if k.testBit b then 256 else -256

/-- the kill form a product test should have (in the order of the bits) -/
def r14tgt (i k : ℕ) : LinZ := (List.range (r14nb i)).map fun b => (r14xb i b, r14sgn k b)

/-- the kill form and constant of a table -/
def r14kill (T : RampT) : D14 → Bool
  | .tp i k => T.kill.length == r14nb i && (r14tgt i k).all (fun e => T.kill.contains e) &&
      decide ((T.kill.map (·.1)).Nodup) &&
      T.kc == -((List.range (r14nb i)).map fun b => if k.testBit b then (256:ℤ) else 0).sum &&
      ((List.range (r14nb i)).map fun b => (2:ℤ) ^ b * (if k.testBit b then 1 else 0)).sum == (k : ℤ)
  | _ => T.kill.isEmpty && T.kc == 0

/-- a table is its family -/
def r14match (T : RampT) (d : D14) : Bool :=
  T.sel.isEmpty && T.sc == 1 && !T.guarded && T.outs == [(d.col, d.fn)] && T.blocks == d.blocks && r14kill T d

/-- the index bounds of a family -/
def D14.bnd : D14 → Bool
  | .tp i k => decide (i < 8) && decide (k < 2 * r14h i + 1)
  | .ts i => decide (i < 8)
  | .lt p g => decide (p < 3) && decide (g < 5)
  | .gt g => decide (g < 5)
  | .eq => true
  | .cut j => decide (j < 3)

/-- the bit columns of a product test: distinct and in the width -/
def D14.bits : D14 → Bool
  | .tp i _ => decide (((List.range (r14nb i)).map (r14xb i)).Nodup) &&
      (List.range (r14nb i)).all fun b => decide (r14xb i b < dq)
  | _ => true

/-- the facts about a family that do not depend on the tables -/
def r14fam (d : D14) : Bool :=
  decide (((d.blocks.flatMap ArgBlock.lin).map (·.1)).Nodup) &&
    (d.blocks.flatMap ArgBlock.lin).all (fun e => decide (e.1 < dq)) && d.bnd && d.bits

theorem match14_len : tables14.length = desc14.length := by decide +kernel

theorem match14 : (List.zip tables14 desc14).all (fun x => r14match x.1 x.2) = true := by decide +kernel

theorem fam14 : desc14.all r14fam = true := by decide +kernel

/-! ### The ranges of the codes that layer 14 reads -/

/-- the codes that layer 14 reads lie in the ranges of its argument blocks -/
structure Range14 (y : ℕ → ℤ) : Prop where
  xB : ∀ i < 8, ∀ b < r14nb i, y (r14xb i b) = 0 ∨ y (r14xb i b) = 1
  xX : ∀ i < 8, |y (colXX.getD i 0)| ≤ hM (mods.getD i 0)
  xL : ∀ i < 8, |y (colXL.getD i 0)| ≤ 2 * hM (mods.getD i 0)
  zs : ∀ i < 8, |y (colZS.getD i 0)| ≤ 14 * hM (mods.getD i 0)
  t : ∀ j < 3, 0 ≤ y (r14cutX j) ∧ y (r14cutX j) ≤ 8
  t2 : 0 ≤ y colTs2 ∧ y colTs2 ≤ 8
  lt : ∀ p < 3, ∀ g < 5, y (r14ltc p g) = 0 ∨ y (r14ltc p g) = 1
  eq : ∀ p < 3, ∀ g < 5, y (r14eqc p g) = 0 ∨ y (r14eqc p g) = 1

/-! ### Helpers -/

theorem r14_colSum_nil (y : ℕ → ℤ) : colSum [] y = 0 := by simp [colSum, LinZ.coef]

theorem r14_outAt_one (c : ℕ) (f : Fn) (o : ℕ) (v : ℤ) : outAt [(c, f)] o v = if c = o then f.eval v else 0 := by
  simp [outAt]

theorem r14_lsum_range (f : ℕ → ℤ) : ∀ n, ((List.range n).map f).sum = ∑ b ∈ Finset.range n, f b
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, r14_lsum_range f n]
    simp

theorem r14_foldl (f : ℕ → ℤ) : ∀ (l : List ℕ) (a : ℤ), l.foldl (fun a x => a + f x) a = a + (l.map f).sum
  | [], a => by simp
  | x :: l, a => by
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [r14_foldl f l]
    ring

/-- the value of a block's terms -/
def r14blk (y : ℕ → ℤ) : ArgBlock → ℤ
  | .tup cols coefs _ => ((List.zip cols coefs).map fun e => e.2 * y e.1).sum
  | .rng col coef _ _ => coef * y col

theorem r14_eval_append (l1 l2 : LinZ) (y : ℕ → ℤ) : LinZ.eval (l1 ++ l2) y = LinZ.eval l1 y + LinZ.eval l2 y := by
  simp [LinZ.eval]

theorem r14_eval_blocks (y : ℕ → ℤ) : ∀ (bs : List ArgBlock),
    LinZ.eval (bs.flatMap ArgBlock.lin) y = (bs.map (r14blk y)).sum
  | [] => by simp [LinZ.eval]
  | b :: bs => by
    rw [List.flatMap_cons, r14_eval_append, r14_eval_blocks y bs, List.map_cons, List.sum_cons]
    cases b <;> simp [ArgBlock.lin, r14blk, LinZ.eval]

/-! ### Bits -/

theorem r14_bin_le (y : ℕ → ℤ) : ∀ n, (∀ b < n, y b = 0 ∨ y b = 1) →
    0 ≤ ∑ b ∈ Finset.range n, 2 ^ b * y b ∧ ∑ b ∈ Finset.range n, 2 ^ b * y b ≤ 2 ^ n - 1
  | 0, _ => by simp
  | n + 1, hy => by
    rw [Finset.sum_range_succ, pow_succ]
    obtain ⟨h0, h1⟩ := r14_bin_le y n (fun b hb => hy b (by omega))
    have hp : (0:ℤ) < 2 ^ n := by positivity
    rcases hy n (by omega) with h | h
    · rw [h]; constructor <;> linarith
    · rw [h]; constructor <;> linarith

theorem r14_bin_inj (y t : ℕ → ℤ) : ∀ n, (∀ b < n, y b = 0 ∨ y b = 1) → (∀ b < n, t b = 0 ∨ t b = 1) →
    ∑ b ∈ Finset.range n, 2 ^ b * y b = ∑ b ∈ Finset.range n, 2 ^ b * t b → ∀ b < n, y b = t b
  | 0, _, _, _ => fun b hb => absurd hb (Nat.not_lt_zero b)
  | n + 1, hy, ht, h => by
    rw [Finset.sum_range_succ, Finset.sum_range_succ] at h
    obtain ⟨a0, a1⟩ := r14_bin_le y n (fun b hb => hy b (by omega))
    obtain ⟨b0, b1⟩ := r14_bin_le t n (fun b hb => ht b (by omega))
    have hp : (0:ℤ) < 2 ^ n := by positivity
    have htop : y n = t n := by
      rcases hy n (by omega) with h1 | h1 <;> rcases ht n (by omega) with h2 | h2
      · rw [h1, h2]
      · rw [h1, h2] at h; exfalso; linarith
      · rw [h1, h2] at h; exfalso; linarith
      · rw [h1, h2]
    have hlow : ∑ b ∈ Finset.range n, 2 ^ b * y b = ∑ b ∈ Finset.range n, 2 ^ b * t b := by
      rw [htop] at h; linarith
    intro b hb
    rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hb' | hb'
    · exact r14_bin_inj y t n (fun b hb => hy b (by omega)) (fun b hb => ht b (by omega)) hlow b hb'
    · rw [hb']; exact htop

theorem r14_kill_iff (n : ℕ) (t : ℕ → Bool) (y : ℕ → ℤ) (hy : ∀ b < n, y b = 0 ∨ y b = 1) :
    (∑ b ∈ Finset.range n, (if t b then (256:ℤ) else -256) * y b = ∑ b ∈ Finset.range n, (if t b then (256:ℤ) else 0)) ↔
    ∀ b < n, y b = if t b then 1 else 0 := by
  have hle : ∀ b ∈ Finset.range n, (if t b then (256:ℤ) else -256) * y b ≤ (if t b then (256:ℤ) else 0) := by
    intro b hb
    have := hy b (Finset.mem_range.mp hb)
    split_ifs <;> omega
  rw [Finset.sum_eq_sum_iff_of_le hle]
  constructor
  · intro h b hb
    have h1 := h b (Finset.mem_range.mpr hb)
    have := hy b hb
    split_ifs at h1 ⊢ <;> omega
  · intro h b hb
    have h1 := h b (Finset.mem_range.mp hb)
    split_ifs at h1 ⊢ <;> omega

/-- the bit targets of a product test are a permutation of its kill form -/
theorem r14_perm {T : RampT} {i k : ℕ} (hlen : T.kill.length = r14nb i) (hall : ∀ e ∈ r14tgt i k, e ∈ T.kill)
    (hn : ((List.range (r14nb i)).map (r14xb i)).Nodup) : (r14tgt i k).Perm T.kill := by
  have htn : (r14tgt i k).Nodup := by
    apply List.Nodup.of_map Prod.fst
    simp only [r14tgt, List.map_map]
    exact hn
  exact (htn.subperm fun e he => hall e he).perm_of_length_le (by rw [hlen]; simp [r14tgt])

/-- **the kill form of a product test is 0 exactly when the x_B bits spell its code k** -/
theorem r14_tp_kill {T : RampT} {i k : ℕ} (hk : r14kill T (.tp i k) = true)
    (hn : ((List.range (r14nb i)).map (r14xb i)).Nodup) (hlt : ∀ b < r14nb i, r14xb i b < dq) {y : ℕ → ℤ}
    (hb : ∀ b < r14nb i, y (r14xb i b) = 0 ∨ y (r14xb i b) = 1) :
    (colSum T.kill y = -T.kc) ↔ xBcode y i = (k : ℤ) := by
  simp only [r14kill, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq,
    List.contains_iff_mem] at hk
  obtain ⟨⟨⟨⟨hlen, hall⟩, hnd⟩, hkc⟩, hbin⟩ := hk
  have hperm := r14_perm hlen hall hn
  have hlt' : ∀ e ∈ T.kill, e.1 < dq := by
    intro e he
    have he' := hperm.symm.subset he
    simp only [r14tgt, List.mem_map, List.mem_range] at he'
    obtain ⟨b, hb', rfl⟩ := he'
    exact hlt b hb'
  rw [colSum_eval hnd hlt' y]
  have hev : LinZ.eval T.kill y = ((List.range (r14nb i)).map fun b => r14sgn k b * y (r14xb i b)).sum := by
    unfold LinZ.eval
    rw [← (hperm.map (fun e : ℕ × ℤ => e.2 * y e.1)).sum_eq]
    simp [r14tgt, List.map_map, Function.comp_def]
  rw [hev, hkc, neg_neg, r14_lsum_range, r14_lsum_range]
  have hx : xBcode y i = ∑ b ∈ Finset.range (r14nb i), 2 ^ b * y (r14xb i b) := by
    rw [← r14_lsum_range]; rfl
  rw [hx]
  have hk2 : ∑ b ∈ Finset.range (r14nb i), (2:ℤ) ^ b * (if k.testBit b then 1 else 0) = (k : ℤ) := by
    rw [← r14_lsum_range]; exact hbin
  unfold r14sgn
  rw [r14_kill_iff (r14nb i) k.testBit (fun b => y (r14xb i b)) hb]
  constructor
  · intro h
    rw [← hk2]
    apply Finset.sum_congr rfl
    intro b hb'
    rw [h b (Finset.mem_range.mp hb')]
  · intro h
    have ht : ∀ b < r14nb i, (fun b => if k.testBit b then (1:ℤ) else 0) b = 0 ∨
        (fun b => if k.testBit b then (1:ℤ) else 0) b = 1 := by
      intro b _; simp only; split_ifs <;> simp
    exact r14_bin_inj (fun b => y (r14xb i b)) (fun b => if k.testBit b then 1 else 0) (r14nb i) hb ht
      (by rw [h, hk2])

/-! ### One table -/

theorem r14_match_parts {T : RampT} {d : D14} (h : r14match T d = true) :
    T.sel = [] ∧ T.sc = 1 ∧ T.guarded = false ∧ T.outs = [(d.col, d.fn)] ∧ T.blocks = d.blocks ∧
      r14kill T d = true := by
  unfold r14match at h
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6⟩

theorem r14_fam_parts {d : D14} (h : r14fam d = true) :
    ((d.blocks.flatMap ArgBlock.lin).map (·.1)).Nodup ∧ (∀ e ∈ d.blocks.flatMap ArgBlock.lin, e.1 < dq) ∧
      d.bnd = true ∧ d.bits = true := by
  unfold r14fam at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨h1, h2, h3, h4⟩

theorem r14_kill_nil {T : RampT} {d : D14} (hk : r14kill T d = true) (hd : d.isTp = false) :
    T.kill = [] ∧ T.kc = 0 := by
  cases d with
  | tp i k => cases hd
  | _ =>
    simp only [r14kill, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hk
    exact hk

theorem r14_rng01 {y : ℕ → ℤ} {c : ℕ} (h : y c = 0 ∨ y c = 1) : (0:ℤ) ≤ y c ∧ y c ≤ 1 := by omega

/-- at codes in their ranges, the blocks of a table that matches its family hold their values -/
theorem r14_dom {T : RampT} {d : D14} (hm : r14match T d = true) (hf : r14fam d = true) {y : ℕ → ℤ}
    (hR : Range14 y) : ∀ b ∈ T.blocks, b.holds y := by
    obtain ⟨_, _, _, _, hbl, _⟩ := r14_match_parts hm
    obtain ⟨_, _, hbnd, _⟩ := r14_fam_parts hf
    rw [hbl]
    intro b hb
    cases d with
    | tp i k =>
      simp only [D14.bnd, Bool.and_eq_true, decide_eq_true_eq] at hbnd
      simp only [D14.blocks, List.mem_cons] at hb
      rcases hb with rfl | hb
      · simp only [ArgBlock.holds]; exact abs_le.mp (hR.xL i hbnd.1)
      · split_ifs at hb with hr
        · simp at hb
        · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
          rw [hb]; simp only [ArgBlock.holds]; exact abs_le.mp (hR.xX i hbnd.1)
    | ts i =>
      simp only [D14.bnd, decide_eq_true_eq] at hbnd
      simp only [D14.blocks, List.mem_cons, List.mem_nil_iff, or_false] at hb
      rw [hb]; simp only [ArgBlock.holds]; exact abs_le.mp (hR.zs i hbnd)
    | lt p g =>
      simp only [D14.bnd, Bool.and_eq_true, decide_eq_true_eq] at hbnd
      simp only [D14.blocks, List.mem_cons, List.mem_map] at hb
      rcases hb with rfl | ⟨g', hg', rfl⟩
      · simp only [ArgBlock.holds]; exact r14_rng01 (hR.lt p hbnd.1 g hbnd.2)
      · simp only [r14above, List.mem_filter, List.mem_range] at hg'
        simp only [ArgBlock.holds]; exact r14_rng01 (hR.eq p hbnd.1 g' hg'.1)
    | gt g =>
      simp only [D14.bnd, decide_eq_true_eq] at hbnd
      simp only [D14.blocks, List.mem_cons, List.mem_map] at hb
      rcases hb with rfl | rfl | ⟨g', hg', rfl⟩
      · simp only [ArgBlock.holds]; exact r14_rng01 (hR.eq 2 (by norm_num) g hbnd)
      · simp only [ArgBlock.holds]; exact r14_rng01 (hR.lt 2 (by norm_num) g hbnd)
      · simp only [r14above, List.mem_filter, List.mem_range] at hg'
        simp only [ArgBlock.holds]; exact r14_rng01 (hR.eq 2 (by norm_num) g' hg'.1)
    | eq =>
      simp only [D14.blocks, List.mem_map, List.mem_range] at hb
      obtain ⟨g, hg', rfl⟩ := hb
      simp only [ArgBlock.holds]; exact r14_rng01 (hR.eq 2 (by norm_num) g hg')
    | cut j =>
      simp only [D14.bnd, decide_eq_true_eq] at hbnd
      simp only [D14.blocks, List.mem_cons, List.mem_nil_iff, or_false] at hb
      rcases hb with rfl | rfl
      · simp only [ArgBlock.holds]; exact hR.t j hbnd
      · simp only [ArgBlock.holds]; exact hR.t2
/-- at codes in their ranges, the kill columns of a table that matches its family hold 0 or 1 -/
theorem r14_kb {T : RampT} {d : D14} (hm : r14match T d = true) (hf : r14fam d = true) {y : ℕ → ℤ}
    (hR : Range14 y) : ∀ e ∈ T.kill, y e.1 = 0 ∨ y e.1 = 1 := by
    obtain ⟨_, _, _, _, _, hk⟩ := r14_match_parts hm
    obtain ⟨_, _, hbnd, hbits⟩ := r14_fam_parts hf
    cases d with
    | tp i k =>
      simp only [D14.bnd, Bool.and_eq_true, decide_eq_true_eq] at hbnd
      simp only [r14kill, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq,
        List.contains_iff_mem] at hk
      obtain ⟨⟨⟨⟨hlen, hall⟩, _⟩, _⟩, _⟩ := hk
      simp only [D14.bits, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hbits
      have hperm := r14_perm hlen hall hbits.1
      intro e he
      have he' := hperm.symm.subset he
      simp only [r14tgt, List.mem_map, List.mem_range] at he'
      obtain ⟨b, hb', rfl⟩ := he'
      exact hR.xB i hbnd.1 b hb'
    | _ =>
      intro e he
      rw [(r14_kill_nil hk rfl).1] at he
      cases he
/-- **what a table of layer 14 writes**, from its blocks' values and its kill columns: [o = its family's column] times the
family's value -/
theorem r14_tab_val' {T : RampT} {d : D14} (hm : r14match T d = true) (hf : r14fam d = true)
    (hok : TableOK 1559 (-14) 196 T) {y : ℕ → ℤ} (hdom : ∀ b ∈ T.blocks, b.holds y)
    (hkb : ∀ e ∈ T.kill, y e.1 = 0 ∨ y e.1 = 1) (o : ℕ) :
    tabSum (-14) T y o = if d.col = o then d.val y else 0 := by
  obtain ⟨hsel, hsc, hg, hout, hbl, hk⟩ := r14_match_parts hm
  obtain ⟨hnd, hlt, hbnd, hbits⟩ := r14_fam_parts hf
  have harg : colSum T.arg y = (d.blocks.map (r14blk y)).sum := by
    rw [RampT.arg, hbl, colSum_eval hnd hlt y, r14_eval_blocks]
  rw [table_on hok y hdom (fun h => by rw [hg] at h; cases h) hkb o, hsel, hsc, hout, r14_colSum_nil, add_zero,
    one_mul, r14_outAt_one, harg]
  cases d with
  | tp i k =>
    simp only [D14.bits, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hbits
    have hb : ∀ b < r14nb i, y (r14xb i b) = 0 ∨ y (r14xb i b) = 1 := by
      have hk' := hk
      simp only [r14kill, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq,
        List.contains_iff_mem] at hk'
      obtain ⟨⟨⟨⟨_, hall⟩, _⟩, _⟩, _⟩ := hk'
      intro b hb'
      exact hkb _ (hall _ (List.mem_map.mpr ⟨b, List.mem_range.mpr hb', rfl⟩))
    have hkill := r14_tp_kill hk hbits.1 hbits.2 hb
    have hv : ((D14.tp i k).blocks.map (r14blk y)).sum =
        ((k : ℤ) - hM (mods.getD i 0)) * y (colXX.getD i 0) + y (colXL.getD i 0) := by
      simp only [D14.blocks]
      split_ifs with hr
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, r14blk]
        rw [hr]; ring
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, r14blk]
        ring
    rw [hv]
    simp only [D14.col, D14.fn, D14.val, Fn.eval, sub_add_cancel]
    by_cases hc : colTP.getD i 0 = o
    · by_cases hx : xBcode y i = (k : ℤ)
      · have hkc : colSum T.kill y = -T.kc := hkill.mpr hx
        simp [hkc, hc, hx]
      · have hkc : ¬ colSum T.kill y = -T.kc := fun h => hx (hkill.mp h)
        simp [hkc, hc, hx]
    · simp only [hc, ↓reduceIte, ite_self]
  | ts i =>
    obtain ⟨hk0, hkc0⟩ := r14_kill_nil hk rfl
    rw [hk0, hkc0, r14_colSum_nil, neg_zero, if_pos rfl]
    simp only [D14.col, D14.fn, D14.blocks, D14.val, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      r14blk, Fn.eval, one_mul, add_zero, a2ts]
    try rfl
  | lt p g =>
    obtain ⟨hk0, hkc0⟩ := r14_kill_nil hk rfl
    rw [hk0, hkc0, r14_colSum_nil, neg_zero, if_pos rfl]
    simp only [D14.col, D14.fn, D14.blocks, D14.val, List.map_cons, List.sum_cons, r14blk, Fn.eval, one_mul,
      List.map_map, Function.comp_def, r14_foldl, zero_add, ge_iff_le]
    try rfl
  | gt g =>
    obtain ⟨hk0, hkc0⟩ := r14_kill_nil hk rfl
    rw [hk0, hkc0, r14_colSum_nil, neg_zero, if_pos rfl]
    simp only [D14.col, D14.fn, D14.blocks, D14.val, List.map_cons, List.sum_cons, r14blk, Fn.eval, one_mul,
      List.map_map, Function.comp_def, r14_foldl, zero_add, ge_iff_le]
    by_cases hc : colGTs0s1 = o
    · rw [if_pos hc, if_pos hc]
      split_ifs with h1 h2 h2
      · rfl
      · exfalso; apply h2; linarith
      · exfalso; apply h1; linarith
      · rfl
    · rw [if_neg hc, if_neg hc]
  | eq =>
    obtain ⟨hk0, hkc0⟩ := r14_kill_nil hk rfl
    rw [hk0, hkc0, r14_colSum_nil, neg_zero, if_pos rfl]
    simp only [D14.col, D14.fn, D14.blocks, D14.val, List.map_map, Function.comp_def, r14blk, Fn.eval, one_mul,
      r14_foldl, zero_add, ge_iff_le]
    try rfl
  | cut j =>
    obtain ⟨hk0, hkc0⟩ := r14_kill_nil hk rfl
    rw [hk0, hkc0, r14_colSum_nil, neg_zero, if_pos rfl]
    simp only [D14.col, D14.fn, D14.blocks, D14.val, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      r14blk, Fn.eval, one_mul, add_zero, a2cut, ge_iff_le]
    try rfl

/-- **what a table of layer 14 writes** at codes in their ranges -/
theorem r14_tab_val {T : RampT} {d : D14} (hm : r14match T d = true) (hf : r14fam d = true)
    (hok : TableOK 1559 (-14) 196 T) {y : ℕ → ℤ} (hR : Range14 y) (o : ℕ) :
    tabSum (-14) T y o = if d.col = o then d.val y else 0 :=
  r14_tab_val' hm hf hok (r14_dom hm hf hR) (r14_kb hm hf hR) o

/-! ### All tables -/

/-- the tables summed, from a value lemma for each table that satisfies a predicate Pt -/
theorem r14_sum_zipv {y : ℕ → ℤ} (o : ℕ) (Pt : RampT → Prop)
    (hv : ∀ T d, r14match T d = true → r14fam d = true → TableOK 1559 (-14) 196 T → Pt T →
      tabSum (-14) T y o = if d.col = o then d.val y else 0) : ∀ (Ts : List RampT) (Ds : List D14),
    Ts.length = Ds.length → (List.zip Ts Ds).all (fun x => r14match x.1 x.2) = true → Ds.all r14fam = true →
    AllOK 1559 (-14) 196 Ts → (∀ T ∈ Ts, Pt T) →
    (Ts.map fun T => tabSum (-14) T y o).sum = (Ds.map fun d => if d.col = o then d.val y else 0).sum
  | [], [], _, _, _, _, _ => rfl
  | T :: Ts, d :: Ds, hl, hm, hf, hok, hP => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hm hf
    obtain ⟨hok1, hok2⟩ := hok
    simp only [List.map_cons, List.sum_cons]
    rw [hv T d hm.1 hf.1 hok1 (hP T List.mem_cons_self),
      r14_sum_zipv o Pt hv Ts Ds (by simpa using hl) hm.2 hf.2 hok2 (fun T' hT' => hP T' (List.mem_cons_of_mem _ hT'))]
  | [], _ :: _, hl, _, _, _, _ => by simp at hl
  | _ :: _, [], hl, _, _, _, _ => by simp at hl

theorem r14_sum_zip {y : ℕ → ℤ} (hR : Range14 y) (o : ℕ) (Ts : List RampT) (Ds : List D14)
    (hl : Ts.length = Ds.length) (hm : (List.zip Ts Ds).all (fun x => r14match x.1 x.2) = true)
    (hf : Ds.all r14fam = true) (hok : AllOK 1559 (-14) 196 Ts) :
    (Ts.map fun T => tabSum (-14) T y o).sum = (Ds.map fun d => if d.col = o then d.val y else 0).sum :=
  r14_sum_zipv o (fun _ => True) (fun _ _ hm hf hok _ => r14_tab_val hm hf hok hR o) Ts Ds hl hm hf hok
    (fun _ _ => trivial)

/-- every table of a matched list has a family it matches -/
theorem r14_zip_mem : ∀ (Ts : List RampT) (Ds : List D14), Ts.length = Ds.length →
    (List.zip Ts Ds).all (fun x => r14match x.1 x.2) = true → Ds.all r14fam = true →
    ∀ T ∈ Ts, ∃ d, r14match T d = true ∧ r14fam d = true
  | [], [], _, _, _ => fun _ h => absurd h List.not_mem_nil
  | T :: Ts, d :: Ds, hl, hm, hf => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hm hf
    intro T' hT'
    rcases List.mem_cons.mp hT' with rfl | hT'
    · exact ⟨d, hm.1, hf.1⟩
    · exact r14_zip_mem Ts Ds (by simpa using hl) hm.2 hf.2 T' hT'
  | [], _ :: _, hl, _, _ => by simp at hl
  | _ :: _, [], hl, _, _ => by simp at hl

/-! ### The families summed: A2's outputs -/

/-- the columns of A2's outputs -/
def r14cols : List ℕ :=
  (List.range 8).map (colTP.getD · 0) ++ (List.range 8).map (colTS.getD · 0) ++
    [colLTV2s2, colLTV1s2, colLTs0s1, colGTs0s1, colEQs0s1, colCutP, colCutE, colCutR]

theorem r14_fst (y : ℕ → ℤ) : (a2list y).map (·.1) = r14cols := by
  simp [a2list, r14cols, Function.comp_def]

theorem r14cols_nodup : r14cols.Nodup := by decide +kernel

/-- in a list with distinct columns the coefficient of o is the sum of the entries at o -/
theorem r14_coef_sum : ∀ {l : LinZ}, (l.map (·.1)).Nodup → ∀ o,
    LinZ.coef l o = (l.map fun e => if e.1 = o then e.2 else 0).sum
  | [], _, o => by simp [LinZ.coef]
  | e :: es, h, o => by
    simp only [List.map_cons, List.nodup_cons] at h
    simp only [LinZ.coef, List.map_cons, List.sum_cons]
    rw [r14_coef_sum h.2 o]
    by_cases he : e.1 = o
    · have h0 : (es.map fun x => if x.1 = o then x.2 else 0).sum = 0 := by
        apply List.sum_eq_zero
        intro v hv
        simp only [List.mem_map] at hv
        obtain ⟨x, hx, rfl⟩ := hv
        rw [if_neg]
        intro hxo
        exact h.1 (by rw [he, ← hxo]; exact List.mem_map.mpr ⟨x, hx, rfl⟩)
      rw [if_pos he, if_pos he, h0, add_zero]
    · rw [if_neg he, if_neg he, zero_add]

theorem r14_map_ite {α : Type} (c o : ℕ) (l : List α) (f : α → ℤ) :
    (l.map fun x => if c = o then f x else 0).sum = if c = o then (l.map f).sum else 0 := by
  by_cases h : c = o <;> simp [h]

theorem r14_sum_flatMap {α : Type} (g : ℕ → List α) (f : α → ℤ) : ∀ (l : List ℕ),
    ((l.flatMap g).map f).sum = (l.map fun a => ((g a).map f).sum).sum
  | [] => rfl
  | a :: l => by
    rw [List.flatMap_cons, List.map_append, List.sum_append, r14_sum_flatMap g f l, List.map_cons, List.sum_cons]

theorem r14_tp_sum (y : ℕ → ℤ) (i : ℕ) :
    ((List.range (2 * r14h i + 1)).map fun k => D14.val y (D14.tp i k)).sum = a2tp y i := by
  unfold a2tp r14h
  generalize List.range (2 * (hM (mods.getD i 0)).toNat + 1) = l
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ih]
    rfl

theorem r14_lt_sum (y : ℕ → ℤ) (p : ℕ) :
    ((List.range 5).map fun g => D14.val y (D14.lt p g)).sum = a2LT y (r14cmp p) := rfl

theorem r14_gt_sum (y : ℕ → ℤ) : ((List.range 5).map fun g => D14.val y (D14.gt g)).sum = a2GT y colCmps0s1 := rfl

theorem r14_eq_val (y : ℕ → ℤ) : D14.val y D14.eq = a2EQ y colCmps0s1 := rfl

theorem r14_range3 : List.range 3 = [0, 1, 2] := rfl

/-- **summed over the families, the tables write A2's outputs** -/
theorem r14_desc_sum (y : ℕ → ℤ) (o : ℕ) :
    (desc14.map fun d => if d.col = o then d.val y else 0).sum = LinZ.coef (a2list y) o := by
  rw [r14_coef_sum (by rw [r14_fst]; exact r14cols_nodup) o]
  have htp : ∀ i, (((List.range (2 * r14h i + 1)).map (D14.tp i) ++ [D14.ts i]).map
      fun d => if d.col = o then d.val y else 0).sum =
      (if colTP.getD i 0 = o then a2tp y i else 0) + (if colTS.getD i 0 = o then a2ts y i else 0) := by
    intro i
    rw [List.map_append, List.sum_append, List.map_map]
    have e1 : ((fun d => if d.col = o then d.val y else 0) ∘ D14.tp i) =
        fun k => if colTP.getD i 0 = o then D14.val y (D14.tp i k) else 0 := rfl
    rw [e1, r14_map_ite, r14_tp_sum]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, D14.col, D14.val] <;> rfl
  have hlt : ∀ p, (((List.range 5).map (D14.lt p)).map fun d => if d.col = o then d.val y else 0).sum =
      if r14ltOut p = o then a2LT y (r14cmp p) else 0 := by
    intro p
    rw [List.map_map]
    have e1 : ((fun d => if d.col = o then d.val y else 0) ∘ D14.lt p) =
        fun g => if r14ltOut p = o then D14.val y (D14.lt p g) else 0 := rfl
    rw [e1, r14_map_ite, r14_lt_sum]
  have hgt : (((List.range 5).map D14.gt).map fun d => if d.col = o then d.val y else 0).sum =
      if colGTs0s1 = o then a2GT y colCmps0s1 else 0 := by
    rw [List.map_map]
    have e1 : ((fun d => if d.col = o then d.val y else 0) ∘ D14.gt) =
        fun g => if colGTs0s1 = o then D14.val y (D14.gt g) else 0 := rfl
    rw [e1, r14_map_ite, r14_gt_sum]
  have hlt3 : ((List.range 3).map fun p => if r14ltOut p = o then a2LT y (r14cmp p) else 0).sum =
      (if colLTV2s2 = o then a2LT y colCmpV2s2 else 0) + (if colLTV1s2 = o then a2LT y colCmpV1s2 else 0) +
        (if colLTs0s1 = o then a2LT y colCmps0s1 else 0) := by
    rw [r14_range3]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    show (if colLTV2s2 = o then a2LT y colCmpV2s2 else 0) + ((if colLTV1s2 = o then a2LT y colCmpV1s2 else 0) +
      (if colLTs0s1 = o then a2LT y colCmps0s1 else 0)) = _
    ring
  have hcut : (((List.range 3).map D14.cut).map fun d => if d.col = o then d.val y else 0).sum =
      (if colCutP = o then a2cut y colTs1 else 0) + (if colCutE = o then a2cut y colTV1 else 0) +
        (if colCutR = o then a2cut y colTV2 else 0) := by
    rw [r14_range3]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    show (if colCutP = o then a2cut y colTs1 else 0) + ((if colCutE = o then a2cut y colTV1 else 0) +
      (if colCutR = o then a2cut y colTV2 else 0)) = _
    ring
  have hleft : (desc14.map fun d => if d.col = o then d.val y else 0).sum =
      ((List.range 8).map fun i => if colTP.getD i 0 = o then a2tp y i else 0).sum +
      ((List.range 8).map fun i => if colTS.getD i 0 = o then a2ts y i else 0).sum +
      ((if colLTV2s2 = o then a2LT y colCmpV2s2 else 0) + (if colLTV1s2 = o then a2LT y colCmpV1s2 else 0) +
        (if colLTs0s1 = o then a2LT y colCmps0s1 else 0)) +
      (if colGTs0s1 = o then a2GT y colCmps0s1 else 0) + (if colEQs0s1 = o then a2EQ y colCmps0s1 else 0) +
      ((if colCutP = o then a2cut y colTs1 else 0) + (if colCutE = o then a2cut y colTV1 else 0) +
        (if colCutR = o then a2cut y colTV2 else 0)) := by
    unfold desc14
    rw [List.map_append, List.map_append, List.map_append, List.map_append, List.sum_append, List.sum_append,
      List.sum_append, List.sum_append, r14_sum_flatMap, r14_sum_flatMap, hgt, hcut]
    simp only [htp, hlt, List.sum_map_add]
    rw [hlt3]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [show (D14.eq).col = colEQs0s1 from rfl, r14_eq_val]
  have hright : ((a2list y).map fun e => if e.1 = o then e.2 else 0).sum =
      ((List.range 8).map fun i => if colTP.getD i 0 = o then a2tp y i else 0).sum +
      ((List.range 8).map fun i => if colTS.getD i 0 = o then a2ts y i else 0).sum +
      ((if colLTV2s2 = o then a2LT y colCmpV2s2 else 0) + (if colLTV1s2 = o then a2LT y colCmpV1s2 else 0) +
        (if colLTs0s1 = o then a2LT y colCmps0s1 else 0)) +
      (if colGTs0s1 = o then a2GT y colCmps0s1 else 0) + (if colEQs0s1 = o then a2EQ y colCmps0s1 else 0) +
      ((if colCutP = o then a2cut y colTs1 else 0) + (if colCutE = o then a2cut y colTV1 else 0) +
        (if colCutR = o then a2cut y colTV2 else 0)) := by
    unfold a2list
    simp only [List.map_append, List.sum_append, List.map_map, Function.comp_def, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero]
    ring
  rw [hleft, hright]

/-- **the role link of layer 14**: at codes in their ranges, the tables of layer 14 write A2's outputs -/
theorem role14 {y : ℕ → ℤ} (hok : AllOK 1559 (-14) 196 tables14) (hR : Range14 y) (o : ℕ) :
    (tables14.map fun T => tabSum (-14) T y o).sum = LinZ.coef (a2list y) o := by
  rw [r14_sum_zip hR o tables14 desc14 match14_len match14 fam14 hok, r14_desc_sum y o]

/-! ### The form lemma G's assembly uses -/

/-- the codes y that layer 14's tables need: every block of every table holds its values, every kill column is 0 or 1 -/
structure On14 (y : ℕ → ℤ) : Prop where
  dom : ∀ T ∈ tables14, ∀ b ∈ T.blocks, b.holds y
  kill : ∀ T ∈ tables14, ∀ e ∈ T.kill, y e.1 = 0 ∨ y e.1 = 1

/-- **the role link of layer 14**, from `On14`: the tables of layer 14 write A2's outputs (the tables' checks: allOK14) -/
theorem layer14_on {y : ℕ → ℤ} (h : On14 y) (o : ℕ) :
    (tables14.map fun T => tabSum (-14) T y o).sum = LinZ.coef (a2list y) o := by
  rw [r14_sum_zipv o (fun T => T ∈ tables14)
      (fun T _ hm hf hok hT => r14_tab_val' hm hf hok (h.dom T hT) (h.kill T hT) o)
      tables14 desc14 match14_len match14 fam14 allOK14 (fun _ hT => hT),
    r14_desc_sum y o]

/-- codes in the ranges of `Range14` meet `On14` -/
theorem on14_of_range {y : ℕ → ℤ} (hR : Range14 y) : On14 y where
  dom T hT := by
    obtain ⟨d, hm, hf⟩ := r14_zip_mem tables14 desc14 match14_len match14 fam14 T hT
    exact r14_dom hm hf hR
  kill T hT := by
    obtain ⟨d, hm, hf⟩ := r14_zip_mem tables14 desc14 match14_len match14 fam14 T hT
    exact r14_kb hm hf hR

end TM.Arith

#print axioms TM.Arith.role14
#print axioms TM.Arith.layer14_on
#print axioms TM.Arith.on14_of_range
