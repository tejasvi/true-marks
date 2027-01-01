/-
NetSem2.Orig2: the original layers of a real Qwen3 model under contract v2 (`Kernel.Ok2`).
* `held_layers2`: if every original layer returns at most `Bd` in each entry of its two parts and `Bd <= 2^eZ / 1024`, the entries of
  the written answer `u * 2^eZ` keep their exact bits through all layers, and the other entries grow by at most about `2 Bd` per layer
  (stage one's `held_layers`, for contract v2 and sequences of any length `Tl`).
* `layerBd_of_rows`: a Qwen3 layer (`Kernel.layer`, with QK-norm) has such a bound `Bd`, for every input whose entries are finite and at
  most 2^56, from finite conditions on its weights that a certificate can check with whole numbers (`RowBd`): for every value row the sum
  of squares of `W_v[i,c] * n1_c`, for every gate and up row that of `W_g[j,c] * n2_c` and `W_u[j,c] * n2_c`, for every output channel
  the sums of sizes `sum_i |W_o[c,i]|` and `sum_j |W_dn[c,j]|`, crude sizes of all weights; and a chain of arithmetic conditions
  (`RowAr`).  The proof uses Cauchy-Schwarz: a normalised row `x / rho` has squares adding up to at most `d`.
* `layerBd_of_rowsW`: the same with a bound for every value row, gate row, up row and hidden unit, weighed per output channel
  (`RowBdW`, `RowArW`: the bounds probe's per-unit form, tighter); `layerBd_of_rows` is its special case with constant bounds.
* `LayerCert`, `LayerCertW`: the conditions of one layer with the numbers of its certificate.
-/
import NetSem.Orig
import NetSem2.Surv1

open scoped BigOperators
open B16 NetSem

namespace NetSem2

variable {K : Kernel} {eps : ℝ} {m0 Tmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ} {V d H G m F T : ℕ}

/-- a layer whose two parts never return more than `Bd` in any entry, for inputs up to 2^56 and sequences of at most `Tl` tokens -/
def LayerBd2 (K : Kernel) (grp : Fin H → Fin G) (L : Layer d H G m F) (Bd : ℝ) (Tl : ℕ) : Prop :=
  ∀ {T : ℕ} (x : Fin T → Fin d → B16), T ≤ Tl → (∀ j c, (x j c).fin ∧ |(x j c).val| ≤ (2:ℝ) ^ (56:ℤ)) → ∀ p c,
    ((K.attnPart grp L x p c).fin ∧ |(K.attnPart grp L x p c).val| ≤ Bd) ∧ ((K.mlpPart L x p c).fin ∧ |(K.mlpPart L x p c).val| ≤ Bd)

/-- stage one's `LayerBd` is the case `Tl = 262144` -/
theorem layerBd2_iff {grp : Fin H → Fin G} {L : Layer d H G m F} {Bd : ℝ} :
    LayerBd2 K grp L Bd 262144 ↔ LayerBd K grp L Bd := Iff.rfl

theorem LayerBd2.mono {grp : Fin H → Fin G} {L : Layer d H G m F} {Bd : ℝ} {Tl Tl' : ℕ} (h : LayerBd2 K grp L Bd Tl)
    (hT : Tl' ≤ Tl) : LayerBd2 K grp L Bd Tl' := by
  intro T x hx hall
  exact h x (hx.trans hT) hall

/-! ### the written answer survives the residual additions -/

/-- one residual addition under contract v2: finite, bounded, and exact absorption where the entry is large -/
theorem res_step2 (hK : K.Ok2 eps m0 Tmax Ws Ns) (x y : Fin T → Fin d → B16) (j : Fin T) (c : Fin d) {X Bd : ℝ} (hx : (x j c).fin)
    (hy : (y j c).fin) (hxb : |(x j c).val| ≤ X) (hyb : |(y j c).val| ≤ Bd) (hX : X ≤ 2 ^ 60) (hBd : Bd ≤ 2 ^ 90) :
    ((K.res x y j c).fin ∧ |(K.res x y j c).val| ≤ stp Bd X) ∧
      ((x j c).val ≠ 0 → |(y j c).val| ≤ |(x j c).val| / 1024 → K.res x y j c = x j c) := by
  have h120 : (2:ℝ) ^ (120:ℤ) = 2 ^ 120 := by norm_num
  have h1 : |(x j c).val + (y j c).val| ≤ X + Bd := (abs_add_le _ _).trans (add_le_add hxb hyb)
  have hb : |(x j c).val + (y j c).val| ≤ (2:ℝ) ^ (120:ℤ) := by
    rw [h120]; refine h1.trans ?_; norm_num at hX hBd ⊢; linarith
  have h2 := hK.add_ok (fun i : Fin T × Fin d => x i.1 i.2) (fun i => y i.1 i.2) (j, c) hx hy hb
  refine ⟨⟨h2.fin, ?_⟩, fun h0 h3 => h2.absorb hx rfl h0 h3⟩
  have h3 := abs_le_of_close (h2.err hb)
  have h134 : (2:ℝ) ^ (-134:ℤ) ≤ 1 := (two_zpow_small (by norm_num)).trans (by norm_num)
  have h4 : |(K.res x y j c).val| ≤ |(x j c).val + (y j c).val| + (|(x j c).val + (y j c).val| / 256 + (2:ℝ) ^ (-134:ℤ)) := h3
  unfold stp
  generalize (2:ℝ) ^ (-134:ℤ) = q at h4 h134
  linarith

/-- one original layer keeps the written answer (contract v2) -/
theorem held_layer2 (hK : K.Ok2 eps m0 Tmax Ws Ns) {grp : Fin H → Fin G} {L : Layer d H G m F} {Bd : ℝ} {Tl : ℕ}
    (hL : LayerBd2 K grp L Bd Tl) (hB0 : 0 ≤ Bd) (hBd : Bd ≤ 2 ^ 90) (x : Fin T → Fin d → B16) (p : Fin T) (hT : T ≤ Tl)
    (u : Fin d → ℤ) (eZ : ℤ) {X Y : ℝ} (hX0 : 0 ≤ X) (h : Held x p u eZ X Y)
    (hX : stp Bd (stp Bd X) ≤ (2:ℝ) ^ (56:ℤ)) (hab : Bd ≤ (2:ℝ) ^ eZ / 1024) :
    Held (K.layer grp L x) p u eZ (stp Bd (stp Bd X)) (stp Bd (stp Bd Y)) := by
  have h1 := le_stp hB0 hX0
  have h2 := le_stp hB0 (hX0.trans h1)
  have hZ0 : (0:ℝ) < (2:ℝ) ^ eZ := by positivity
  have X56 : X ≤ (2:ℝ) ^ (56:ℤ) := (h1.trans h2).trans hX
  have X1 : stp Bd X ≤ (2:ℝ) ^ (56:ℤ) := h2.trans hX
  have b60 : (2:ℝ) ^ (56:ℤ) ≤ 2 ^ 60 := by norm_num
  -- first addition
  have hat := fun j c => (hL x hT (fun i c => ⟨(h.all i c).1, (h.all i c).2.trans X56⟩) j c).1
  set y := K.res x (K.attnPart grp L x) with hy
  have hy1 : ∀ j c, (y j c).fin ∧ |(y j c).val| ≤ stp Bd X := fun j c =>
    (res_step2 hK x (K.attnPart grp L x) j c (h.all j c).1 (hat j c).1 (h.all j c).2 (hat j c).2 (X56.trans b60) hBd).1
  have big : ∀ (z : Fin T → Fin d → B16) c, u c ≠ 0 → (z p c).val = (u c : ℝ) * (2:ℝ) ^ eZ →
      (z p c).val ≠ 0 ∧ Bd ≤ |(z p c).val| / 1024 := by
    intro z c hu hz
    have hu1 : (1:ℝ) ≤ |(u c : ℝ)| := by exact_mod_cast Int.one_le_abs hu
    have : (2:ℝ) ^ eZ ≤ |(z p c).val| := by rw [hz, abs_mul, abs_of_pos hZ0]; nlinarith
    exact ⟨abs_pos.mp (hZ0.trans_le this), hab.trans (by linarith)⟩
  have hyon : ∀ c, u c ≠ 0 → (y p c).val = (u c : ℝ) * (2:ℝ) ^ eZ := by
    intro c hu
    obtain ⟨a1, a2⟩ := big x c hu (h.on c hu)
    rw [show y p c = x p c from (res_step2 hK x (K.attnPart grp L x) p c (h.all p c).1 (hat p c).1 (h.all p c).2
      (hat p c).2 (X56.trans b60) hBd).2 a1 ((hat p c).2.trans a2)]
    exact h.on c hu
  have hY : ∀ c, u c = 0 → |(x p c).val| ≤ min X Y := fun c hu => le_min (h.all p c).2 (h.off c hu)
  have hyoff : ∀ c, u c = 0 → |(y p c).val| ≤ stp Bd Y := by
    intro c hu
    have := (res_step2 hK x (K.attnPart grp L x) p c (X := min X Y) (h.all p c).1 (hat p c).1 (hY c hu) (hat p c).2
      ((min_le_left _ _).trans (X56.trans b60)) hBd).1.2
    exact this.trans (by unfold stp; have := min_le_right X Y; linarith)
  -- second addition
  have hml := fun j c => (hL y hT (fun i c => ⟨(hy1 i c).1, (hy1 i c).2.trans X1⟩) j c).2
  have hz1 : ∀ j c, (K.layer grp L x j c).fin ∧ |(K.layer grp L x j c).val| ≤ stp Bd (stp Bd X) := fun j c =>
    (res_step2 hK y (K.mlpPart L y) j c (hy1 j c).1 (hml j c).1 (hy1 j c).2 (hml j c).2 (X1.trans b60) hBd).1
  refine ⟨hz1, ?_, ?_⟩
  · intro c hu
    obtain ⟨a1, a2⟩ := big y c hu (hyon c hu)
    rw [show K.layer grp L x p c = y p c from (res_step2 hK y (K.mlpPart L y) p c (hy1 p c).1 (hml p c).1 (hy1 p c).2
      (hml p c).2 (X1.trans b60) hBd).2 a1 ((hml p c).2.trans a2)]
    exact hyon c hu
  · intro c hu
    have hm := le_min (hy1 p c).2 (hyoff c hu)
    have := (res_step2 hK y (K.mlpPart L y) p c (X := min (stp Bd X) (stp Bd Y)) (hy1 p c).1 (hml p c).1 hm (hml p c).2
      ((min_le_left _ _).trans (X1.trans b60)) hBd).1.2
    exact this.trans (by
      have := min_le_right (stp Bd X) (stp Bd Y)
      show stp Bd (min (stp Bd X) (stp Bd Y)) ≤ stp Bd (stp Bd Y)
      unfold stp at *; linarith)

/-- **all original layers together** keep the written answer (contract v2): the entries of `u * 2^eZ` keep their bits, every other
entry at the answer position stays below `grow Bd n Y` -/
theorem held_layers2 (hK : K.Ok2 eps m0 Tmax Ws Ns) {grp : Fin H → Fin G} {Bd : ℝ} {Tl : ℕ} (hB0 : 0 ≤ Bd) (hBd : Bd ≤ 2 ^ 90)
    (p : Fin T) (hT : T ≤ Tl) (u : Fin d → ℤ) (eZ : ℤ) (hab : Bd ≤ (2:ℝ) ^ eZ / 1024) (Ls : List (Layer d H G m F)) :
    ∀ (x : Fin T → Fin d → B16) {X Y : ℝ},
    (∀ L ∈ Ls, LayerBd2 K grp L Bd Tl) → 0 ≤ X → Held x p u eZ X Y → grow Bd Ls.length X ≤ (2:ℝ) ^ (56:ℤ) →
    Held (Ls.foldl (fun y L => K.layer grp L y) x) p u eZ (grow Bd Ls.length X) (grow Bd Ls.length Y) := by
  induction Ls with
  | nil => intro x X Y _ _ h _; exact h
  | cons L Ls ih =>
    intro x X Y hL hX0 h hX
    have h1 := le_stp hB0 hX0
    have h2 := le_stp hB0 (hX0.trans h1)
    have hstep := held_layer2 hK (hL L (by simp)) hB0 hBd x p hT u eZ hX0 h
      ((le_grow hB0 Ls.length ((hX0.trans h1).trans h2)).trans hX) hab
    exact ih (K.layer grp L x) (fun L' hL' => hL L' (by simp [hL'])) ((hX0.trans h1).trans h2) hstep hX

/-! ### a bound for each original layer from its weights -/

/-- Finite conditions on the weights of one original layer, all checkable with whole numbers (`sum_sq_units`, `sum_abs_units`):
`RV`, `RG`, `RU` bound the root of the sum of squares of a value, gate or up row times the weight of the norm before it; `SO`, `SD` bound
the sum of sizes of a row of the output and of the down projection.  All weights are finite; the norm weights are at most 2^20 in size,
the entries of the query, key, value, gate and up matrices at most 2^14. -/
structure RowBd (L : Layer d H G m F) (RV RG RU SO SD : ℝ) : Prop where
  n1 : ∀ c, (L.n1 c).fin ∧ |(L.n1 c).val| ≤ 2 ^ 20
  n2 : ∀ c, (L.n2 c).fin ∧ |(L.n2 c).val| ≤ 2 ^ 20
  qn : ∀ f, (L.qn f).fin ∧ |(L.qn f).val| ≤ 2 ^ 20
  kn : ∀ f, (L.kn f).fin ∧ |(L.kn f).val| ≤ 2 ^ 20
  q : ∀ i c, (L.q i c).fin ∧ |(L.q i c).val| ≤ 2 ^ 14
  k : ∀ i c, (L.k i c).fin ∧ |(L.k i c).val| ≤ 2 ^ 14
  v : ∀ i c, (L.v i c).fin ∧ |(L.v i c).val| ≤ 2 ^ 14
  o : ∀ c i, (L.o c i).fin
  g : ∀ j c, (L.g j c).fin ∧ |(L.g j c).val| ≤ 2 ^ 14
  u : ∀ j c, (L.u j c).fin ∧ |(L.u j c).val| ≤ 2 ^ 14
  dn : ∀ c j, (L.dn c j).fin
  vr : ∀ i, ∑ c, ((L.v i c).val * (L.n1 c).val) ^ 2 ≤ RV ^ 2
  gr : ∀ j, ∑ c, ((L.g j c).val * (L.n2 c).val) ^ 2 ≤ RG ^ 2
  ur : ∀ j, ∑ c, ((L.u j c).val * (L.n2 c).val) ^ 2 ≤ RU ^ 2
  os : ∀ c, ∑ i, |(L.o c i).val| ≤ SO
  ds : ∀ c, ∑ j, |(L.dn c j).val| ≤ SD

/-- The chain of arithmetic conditions from the row bounds to the bound `Bd` of both parts.  `D`: a bound on the root of the width `d`;
`GV`, `GG`, `GU`: bounds on the values, gates and ups; `HH`: on the hidden units `silu(gate) * up`.  The factor 33/32 covers the norm's
error (2^-10 in the contract), the roundings (2^-8 each) and the error of the sums (2^-8); each `+ 1` covers all subnormal terms. -/
structure RowAr (d : ℕ) (D RV RG RU SO SD GV GG GU HH Bd : ℝ) : Prop where
  dD : (d : ℝ) ≤ D ^ 2
  D0 : 0 ≤ D
  RV0 : 0 ≤ RV
  RG0 : 0 ≤ RG
  RU0 : 0 ≤ RU
  gv : 33 / 32 * (RV * D) + 1 ≤ GV
  gg : 33 / 32 * (RG * D) + 1 ≤ GG
  gu : 33 / 32 * (RU * D) + 1 ≤ GU
  hh : 33 / 32 * ((GG + 1) * GU) + 1 ≤ HH
  ba : 33 / 32 * (SO * (2 * GV)) + 1 ≤ Bd
  bm : 33 / 32 * (SD * HH) + 1 ≤ Bd
  GV2 : GV ≤ 2 ^ 40
  GG2 : GG ≤ 2 ^ 40
  GU2 : GU ≤ 2 ^ 40
  HH2 : HH ≤ 2 ^ 80
  SO2 : SO ≤ 2 ^ 40
  SD2 : SD ≤ 2 ^ 20

theorem arith_lin {A B : ℝ} (hA : 0 ≤ A) (h : 33 / 32 * A + 1 ≤ B) : (257 / 256) ^ 2 * A + (2:ℝ) ^ (-20:ℤ) ≤ B := by
  have q : (2:ℝ) ^ (-20:ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  generalize (2:ℝ) ^ (-20:ℤ) = q2 at q ⊢
  nlinarith

theorem arith_row {A B : ℝ} (hA : 0 ≤ A) (h : 33 / 32 * A + 1 ≤ B) :
    (257 / 256) ^ 2 * (101 / 100 * A + (2:ℝ) ^ (-60:ℤ)) + (2:ℝ) ^ (-20:ℤ) ≤ B := by
  have q1 : (2:ℝ) ^ (-60:ℤ) ≤ 1 / 4 := by
    calc (2:ℝ) ^ (-60:ℤ) ≤ (2:ℝ) ^ (-2:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      _ = 1 / 4 := by norm_num [zpow_neg]
  have q2 : (2:ℝ) ^ (-20:ℤ) ≤ 1 / 4 := by
    calc (2:ℝ) ^ (-20:ℤ) ≤ (2:ℝ) ^ (-2:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      _ = 1 / 4 := by norm_num [zpow_neg]
  generalize (2:ℝ) ^ (-60:ℤ) = r1 at q1 ⊢
  generalize (2:ℝ) ^ (-20:ℤ) = r2 at q2 ⊢
  nlinarith

/-- The same finite conditions with a bound for every row (the bounds probe's per-unit form): `RV i` bounds the root of the sum of squares
of value row `i` times `n1`, `RG j` and `RU j` those of gate and up row `j` times `n2`. -/
structure RowBdW (L : Layer d H G m F) (RV : Fin G × HD m → ℝ) (RG RU : Fin F → ℝ) : Prop where
  n1 : ∀ c, (L.n1 c).fin ∧ |(L.n1 c).val| ≤ 2 ^ 20
  n2 : ∀ c, (L.n2 c).fin ∧ |(L.n2 c).val| ≤ 2 ^ 20
  qn : ∀ f, (L.qn f).fin ∧ |(L.qn f).val| ≤ 2 ^ 20
  kn : ∀ f, (L.kn f).fin ∧ |(L.kn f).val| ≤ 2 ^ 20
  q : ∀ i c, (L.q i c).fin ∧ |(L.q i c).val| ≤ 2 ^ 14
  k : ∀ i c, (L.k i c).fin ∧ |(L.k i c).val| ≤ 2 ^ 14
  v : ∀ i c, (L.v i c).fin ∧ |(L.v i c).val| ≤ 2 ^ 14
  o : ∀ c i, (L.o c i).fin
  g : ∀ j c, (L.g j c).fin ∧ |(L.g j c).val| ≤ 2 ^ 14
  u : ∀ j c, (L.u j c).fin ∧ |(L.u j c).val| ≤ 2 ^ 14
  dn : ∀ c j, (L.dn c j).fin
  vr : ∀ i, ∑ c, ((L.v i c).val * (L.n1 c).val) ^ 2 ≤ RV i ^ 2
  gr : ∀ j, ∑ c, ((L.g j c).val * (L.n2 c).val) ^ 2 ≤ RG j ^ 2
  ur : ∀ j, ∑ c, ((L.u j c).val * (L.n2 c).val) ^ 2 ≤ RU j ^ 2

/-- The arithmetic chain row by row: value bounds `GV i`, gate and up bounds `GG j`, `GU j`, hidden-unit bounds `HH j`; every output
channel `c` weighs them with the sizes of its output and down projection rows. -/
structure RowArW (grp : Fin H → Fin G) (L : Layer d H G m F) (D : ℝ) (RV GV : Fin G × HD m → ℝ) (RG RU GG GU HH : Fin F → ℝ)
    (Bd : ℝ) : Prop where
  dD : (d : ℝ) ≤ D ^ 2
  D0 : 0 ≤ D
  RV0 : ∀ i, 0 ≤ RV i
  RG0 : ∀ j, 0 ≤ RG j
  RU0 : ∀ j, 0 ≤ RU j
  gv : ∀ i, 33 / 32 * (RV i * D) + 1 ≤ GV i
  gg : ∀ j, 33 / 32 * (RG j * D) + 1 ≤ GG j
  gu : ∀ j, 33 / 32 * (RU j * D) + 1 ≤ GU j
  hh : ∀ j, 33 / 32 * ((GG j + 1) * GU j) + 1 ≤ HH j
  ba : ∀ c, 33 / 32 * ∑ i : Fin H × HD m, |(L.o c i).val| * (2 * GV (grp i.1, i.2)) + 1 ≤ Bd
  bm : ∀ c, 33 / 32 * ∑ j, |(L.dn c j).val| * HH j + 1 ≤ Bd
  GV2 : ∀ i, GV i ≤ 2 ^ 40
  GG2 : ∀ j, GG j ≤ 2 ^ 40
  GU2 : ∀ j, GU j ≤ 2 ^ 40
  HH2 : ∀ j, HH j ≤ 2 ^ 80
  SO2 : ∀ c, ∑ i, |(L.o c i).val| ≤ 2 ^ 40
  SD2 : ∀ c, ∑ j, |(L.dn c j).val| ≤ 2 ^ 20

/-- **A Qwen3 layer is bounded by its row norms** (row-by-row form).  For every sequence of at most `Tmax` rows whose entries are finite
and at most 2^56, both parts of the layer (attention with QK-norm, and SwiGLU MLP, each after its norm) return finite entries of size at
most `Bd`, on every machine that meets contract v2. -/
theorem layerBd_of_rowsW (hK : K.Ok2 eps m Tmax Ws Ns) (heps : 0 < eps) (grp : Fin H → Fin G) (L : Layer d H G m F)
    (hd : Sz2 Ns d) (hm : Sz2 Ns (2 * m)) (hm2 : 2 * m ≤ 1024)
    (hsq : Sh2 Ws (Fin H × HD m) (Fin d)) (hsk : Sh2 Ws (Fin G × HD m) (Fin d)) (hso : Sh2 Ws (Fin d) (Fin H × HD m))
    (hsg : Sh2 Ws (Fin F) (Fin d)) (hsd : Sh2 Ws (Fin d) (Fin F))
    {D Bd : ℝ} {RV GV : Fin G × HD m → ℝ} {RG RU GG GU HH : Fin F → ℝ} (hL : RowBdW L RV RG RU)
    (hA : RowArW grp L D RV GV RG RU GG GU HH Bd) :
    LayerBd2 K grp L Bd Tmax := by
  intro T x hT hx p c
  have dR : (d:ℝ) ≤ 2 ^ 16 := hd.real
  have hd0 : (0:ℝ) ≤ d := by positivity
  have hcd : Sz2 Ns (Fintype.card (Fin d)) := by rw [Fintype.card_fin]; exact hd
  have hcdD : (Fintype.card (Fin d) : ℝ) ≤ D ^ 2 := by rw [Fintype.card_fin]; exact hA.dD
  have h120 : (2:ℝ) ^ (120:ℤ) = 2 ^ 120 := by norm_num
  -- normalised rows: finite, at most 2^37
  have hnb : ∀ (w : Fin d → B16), (∀ c, (w c).fin ∧ |(w c).val| ≤ 2 ^ 20) → ∀ j c,
      (K.norm w x j c).fin ∧ |(K.norm w x j c).val| ≤ 2 ^ 37 := fun w hw j c =>
    norm_le37 hK heps w x j c (hw c).1 (hw c).2 (fun c => (hx j c).1) (fun c => (hx j c).2) hcd
  -- total size of the factors of a projection read after a norm
  have hsz54 : ∀ (W : Fin d → B16) (w : Fin d → B16) (j : Fin T), (∀ c, |(W c).val| ≤ 2 ^ 14) →
      (∀ c, (w c).fin ∧ |(w c).val| ≤ 2 ^ 20) → ∑ c, (|(W c).val| + |(K.norm w x j c).val|) ≤ (2:ℝ) ^ (54:ℤ) := by
    intro W w j hW hw
    have h2 := size_le2 W (K.norm w x j) (sum_le_card (fun c => (W c).val) hW) (fun c => (hnb w hw j c).2)
    rw [Fintype.card_fin] at h2
    have h54 : (2:ℝ) ^ (54:ℤ) = 2 ^ 54 := by norm_num
    rw [h54]
    have h3 : (d:ℝ) * 2 ^ 14 + d * 2 ^ 37 ≤ 2 ^ 16 * 2 ^ 14 + 2 ^ 16 * 2 ^ 37 := by nlinarith
    linarith
  -- an entry of a projection read after a norm, with a bound `R` for its row
  have hrow : ∀ {ι : Type} [Fintype ι] (W : ι → Fin d → B16) (w : Fin d → B16), Sh2 Ws ι (Fin d) →
      (∀ i c, (W i c).fin ∧ |(W i c).val| ≤ 2 ^ 14) → (∀ c, (w c).fin ∧ |(w c).val| ≤ 2 ^ 20) → ∀ (i : ι) {R G0 : ℝ}, 0 ≤ R →
      ∑ c, ((W i c).val * (w c).val) ^ 2 ≤ R ^ 2 → 33 / 32 * (R * D) + 1 ≤ G0 → G0 ≤ 2 ^ 40 →
      ∀ j, (K.lin W (K.norm w x) j i).fin ∧ |(K.lin W (K.norm w x) j i).val| ≤ G0 := by
    intro ι _ W w hs hW hw i R G0 hR0 hR hG hG2 j
    have h1 := row_l2 hK heps (W i) w x j (fun c => (hW i c).2.trans (by norm_num)) hw (hx j) hcd hR0 hA.D0 hR hcdD
    have hRD : 0 ≤ R * D := mul_nonneg hR0 hA.D0
    have hA1 : 101 / 100 * (R * D) + (2:ℝ) ^ (-60:ℤ) ≤ 2 ^ 100 := by
      have q1 : (2:ℝ) ^ (-60:ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
      generalize (2:ℝ) ^ (-60:ℤ) = r1 at q1 ⊢
      nlinarith
    obtain ⟨h3, h4⟩ := lin_le2 hK W (K.norm w x) j i hs (fun c => (hW i c).1) (fun c => (hnb w hw j c).1) h1 hA1
      (s := 54) (by norm_num) (by norm_num) (hsz54 (W i) w j (fun c => (hW i c).2) hw)
    exact ⟨h3, h4.trans (arith_row hRD hG)⟩
  -- queries and keys: below 2^52 before the QK-norm
  have hqk : ∀ {ι : Type} [Fintype ι] (W : ι → Fin d → B16), Sh2 Ws ι (Fin d) → (∀ i c, (W i c).fin ∧ |(W i c).val| ≤ 2 ^ 14) →
      ∀ j i, (K.lin W (K.norm L.n1 x) j i).fin ∧ |(K.lin W (K.norm L.n1 x) j i).val| ≤ 2 ^ 52 := by
    intro ι _ W hs hW j i
    have h1 := row_crude hK heps (W i) L.n1 x j (fun c => (hW i c).2) hL.n1 (hx j) hcd
    rw [Fintype.card_fin] at h1
    have q1 : (2:ℝ) ^ (-60:ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
    have hA1 : 101 / 100 * (2 ^ 34 * (d:ℝ)) + (2:ℝ) ^ (-60:ℤ) ≤ 2 ^ 51 := by
      generalize (2:ℝ) ^ (-60:ℤ) = r1 at q1 ⊢
      nlinarith
    obtain ⟨h3, h4⟩ := lin_le2 hK W (K.norm L.n1 x) j i hs (fun c => (hW i c).1) (fun c => (hnb L.n1 hL.n1 j c).1)
      (h1.trans hA1) (by norm_num) (s := 54) (by norm_num) (by norm_num) (hsz54 (W i) L.n1 j (fun c => (hW i c).2) hL.n1)
    refine ⟨h3, h4.trans ?_⟩
    have q2 : (2:ℝ) ^ (-20:ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
    generalize (2:ℝ) ^ (-20:ℤ) = r2 at q2 ⊢
    nlinarith
  -- the QK-norm keeps rows of size at most 2^52 below 2^31
  have hcard : Sz2 Ns (Fintype.card (HD m)) := by rw [cardHD]; exact hm
  have hcard2 : (Fintype.card (HD m) : ℝ) ≤ 1024 := by rw [cardHD]; exact_mod_cast hm2
  have hqkn : ∀ {n : ℕ} (w : HD m → B16), (∀ f, (w f).fin ∧ |(w f).val| ≤ 2 ^ 20) →
      ∀ (y : Fin n × Fin T → HD m → B16) (h : Fin n) (j : Fin T), (∀ f, (y (h, j) f).fin ∧ |(y (h, j) f).val| ≤ 2 ^ 52) →
      ∀ f, (K.norm w y (h, j) f).fin ∧ |(K.norm w y (h, j) f).val| ≤ 2 ^ 31 := by
    intro n w hw y h j hy f
    have h56 : (2:ℝ) ^ 52 ≤ (2:ℝ) ^ (56:ℤ) := by norm_num
    by_cases hw1 : (1:ℝ) ≤ |(w f).val|
    · obtain ⟨h1, h2⟩ := norm_bd2 hK heps w y (h, j) f (W := |(w f).val|) hw1 (hw f).2 (hw f).1 le_rfl
        (fun c => (hy c).1) (fun c => (hy c).2.trans h56) hcard
      refine ⟨h1, h2.trans ?_⟩
      have := (hw f).2
      calc 2 * |(w f).val| * (Fintype.card (HD m) : ℝ) ≤ 2 * 2 ^ 20 * 1024 := by
            apply mul_le_mul (by linarith) hcard2 (by positivity) (by positivity)
        _ ≤ 2 ^ 31 := by norm_num
    · obtain ⟨h1, h2⟩ := norm_bd2 hK heps w y (h, j) f (W := 1) le_rfl (by norm_num) (hw f).1 (by linarith)
        (fun c => (hy c).1) (fun c => (hy c).2.trans h56) hcard
      refine ⟨h1, h2.trans ?_⟩
      calc 2 * 1 * (Fintype.card (HD m) : ℝ) ≤ 2 * 1 * 1024 := by
            apply mul_le_mul_of_nonneg_left hcard2 (by norm_num)
        _ ≤ 2 ^ 31 := by norm_num
  -- queries and keys after the rotation: below 2^40
  have hq : ∀ h j f, (K.qRows L (K.norm L.n1 x) h j f).fin ∧ |(K.qRows L (K.norm L.n1 x) h j f).val| ≤ (2:ℝ) ^ (40:ℤ) := by
    intro h j f
    have hy : ∀ f, ((fun (i : Fin H × Fin T) f => K.lin L.q (K.norm L.n1 x) i.2 (i.1, f)) (h, j) f).fin ∧
        |((fun (i : Fin H × Fin T) f => K.lin L.q (K.norm L.n1 x) i.2 (i.1, f)) (h, j) f).val| ≤ 2 ^ 52 :=
      fun f => hqk L.q hsq hL.q j (h, f)
    obtain ⟨h1, h2⟩ := rope_bd2 hK (fun h p f => K.norm L.qn (fun (i : Fin H × Fin T) f => K.lin L.q (K.norm L.n1 x) i.2 (i.1, f)) (h, p) f)
      h j (B := 2 ^ 31) (by norm_num) (by norm_num) (fun f => (hqkn L.qn hL.qn _ h j hy f).1)
      (fun f => (hqkn L.qn hL.qn _ h j hy f).2) f
    exact ⟨h1, h2.trans (by rw [h40]; norm_num)⟩
  have hk : ∀ g j f, (K.kRows L (K.norm L.n1 x) g j f).fin ∧ |(K.kRows L (K.norm L.n1 x) g j f).val| ≤ (2:ℝ) ^ (40:ℤ) := by
    intro g j f
    have hy : ∀ f, ((fun (i : Fin G × Fin T) f => K.lin L.k (K.norm L.n1 x) i.2 (i.1, f)) (g, j) f).fin ∧
        |((fun (i : Fin G × Fin T) f => K.lin L.k (K.norm L.n1 x) i.2 (i.1, f)) (g, j) f).val| ≤ 2 ^ 52 :=
      fun f => hqk L.k hsk hL.k j (g, f)
    obtain ⟨h1, h2⟩ := rope_bd2 hK (fun h p f => K.norm L.kn (fun (i : Fin G × Fin T) f => K.lin L.k (K.norm L.n1 x) i.2 (i.1, f)) (h, p) f)
      g j (B := 2 ^ 31) (by norm_num) (by norm_num) (fun f => (hqkn L.kn hL.kn _ g j hy f).1)
      (fun f => (hqkn L.kn hL.kn _ g j hy f).2) f
    exact ⟨h1, h2.trans (by rw [h40]; norm_num)⟩
  -- values
  have hv : ∀ h j f, (K.vRows grp L (K.norm L.n1 x) h j f).fin ∧
      |(K.vRows grp L (K.norm L.n1 x) h j f).val| ≤ GV (grp h, f) :=
    fun h j f => hrow L.v L.n1 hsk hL.v hL.n1 (grp h, f) (hA.RV0 _) (hL.vr _) (hA.gv _) (hA.GV2 _) j
  have hGV1 : ∀ i, 1 ≤ GV i := fun i => by have := mul_nonneg (hA.RV0 i) hA.D0; linarith [hA.gv i]
  -- the heads average values: at most 2 GV
  have hhd : ∀ (i : Fin H × HD m), (K.heads grp L (K.norm L.n1 x) i.1 p i.2).fin ∧
      |(K.heads grp L (K.norm L.n1 x) i.1 p i.2).val| ≤ 2 * GV (grp i.1, i.2) := by
    intro i
    have h100 : ∀ i', GV i' ≤ (2:ℝ) ^ (100:ℤ) := fun i' => by
      rw [show (2:ℝ) ^ (100:ℤ) = 2 ^ 100 by norm_num]; exact (hA.GV2 i').trans (by norm_num)
    exact hK.attn_bd (K.qRows L (K.norm L.n1 x)) (fun h => K.kRows L (K.norm L.n1 x) (grp h)) (K.vRows grp L (K.norm L.n1 x))
      (cardHD m) (by rw [cardHD]; exact hm2) hT (fun a j f => hq a j f) (fun a j f => hk (grp a) j f)
      (fun a j f => ⟨(hv a j f).1, (hv a j f).2.trans (h100 _)⟩) i.1 p i.2 (GV (grp i.1, i.2)) (fun j _ => (hv i.1 j i.2).2)
  constructor
  · -- attention part: the output projection of the heads
    have hS : ∑ i, |(L.o c i).val * (K.heads grp L (K.norm L.n1 x) i.1 p i.2).val| ≤
        ∑ i : Fin H × HD m, |(L.o c i).val| * (2 * GV (grp i.1, i.2)) :=
      Finset.sum_le_sum fun i _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hhd i).2 (abs_nonneg _)
    have hA0 : 0 ≤ ∑ i : Fin H × HD m, |(L.o c i).val| * (2 * GV (grp i.1, i.2)) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (by linarith [hGV1 (grp i.1, i.2)])
    have hA2 : ∑ i : Fin H × HD m, |(L.o c i).val| * (2 * GV (grp i.1, i.2)) ≤ 2 ^ 100 := by
      calc ∑ i : Fin H × HD m, |(L.o c i).val| * (2 * GV (grp i.1, i.2)) ≤ ∑ i : Fin H × HD m, |(L.o c i).val| * (2 * 2 ^ 40) :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (by linarith [hA.GV2 (grp i.1, i.2)]) (abs_nonneg _)
        _ = (∑ i, |(L.o c i).val|) * (2 * 2 ^ 40) := (Finset.sum_mul _ _ _).symm
        _ ≤ 2 ^ 40 * (2 * 2 ^ 40) := mul_le_mul_of_nonneg_right (hA.SO2 c) (by norm_num)
        _ ≤ 2 ^ 100 := by norm_num
    have hcH : (Fintype.card (Fin H × HD m) : ℝ) ≤ 131072 := by exact_mod_cast hso.1
    have hsz : ∑ i, (|(L.o c i).val| + |(K.heads grp L (K.norm L.n1 x) i.1 p i.2).val|) ≤ (2:ℝ) ^ (59:ℤ) := by
      have h2 := size_le2 (L.o c) (fun i : Fin H × HD m => K.heads grp L (K.norm L.n1 x) i.1 p i.2) (hA.SO2 c)
        (X := 2 * 2 ^ 40) (fun i => (hhd i).2.trans (by linarith [hA.GV2 (grp i.1, i.2)]))
      have h59 : (2:ℝ) ^ (59:ℤ) = 2 ^ 59 := by norm_num
      rw [h59]
      have h3 : (Fintype.card (Fin H × HD m) : ℝ) * (2 * 2 ^ 40) ≤ 131072 * (2 * 2 ^ 40) :=
        mul_le_mul_of_nonneg_right hcH (by norm_num)
      linarith
    obtain ⟨h3, h4⟩ := lin_le2 hK L.o (fun p (i : Fin H × HD m) => K.heads grp L (K.norm L.n1 x) i.1 p i.2) p c hso (hL.o c)
      (fun i => (hhd i).1) hS hA2 (s := 59) (by norm_num) (by norm_num) hsz
    exact ⟨h3, h4.trans (arith_lin hA0 (hA.ba c))⟩
  · -- MLP part
    have hg : ∀ j, (K.lin L.g (K.norm L.n2 x) p j).fin ∧ |(K.lin L.g (K.norm L.n2 x) p j).val| ≤ GG j :=
      fun j => hrow L.g L.n2 hsg hL.g hL.n2 j (hA.RG0 j) (hL.gr j) (hA.gg j) (hA.GG2 j) p
    have hu : ∀ j, (K.lin L.u (K.norm L.n2 x) p j).fin ∧ |(K.lin L.u (K.norm L.n2 x) p j).val| ≤ GU j :=
      fun j => hrow L.u L.n2 hsg hL.u hL.n2 j (hA.RU0 j) (hL.ur j) (hA.gu j) (hA.GU2 j) p
    have hGG1 : ∀ j, 1 ≤ GG j := fun j => by have := mul_nonneg (hA.RG0 j) hA.D0; linarith [hA.gg j]
    have hGU1 : ∀ j, 1 ≤ GU j := fun j => by have := mul_nonneg (hA.RU0 j) hA.D0; linarith [hA.gu j]
    have hHH0 : ∀ j, 0 ≤ HH j := fun j => by
      have : (0:ℝ) ≤ (GG j + 1) * GU j := mul_nonneg (by linarith [hGG1 j]) (by linarith [hGU1 j])
      linarith [hA.hh j]
    have hh : ∀ j, (K.hidden L (K.norm L.n2 x) p j).fin ∧ |(K.hidden L (K.norm L.n2 x) p j).val| ≤ HH j := by
      intro j
      obtain ⟨s1, s2⟩ := hK.silu_bd (fun i : Fin T × Fin F => K.lin L.g (K.norm L.n2 x) i.1 i.2) (p, j) (hg j).1
      have s3 : |(K.silu (fun i : Fin T × Fin F => K.lin L.g (K.norm L.n2 x) i.1 i.2) (p, j)).val| ≤ GG j + 1 :=
        s2.trans (by have := (hg j).2; simp only; linarith)
      have hP : |(K.silu (fun i : Fin T × Fin F => K.lin L.g (K.norm L.n2 x) i.1 i.2) (p, j)).val *
          (K.lin L.u (K.norm L.n2 x) p j).val| ≤ (GG j + 1) * GU j := by
        rw [abs_mul]; exact mul_le_mul s3 (hu j).2 (abs_nonneg _) (by linarith [hGG1 j])
      have hP2 : (GG j + 1) * GU j ≤ (2 ^ 40 + 1) * 2 ^ 40 :=
        mul_le_mul (by linarith [hA.GG2 j]) (hA.GU2 j) (by linarith [hGU1 j]) (by norm_num)
      have hP3 : |(K.silu (fun i : Fin T × Fin F => K.lin L.g (K.norm L.n2 x) i.1 i.2) (p, j)).val *
          (K.lin L.u (K.norm L.n2 x) p j).val| ≤ (2:ℝ) ^ (120:ℤ) := by
        rw [h120]; exact hP.trans (hP2.trans (by norm_num))
      have hm1 := hK.mul_ok (K.silu (fun i : Fin T × Fin F => K.lin L.g (K.norm L.n2 x) i.1 i.2))
        (fun i : Fin T × Fin F => K.lin L.u (K.norm L.n2 x) i.1 i.2) (p, j) s1 (hu j).1 hP3
      have he := abs_le_of_close (hm1.err hP3)
      refine ⟨hm1.fin, he.trans ?_⟩
      have h134 : (2:ℝ) ^ (-134:ℤ) ≤ 1 := (two_zpow_small (by norm_num)).trans (by norm_num)
      have hP0 : (0:ℝ) ≤ (GG j + 1) * GU j := mul_nonneg (by linarith [hGG1 j]) (by linarith [hGU1 j])
      have hh2 := hA.hh j
      simp only at hP ⊢
      generalize (2:ℝ) ^ (-134:ℤ) = q at h134 ⊢
      linarith
    have hS : ∑ j, |(L.dn c j).val * (K.hidden L (K.norm L.n2 x) p j).val| ≤ ∑ j, |(L.dn c j).val| * HH j :=
      Finset.sum_le_sum fun j _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hh j).2 (abs_nonneg _)
    have hA0 : 0 ≤ ∑ j, |(L.dn c j).val| * HH j := Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (hHH0 j)
    have hA2 : ∑ j, |(L.dn c j).val| * HH j ≤ 2 ^ 100 := by
      calc ∑ j, |(L.dn c j).val| * HH j ≤ ∑ j, |(L.dn c j).val| * 2 ^ 80 :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hA.HH2 j) (abs_nonneg _)
        _ = (∑ j, |(L.dn c j).val|) * 2 ^ 80 := (Finset.sum_mul _ _ _).symm
        _ ≤ 2 ^ 20 * 2 ^ 80 := mul_le_mul_of_nonneg_right (hA.SD2 c) (by norm_num)
        _ = 2 ^ 100 := by norm_num
    have hcF : (Fintype.card (Fin F) : ℝ) ≤ 131072 := by exact_mod_cast hsd.1
    have hsz : ∑ j, (|(L.dn c j).val| + |(K.hidden L (K.norm L.n2 x) p j).val|) ≤ (2:ℝ) ^ (98:ℤ) := by
      have h2 := size_le2 (L.dn c) (K.hidden L (K.norm L.n2 x) p) (hA.SD2 c) (X := 2 ^ 80) (fun j => (hh j).2.trans (hA.HH2 j))
      have h98 : (2:ℝ) ^ (98:ℤ) = 2 ^ 98 := by norm_num
      rw [h98]
      have h3 : (Fintype.card (Fin F) : ℝ) * 2 ^ 80 ≤ 131072 * 2 ^ 80 := mul_le_mul_of_nonneg_right hcF (by norm_num)
      linarith
    obtain ⟨h3, h4⟩ := lin_le2 hK L.dn (K.hidden L (K.norm L.n2 x)) p c hsd (hL.dn c) (fun j => (hh j).1) hS hA2
      (s := 98) (by norm_num) (by norm_num) hsz
    exact ⟨h3, h4.trans (arith_lin hA0 (hA.bm c))⟩

/-- **A Qwen3 layer is bounded by its row norms** (uniform form: one bound for all value rows, one for all gate rows, one for all up
rows, one for the sizes of all output rows and one for all down rows).  For every sequence of at most `Tmax` rows whose entries are finite
and at most 2^56, both parts of the layer return finite entries of size at most `Bd`, on every machine that meets contract v2. -/
theorem layerBd_of_rows (hK : K.Ok2 eps m Tmax Ws Ns) (heps : 0 < eps) (grp : Fin H → Fin G) (L : Layer d H G m F)
    (hd : Sz2 Ns d) (hm : Sz2 Ns (2 * m)) (hm2 : 2 * m ≤ 1024)
    (hsq : Sh2 Ws (Fin H × HD m) (Fin d)) (hsk : Sh2 Ws (Fin G × HD m) (Fin d)) (hso : Sh2 Ws (Fin d) (Fin H × HD m))
    (hsg : Sh2 Ws (Fin F) (Fin d)) (hsd : Sh2 Ws (Fin d) (Fin F))
    {D RV RG RU SO SD GV GG GU HH Bd : ℝ} (hL : RowBd L RV RG RU SO SD) (hA : RowAr d D RV RG RU SO SD GV GG GU HH Bd) :
    LayerBd2 K grp L Bd Tmax := by
  have hGV0 : 0 ≤ GV := by have := mul_nonneg hA.RV0 hA.D0; linarith [hA.gv]
  have hGG0 : 0 ≤ GG := by have := mul_nonneg hA.RG0 hA.D0; linarith [hA.gg]
  have hGU0 : 0 ≤ GU := by have := mul_nonneg hA.RU0 hA.D0; linarith [hA.gu]
  have hHH0 : 0 ≤ HH := by
    have : (0:ℝ) ≤ (GG + 1) * GU := mul_nonneg (by linarith) hGU0
    linarith [hA.hh]
  have hW : RowBdW L (fun _ => RV) (fun _ => RG) (fun _ => RU) :=
    ⟨hL.n1, hL.n2, hL.qn, hL.kn, hL.q, hL.k, hL.v, hL.o, hL.g, hL.u, hL.dn, hL.vr, hL.gr, hL.ur⟩
  have hAW : RowArW grp L D (fun _ => RV) (fun _ => GV) (fun _ => RG) (fun _ => RU) (fun _ => GG) (fun _ => GU) (fun _ => HH) Bd := by
    refine ⟨hA.dD, hA.D0, fun _ => hA.RV0, fun _ => hA.RG0, fun _ => hA.RU0, fun _ => hA.gv, fun _ => hA.gg, fun _ => hA.gu,
      fun _ => hA.hh, fun c => ?_, fun c => ?_, fun _ => hA.GV2, fun _ => hA.GG2, fun _ => hA.GU2, fun _ => hA.HH2,
      fun c => (hL.os c).trans hA.SO2, fun c => (hL.ds c).trans hA.SD2⟩
    · beta_reduce
      have e : ∑ i : Fin H × HD m, |(L.o c i).val| * (2 * GV) = (∑ i, |(L.o c i).val|) * (2 * GV) := (Finset.sum_mul _ _ _).symm
      have h1 : (∑ i, |(L.o c i).val|) * (2 * GV) ≤ SO * (2 * GV) := mul_le_mul_of_nonneg_right (hL.os c) (by linarith)
      have h2 := hA.ba
      rw [e]; linarith
    · beta_reduce
      have e : ∑ j, |(L.dn c j).val| * HH = (∑ j, |(L.dn c j).val|) * HH := (Finset.sum_mul _ _ _).symm
      have h1 : (∑ j, |(L.dn c j).val|) * HH ≤ SD * HH := mul_le_mul_of_nonneg_right (hL.ds c) hHH0
      have h2 := hA.bm
      rw [e]; linarith
  intro T x hT hx p c
  exact layerBd_of_rowsW hK heps grp L hd hm hm2 hsq hsk hso hsg hsd hW hAW x hT hx p c

/-- the conditions on one layer (uniform form), with the numbers of its certificate -/
def LayerCert (d : ℕ) (L : Layer d H G m F) (Bd : ℝ) : Prop :=
  ∃ D RV RG RU SO SD GV GG GU HH : ℝ, RowBd L RV RG RU SO SD ∧ RowAr d D RV RG RU SO SD GV GG GU HH Bd

/-- the conditions on one layer (row-by-row form), with the numbers of its certificate -/
def LayerCertW (grp : Fin H → Fin G) (L : Layer d H G m F) (Bd : ℝ) : Prop :=
  ∃ (D : ℝ) (RV GV : Fin G × HD m → ℝ) (RG RU GG GU HH : Fin F → ℝ), RowBdW L RV RG RU ∧ RowArW grp L D RV GV RG RU GG GU HH Bd

theorem layerBd_of_cert (hK : K.Ok2 eps m Tmax Ws Ns) (heps : 0 < eps) (grp : Fin H → Fin G) (L : Layer d H G m F)
    (hd : Sz2 Ns d) (hm : Sz2 Ns (2 * m)) (hm2 : 2 * m ≤ 1024)
    (hsq : Sh2 Ws (Fin H × HD m) (Fin d)) (hsk : Sh2 Ws (Fin G × HD m) (Fin d)) (hso : Sh2 Ws (Fin d) (Fin H × HD m))
    (hsg : Sh2 Ws (Fin F) (Fin d)) (hsd : Sh2 Ws (Fin d) (Fin F)) {Bd : ℝ} (hC : LayerCert d L Bd) :
    LayerBd2 K grp L Bd Tmax := by
  obtain ⟨D, RV, RG, RU, SO, SD, GV, GG, GU, HH, hL, hA⟩ := hC
  exact layerBd_of_rows hK heps grp L hd hm hm2 hsq hsk hso hsg hsd hL hA

theorem layerBd_of_certW (hK : K.Ok2 eps m Tmax Ws Ns) (heps : 0 < eps) (grp : Fin H → Fin G) (L : Layer d H G m F)
    (hd : Sz2 Ns d) (hm : Sz2 Ns (2 * m)) (hm2 : 2 * m ≤ 1024)
    (hsq : Sh2 Ws (Fin H × HD m) (Fin d)) (hsk : Sh2 Ws (Fin G × HD m) (Fin d)) (hso : Sh2 Ws (Fin d) (Fin H × HD m))
    (hsg : Sh2 Ws (Fin F) (Fin d)) (hsd : Sh2 Ws (Fin d) (Fin F)) {Bd : ℝ} (hC : LayerCertW grp L Bd) :
    LayerBd2 K grp L Bd Tmax := by
  obtain ⟨D, RV, GV, RG, RU, GG, GU, HH, hL, hA⟩ := hC
  exact layerBd_of_rowsW hK heps grp L hd hm hm2 hsq hsk hso hsg hsd hL hA

end NetSem2
