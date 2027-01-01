/-
M3.HeadAThm: the head theorem for an added layer in layer-A form (see M3.HeadAGen), with the profile, slack, size and margin facts
as real-number hypotheses about the known query vector Qv and the two designed key vectors KPv (peak class) and KFv (fallback).
-/
import M3.HeadAGen

open scoped BigOperators
open B16 NetSem

namespace NetSem2.M3

open Cert

variable {K : Kernel} {eps : ℝ} {Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}

/-- an ordinary key vector, by its bounds -/
def OrdKeyV (y : HD 64 → ℝ) : Prop := y (0, 63) ≤ -17600 ∧ -18300 ≤ y (0, 63) ∧ ∀ f, f ≠ (0, 63) → |y f| ≤ 68

/-- the real-number facts of one head (proven per head) -/
structure HeadNums (Qv KPv KFv : HD 64 → ℝ) (δ : ℕ) (NQ : Fin 64 → ℝ) (Ptgt Poth Flo Fhi Omax SP SF SO : ℝ) : Prop where
  pk : ∀ n : ℕ, n < 4096 → n = δ → Ptgt ≤ exDot 1000000 Qv KPv n
  po : ∀ n : ℕ, n < 4096 → n ≠ δ → exDot 1000000 Qv KPv n ≤ Poth
  fl : ∀ n : ℕ, n < 4096 → Flo ≤ exDot 1000000 Qv KFv n ∧ exDot 1000000 Qv KFv n ≤ Fhi
  od : ∀ n : ℕ, n < 4096 → ∀ y, OrdKeyV y → exDot 1000000 Qv y n ≤ Omax
  sp : sig * ∑ i, psz Qv i * psz KPv i + 64 * (2:ℝ) ^ (-80:ℤ) ≤ SP
  sf : sig * ∑ i, psz Qv i * psz KFv i + 64 * (2:ℝ) ^ (-80:ℤ) ≤ SF
  so : ∀ y, OrdKeyV y → sig * ∑ i, psz Qv i * psz y i + 64 * (2:ℝ) ^ (-80:ℤ) ≤ SO
  nq0 : ∀ i, 0 ≤ NQ i
  nq : ∀ i, Qv (0, i) ^ 2 + Qv (1, i) ^ 2 ≤ NQ i ^ 2
  zp : ∑ i, NQ i * (if i.val < 62 then 2256 else 0) + SP ≤ 4096 * Real.sqrt 128
  zf : ∑ i, NQ i * (if i.val = 62 then 14464 else 0) + SF ≤ 4096 * Real.sqrt 128
  zo : ∑ i, NQ i * (if i.val = 63 then 18303 else 97) + SO ≤ 4096 * Real.sqrt 128
  kp : ∀ i : Fin 64, KPv (0, i) ^ 2 + KPv (1, i) ^ 2 ≤ (if i.val < 62 then 2256 else 0) ^ 2
  kf : ∀ i : Fin 64, KFv (0, i) ^ 2 + KFv (1, i) ^ 2 ≤ (if i.val = 62 then 14464 else 0) ^ 2
  m1 : Poth + SP + 200 * Real.sqrt 128 ≤ Ptgt - SP
  m2 : Fhi + SF + 200 * Real.sqrt 128 ≤ Ptgt - SP
  m3 : Omax + SO + 200 * Real.sqrt 128 ≤ Ptgt - SP
  m4 : Poth + SP + 200 * Real.sqrt 128 ≤ Flo - SF
  m5 : Omax + SO + 200 * Real.sqrt 128 ≤ Flo - SF

theorem ordkeyv_norm {y : HD 64 → ℝ} (hy : OrdKeyV y) (i : Fin 64) :
    y (0, i) ^ 2 + y (1, i) ^ 2 ≤ (if i.val = 63 then 18303 else 97) ^ 2 := by
  obtain ⟨h1, h2, h3⟩ := hy
  have hb1 : |y (1, i)| ≤ 68 := h3 (1, i) (by intro h; have := congrArg Prod.fst h; simp at this)
  have hs1 : y (1, i) ^ 2 ≤ 4624 := by
    have := sq_abs (y (1, i)); nlinarith [abs_nonneg (y (1, i))]
  split_ifs with hi
  · have hi' : i = 63 := Fin.ext hi
    subst hi'
    have : y (0, 63) ^ 2 ≤ 18300 ^ 2 := by nlinarith
    nlinarith
  · have hb0 : |y (0, i)| ≤ 68 := h3 (0, i) (by
      intro h; apply hi; have := congrArg Prod.snd h; simp at this; rw [this]; rfl)
    have hs0 : y (0, i) ^ 2 ≤ 4624 := by have := sq_abs (y (0, i)); nlinarith [abs_nonneg (y (0, i))]
    nlinarith

theorem sqrt_card128 : Real.sqrt (Fintype.card (HD 64)) = Real.sqrt 128 := by
  congr 1

/-- the size precondition of the attention clauses from known query and key values -/
theorem size_class {K : Kernel} {eps base : ℝ} {Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}
    (hK : K.Ok3 eps base 64 Tmax Pmax Ws Ns) {T H G : ℕ} (X : Fin H → Fin T → HD 64 → B16) (Y : Fin G → Fin T → HD 64 → B16)
    (h : Fin H) (g : Fin G) (p j : Fin T) (hp : p.val < Pmax) (hj : j.val < Pmax)
    (hX : ∀ f, (X h p f).fin ∧ |(X h p f).val| ≤ (2:ℝ) ^ (40:ℤ)) (hY : ∀ f, (Y g j f).fin ∧ |(Y g j f).val| ≤ (2:ℝ) ^ (40:ℤ))
    (Qv y : HD 64 → ℝ) (hQ : ∀ f, (X h p f).val = Qv f) (hy : ∀ f, (Y g j f).val = y f) (NQ NY : Fin 64 → ℝ)
    (hNQ0 : ∀ i, 0 ≤ NQ i) (hNY0 : ∀ i, 0 ≤ NY i) (hNQ : ∀ i, Qv (0, i) ^ 2 + Qv (1, i) ^ 2 ≤ NQ i ^ 2)
    (hNY : ∀ i, y (0, i) ^ 2 + y (1, i) ^ 2 ≤ NY i ^ 2) (S : ℝ)
    (hS : sig * ∑ i, psz Qv i * psz y i + 64 * (2:ℝ) ^ (-80:ℤ) ≤ S) :
    ∑ f, |(K.rope X h p f).val * (K.rope Y g j f).val| ≤ ∑ i, NQ i * NY i + S := by
  have hz := rot_dot_size hK X Y h g p j hp hj (fun f => (hX f).1) (fun f => (hX f).2) (fun f => (hY f).1) (fun f => (hY f).2)
    NQ NY hNQ0 hNY0 (fun i => by rw [hQ, hQ]; exact hNQ i) (fun i => by rw [hy, hy]; exact hNY i)
  have e1 : (fun f => (X h p f).val) = Qv := funext hQ
  have e2 : (fun f => (Y g j f).val) = y := funext hy
  rw [e1, e2] at hz
  have : ((64 : ℕ) : ℝ) = 64 := by norm_num
  rw [this] at hz
  linarith

/-- the exact dot product and the slack from known query and key values -/
theorem exd_class {T : ℕ} (x y : HD 64 → B16) (p j : Fin T) (hj : j ≤ p) (Qv yv : HD 64 → ℝ) (hQ : ∀ f, (x f).val = Qv f)
    (hy : ∀ f, (y f).val = yv f) :
    exD 1000000 x y p j = exDot 1000000 Qv yv ((p.val - j.val : ℕ) : ℝ) ∧
      slk x y = sig * ∑ i, psz Qv i * psz yv i + 64 * (2:ℝ) ^ (-80:ℤ) := by
  have e1 : (fun f => (x f).val) = Qv := funext hQ
  have e2 : (fun f => (y f).val) = yv := funext hy
  constructor
  · unfold exD; rw [e1, e2, Nat.cast_sub (Fin.le_def.mp hj)]
  · unfold slk; rw [e1, e2]; norm_num

set_option maxHeartbeats 8000000 in
/-- **one head at a designed query position** (layer-A form) -/
theorem head_des (hK : K.Ok3 eps 1000000 64 Tmax Pmax Ws Ns)
    (heps : eps = ((1:ℕ):ℝ) / ((1000000:ℕ):ℝ)) (hd : Sz2 Ns 1024) (hm : Sz2 Ns 128)
    (hsq : Sh2 Ws (Fin 16 × HD 64) (Fin 1024)) (hsk : Sh2 Ws (Fin 8 × HD 64) (Fin 1024))
    {Qr Kr Vr : List RowSpec} {vq : Nat} {qn kn prim sigb veto vprim : List Nat} {drows : List (List Nat)} {Rrow : List Int}
    {Rq qhat : List (List Nat)} {RqR : List Int} {Rk khat : List (List Nat)} {RkR : List Int} {key Rv : List (List Nat)}
    {cls : List Nat} {NH cP cF ND : Nat}
    (D : LayerData Qr Kr Vr vq qn kn prim sigb veto vprim drows Rrow Rq qhat RqR Rk khat RkR key Rv cls NH cP cF ND)
    (A : Layer 1024 16 8 64 3072) (hAn1 : ∀ c, A.n1 c = bv 16256) (hAq : ∀ i c, A.q i c = bentry Qr vq (flatQ i) c)
    (hAk : ∀ i c, A.k i c = bentry Kr vq (flatQ i) c) (hAv : ∀ i c, A.v i c = bentry Vr vq (flatQ i) c)
    (hAqn : ∀ f, A.qn f = bv (qn.getD (flatF f) 0)) (hAkn : ∀ f, A.kn f = bv (kn.getD (flatF f) 0))
    (hqf : ∀ i c, (A.q i c).fin) (hkf : ∀ i c, (A.k i c).fin) (hvf : ∀ i c, (A.v i c).fin)
    (hqb : ∀ i, ∑ c, |(A.q i c).val| ≤ 2 ^ 14) (hkb : ∀ i, ∑ c, |(A.k i c).val| ≤ 2 ^ 14)
    (hvb : ∀ i, ∑ c, |(A.v i c).val| ≤ 2 ^ 14)
    (hqnb : ∀ f, (A.qn f).fin ∧ |(A.qn f).val| ≤ 2 ^ 20) (hknb : ∀ f, (A.kn f).fin ∧ |(A.kn f).val| ≤ 2 ^ 20)
    (grp : Fin 16 → Fin 8) {T : ℕ} (hT4 : T ≤ 4096) (hTm : T ≤ Tmax) (hPm : 4096 ≤ Pmax)
    (x : Fin T → Fin 1024 → B16) (cl : Fin T → ℕ)
    (hdes : ∀ j, cl j < ND → ∀ c, x j c = bv ((drows.getD (cl j) []).getD c.val 0))
    (hord : ∀ j, ND ≤ cl j → (∀ c, (x j c).fin ∧ |(x j c).val| ≤ 2 ^ 20) ∧ ∃ Kv : ℝ, 18000 ≤ Kv ∧
      ∑ c, vecV vq 1024 c * (x j c).val + (∑ c, |vecV vq 1024 c * (x j c).val|) / 100 ≤ -Kv * rho eps (x j))
    (h : Fin 16) (hh : h.val < NH) (p : Fin T) (hp : cl p < ND) {δ : ℕ} {NQ : Fin 64 → ℝ}
    {Ptgt Poth Flo Fhi Omax SP SF SO : ℝ}
    (N : HeadNums (fun f => (bv ((qhat.getD h.val []).getD (flatF f) 0)).val) (fun f => (bv ((key.getD cP []).getD (flatF f) 0)).val)
      (fun f => (bv ((key.getD cF []).getD (flatF f) 0)).val) δ NQ Ptgt Poth Flo Fhi Omax SP SF SO) :
    (∀ js : Fin T, js.val + δ = p.val → cl js < ND → cls.getD (cl js) 0 = cP → ∀ f,
      (K.heads grp A (K.norm A.n1 x) h p f).fin ∧
        (K.heads grp A (K.norm A.n1 x) h p f).val = (bv ((Rv.getD (cl js) []).getD (flatF f) 0)).val) ∧
    ((∀ js : Fin T, js.val + δ = p.val → ¬ (cl js < ND ∧ cls.getD (cl js) 0 = cP)) →
      (∃ j0 : Fin T, j0 ≤ p ∧ cl j0 < ND ∧ cls.getD (cl j0) 0 = cF) →
      ∀ f, (K.heads grp A (K.norm A.n1 x) h p f).fin ∧ (K.heads grp A (K.norm A.n1 x) h p f).val = 0) ∧
    (∀ f, (K.heads grp A (K.norm A.n1 x) h p f).fin ∧ |(K.heads grp A (K.norm A.n1 x) h p f).val| ≤ 2 ^ 28 ∧
      ∀ Bf : ℝ, (∀ j ≤ p, |(K.vRows grp A (K.norm A.n1 x) h j f).val| ≤ Bf) →
        |(K.heads grp A (K.norm A.n1 x) h p f).val| ≤ 2 * Bf) ∧
    (∀ h' : Fin 16, ∀ f, (K.heads grp A (K.norm A.n1 x) h' p f).fin ∧
      |(K.heads grp A (K.norm A.n1 x) h' p f).val| ≤ 2 ^ 28) := by
  have heps0 : 0 < eps := by rw [heps]; norm_num
  have heps1 : eps ≤ 1 / 10 ^ 5 := by rw [heps]; norm_num
  have hw1 : ∀ c, (A.n1 c).fin ∧ (A.n1 c).val = 1 := fun c => by rw [hAn1]; exact bv_one
  have hext := D.cextra
  simp only [chkExtra, Bool.and_eq_true, decide_eq_true_eq] at hext
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hlq, hlk⟩, hlkh⟩, hvp⟩, hcl⟩, hcP⟩, hcF⟩, hPF⟩, hRvN⟩, hRvF⟩ := hext
  have hab : ∀ j c, (K.norm A.n1 x j c).fin ∧ |(K.norm A.n1 x j c).val| ≤ 2 * 1024 := by
    intro j c
    by_cases hj : cl j < ND
    · exact (des_norm hK heps hd D.crows A.n1 hw1 x j (cl j) hj (hdes j hj)).2.1 c
    · have h := ord_norm2 hK.toOk2 heps0 hw1 (by norm_num) hd x j (hord j (by omega)).1 c
      exact ⟨h.1, h.2.1⟩
  have hm2 : Sz2 Ns (2 * 64) := hm
  have hin := fun j => inner_bd2 hK.toOk2 heps0 true A (by norm_num) hd hm2 (by norm_num) hsq hsk hqf hqb
    hkf hkb hqnb hknb (K.norm A.n1 x) j (hab j)
  have hqa : ∀ a' j f, (K.qRows A (K.norm A.n1 x) a' j f).fin ∧ |(K.qRows A (K.norm A.n1 x) a' j f).val| ≤ (2:ℝ) ^ (40:ℤ) :=
    fun a' j f => ⟨((hin j).1 a' f).1, ((hin j).1 a' f).2.trans (by norm_num)⟩
  have hka : ∀ a' j f, (K.kRows A (K.norm A.n1 x) (grp a') j f).fin ∧
      |(K.kRows A (K.norm A.n1 x) (grp a') j f).val| ≤ (2:ℝ) ^ (40:ℤ) :=
    fun a' j f => ⟨((hin j).2 (grp a') f).1, ((hin j).2 (grp a') f).2.trans (by norm_num)⟩
  have hvbd : ∀ a' j f, (K.vRows grp A (K.norm A.n1 x) a' j f).fin ∧ |(K.vRows grp A (K.norm A.n1 x) a' j f).val| ≤ 2 ^ 27 := by
    intro a' j f
    have := lin_bd2 hK.toOk2 A.v (K.norm A.n1 x) j (grp a', f) hsk (fun c => hvf _ c) (fun c => (hab j c).1)
      (sum_prod_le _ _ (hvb (grp a', f)) (fun c => (hab j c).2) (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
      (s := 24) (by
        rw [Finset.sum_add_distrib]
        have h2 : ∑ c : Fin 1024, |(K.norm A.n1 x j c).val| ≤ ∑ _c : Fin 1024, (2 * 1024 : ℝ) :=
          Finset.sum_le_sum fun c _ => (hab j c).2
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
        have h1 := hvb (grp a', f)
        have : (2:ℝ) ^ (24:ℤ) = 16777216 := by norm_num
        push_cast at h2
        linarith)
    refine ⟨this.1, this.2.trans ?_⟩
    have : (2:ℝ) ^ ((24:ℤ) - 124) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
    linarith
  have hva : ∀ a' j f, (K.vRows grp A (K.norm A.n1 x) a' j f).fin ∧ |(K.vRows grp A (K.norm A.n1 x) a' j f).val| ≤ (2:ℝ) ^ (100:ℤ) :=
    fun a' j f => ⟨(hvbd a' j f).1, (hvbd a' j f).2.trans (by norm_num)⟩
  -- positions
  have hpT : p.val < 4096 := lt_of_lt_of_le p.isLt hT4
  have hpP : p.val < Pmax := lt_of_lt_of_le hpT hPm
  have hjP : ∀ j : Fin T, j ≤ p → j.val < Pmax := fun j hj => lt_of_le_of_lt (Fin.le_def.mp hj) hpP
  -- query, keys, values
  obtain ⟨hQ, -, -⟩ := des_rows hK heps hd hm hsq hsk D A hAn1 hAq hAk hAv hAqn hAkn hqf hkf hvf hqb hkb hvb x p (cl p) hp (hdes p hp)
  have hQ' := hQ h hh
  have hkey_des : ∀ j : Fin T, cl j < ND → ∀ g : Fin 8, ∀ f,
      (K.norm A.kn (fun (i : Fin 8 × Fin T) f => K.lin A.k (K.norm A.n1 x) i.2 (i.1, f)) (g, j) f).fin ∧
      (K.norm A.kn (fun (i : Fin 8 × Fin T) f => K.lin A.k (K.norm A.n1 x) i.2 (i.1, f)) (g, j) f).val =
        (bv ((key.getD (cls.getD (cl j) 0) []).getD (flatF f) 0)).val ∧
      |(K.norm A.kn (fun (i : Fin 8 × Fin T) f => K.lin A.k (K.norm A.n1 x) i.2 (i.1, f)) (g, j) f).val| ≤ (2:ℝ) ^ (40:ℤ) :=
    fun j hj => (des_rows hK heps hd hm hsq hsk D A hAn1 hAq hAk hAv hAqn hAkn hqf hkf hvf hqb hkb hvb x j (cl j) hj (hdes j hj)).2.1
  have hval_des : ∀ j : Fin T, cl j < ND → ∀ g : Fin 8, ∀ f, (K.lin A.v (K.norm A.n1 x) j (g, f)).fin ∧
      (K.lin A.v (K.norm A.n1 x) j (g, f)).val = (bv ((Rv.getD (cl j) []).getD (flatF f) 0)).val :=
    fun j hj => (des_rows hK heps hd hm hsq hsk D A hAn1 hAq hAk hAv hAqn hAkn hqf hkf hvf hqb hkb hvb x j (cl j) hj (hdes j hj)).2.2
  have hkey_ord : ∀ j : Fin T, ND ≤ cl j → ∀ g : Fin 8,
      (∀ f, (K.norm A.kn (fun (i : Fin 8 × Fin T) f => K.lin A.k (K.norm A.n1 x) i.2 (i.1, f)) (g, j) f).fin) ∧
      OrdKeyV (fun f => (K.norm A.kn (fun (i : Fin 8 × Fin T) f => K.lin A.k (K.norm A.n1 x) i.2 (i.1, f)) (g, j) f).val) := by
    intro j hj g
    obtain ⟨hxf, Kv, hKv, hv⟩ := hord j hj
    obtain ⟨h1, h2, h3, h4⟩ := ord_key hK heps0 heps1 hd hm hsk A hAn1 hAk hAkn D.cordk x j hxf hKv hv g
    exact ⟨h1, h2, h3, h4⟩
  have hcls_all : ∀ j : Fin T, cl j < ND → cls.getD (cl j) 0 = cP ∨ cls.getD (cl j) 0 = cF := by
    intro j hj
    have := all_range hcl (cl j) hj
    simpa [Bool.or_eq_true, beq_iff_eq] using this
  have hdist : ∀ j : Fin T, j ≤ p → p.val - j.val < 4096 := fun j hj => by
    have := Fin.le_def.mp hj; omega
  have hdelta : ∀ j : Fin T, j ≤ p → (j.val + δ = p.val ↔ p.val - j.val = δ) := fun j hj => by
    have := Fin.le_def.mp hj
    constructor
    · intro h1; omega
    · intro h1; omega
  -- key rows finite and moderate at every visible position
  have hxk : ∀ j : Fin T, j ≤ p → ∀ f,
      (K.norm A.kn (fun (i : Fin 8 × Fin T) f => K.lin A.k (K.norm A.n1 x) i.2 (i.1, f)) (grp h, j) f).fin ∧
      |(K.norm A.kn (fun (i : Fin 8 × Fin T) f => K.lin A.k (K.norm A.n1 x) i.2 (i.1, f)) (grp h, j) f).val| ≤ (2:ℝ) ^ (40:ℤ) := by
    intro j hj f
    by_cases hd' : cl j < ND
    · exact ⟨(hkey_des j hd' (grp h) f).1, (hkey_des j hd' (grp h) f).2.2⟩
    · obtain ⟨h1, h2, h3, h4⟩ := hkey_ord j (by omega) (grp h)
      refine ⟨h1 f, ?_⟩
      have h40 : (2:ℝ) ^ (40:ℤ) = 2 ^ 40 := by norm_num
      rw [h40]
      by_cases hf : f = (0, 63)
      · subst hf
        rw [abs_le]; constructor <;> linarith
      · exact (h4 f hf).trans (by norm_num)
  -- the three kinds of key rows: exact dot product + slack, and size
  have hP : ∀ j : Fin T, j ≤ p → cl j < ND → cls.getD (cl j) 0 = cP →
      (j.val + δ = p.val → Ptgt - SP ≤ exD 1000000 (K.norm A.qn (fun (i : Fin 16 × Fin T) f => K.lin A.q (K.norm A.n1 x) i.2 (i.1, f)) (h, p))
          (K.norm A.kn (fun (i : Fin 8 × Fin T) f => K.lin A.k (K.norm A.n1 x) i.2 (i.1, f)) (grp h, j)) p j -
        slk (K.norm A.qn (fun (i : Fin 16 × Fin T) f => K.lin A.q (K.norm A.n1 x) i.2 (i.1, f)) (h, p))
          (K.norm A.kn (fun (i : Fin 8 × Fin T) f => K.lin A.k (K.norm A.n1 x) i.2 (i.1, f)) (grp h, j))) ∧
      (j.val + δ ≠ p.val → exD 1000000 (K.norm A.qn (fun (i : Fin 16 × Fin T) f => K.lin A.q (K.norm A.n1 x) i.2 (i.1, f)) (h, p))
          (K.norm A.kn (fun (i : Fin 8 × Fin T) f => K.lin A.k (K.norm A.n1 x) i.2 (i.1, f)) (grp h, j)) p j +
        slk (K.norm A.qn (fun (i : Fin 16 × Fin T) f => K.lin A.q (K.norm A.n1 x) i.2 (i.1, f)) (h, p))
          (K.norm A.kn (fun (i : Fin 8 × Fin T) f => K.lin A.k (K.norm A.n1 x) i.2 (i.1, f)) (grp h, j)) ≤ Poth + SP) := by
    intro j hj hd' hc
    obtain ⟨e1, e2⟩ := exd_class _ _ p j hj _ _ (fun f => (hQ' f).2.1) (fun f => by rw [(hkey_des j hd' (grp h) f).2.1, hc])
    rw [e1, e2]
    constructor
    · intro hjd
      have := N.pk _ (hdist j hj) ((hdelta j hj).mp hjd)
      linarith [N.sp]
    · intro hjd
      have := N.po _ (hdist j hj) (fun h' => hjd ((hdelta j hj).mpr h'))
      linarith [N.sp]
  have hF : ∀ j : Fin T, j ≤ p → cl j < ND → cls.getD (cl j) 0 = cF →
      Flo - SF ≤ exD 1000000 (K.norm A.qn (fun (i : Fin 16 × Fin T) f => K.lin A.q (K.norm A.n1 x) i.2 (i.1, f)) (h, p))
          (K.norm A.kn (fun (i : Fin 8 × Fin T) f => K.lin A.k (K.norm A.n1 x) i.2 (i.1, f)) (grp h, j)) p j -
        slk (K.norm A.qn (fun (i : Fin 16 × Fin T) f => K.lin A.q (K.norm A.n1 x) i.2 (i.1, f)) (h, p))
          (K.norm A.kn (fun (i : Fin 8 × Fin T) f => K.lin A.k (K.norm A.n1 x) i.2 (i.1, f)) (grp h, j)) ∧
      exD 1000000 (K.norm A.qn (fun (i : Fin 16 × Fin T) f => K.lin A.q (K.norm A.n1 x) i.2 (i.1, f)) (h, p))
          (K.norm A.kn (fun (i : Fin 8 × Fin T) f => K.lin A.k (K.norm A.n1 x) i.2 (i.1, f)) (grp h, j)) p j +
        slk (K.norm A.qn (fun (i : Fin 16 × Fin T) f => K.lin A.q (K.norm A.n1 x) i.2 (i.1, f)) (h, p))
          (K.norm A.kn (fun (i : Fin 8 × Fin T) f => K.lin A.k (K.norm A.n1 x) i.2 (i.1, f)) (grp h, j)) ≤ Fhi + SF := by
    intro j hj hd' hc
    obtain ⟨e1, e2⟩ := exd_class _ _ p j hj _ _ (fun f => (hQ' f).2.1) (fun f => by rw [(hkey_des j hd' (grp h) f).2.1, hc])
    rw [e1, e2]
    have := N.fl _ (hdist j hj)
    constructor
    · linarith [N.sf, this.1]
    · linarith [N.sf, this.2]
  have hO : ∀ j : Fin T, j ≤ p → ND ≤ cl j →
      exD 1000000 (K.norm A.qn (fun (i : Fin 16 × Fin T) f => K.lin A.q (K.norm A.n1 x) i.2 (i.1, f)) (h, p))
          (K.norm A.kn (fun (i : Fin 8 × Fin T) f => K.lin A.k (K.norm A.n1 x) i.2 (i.1, f)) (grp h, j)) p j +
        slk (K.norm A.qn (fun (i : Fin 16 × Fin T) f => K.lin A.q (K.norm A.n1 x) i.2 (i.1, f)) (h, p))
          (K.norm A.kn (fun (i : Fin 8 × Fin T) f => K.lin A.k (K.norm A.n1 x) i.2 (i.1, f)) (grp h, j)) ≤ Omax + SO := by
    intro j hj hd'
    obtain ⟨-, hy⟩ := hkey_ord j hd' (grp h)
    obtain ⟨e1, e2⟩ := exd_class _ _ p j hj _ _ (fun f => (hQ' f).2.1) (fun f => rfl)
    rw [e1, e2]
    have := N.od _ (hdist j hj) _ hy
    linarith [N.so _ hy]
  have hsz : ∀ j ≤ p, ∑ f, |(K.qRows A (K.norm A.n1 x) h p f).val * (K.kRows A (K.norm A.n1 x) (grp h) j f).val| ≤
      4096 * Real.sqrt (Fintype.card (HD 64)) := by
    intro j hj
    rw [sqrt_card128]
    by_cases hd' : cl j < ND
    · rcases hcls_all j hd' with hc | hc
      · have := size_class hK (fun h p f => K.norm A.qn (fun (i : Fin 16 × Fin T) f => K.lin A.q (K.norm A.n1 x) i.2 (i.1, f)) (h, p) f)
          (fun g j f => K.norm A.kn (fun (i : Fin 8 × Fin T) f => K.lin A.k (K.norm A.n1 x) i.2 (i.1, f)) (g, j) f) h (grp h) p j hpP
          (hjP j hj) (fun f => ⟨(hQ' f).1, (hQ' f).2.2⟩) (hxk j hj) _ _ (fun f => (hQ' f).2.1)
          (fun f => by rw [(hkey_des j hd' (grp h) f).2.1, hc]) NQ (fun i => if i.val < 62 then 2256 else 0) N.nq0
          (fun i => by split_ifs <;> norm_num) N.nq N.kp SP N.sp
        exact this.trans N.zp
      · have := size_class hK (fun h p f => K.norm A.qn (fun (i : Fin 16 × Fin T) f => K.lin A.q (K.norm A.n1 x) i.2 (i.1, f)) (h, p) f)
          (fun g j f => K.norm A.kn (fun (i : Fin 8 × Fin T) f => K.lin A.k (K.norm A.n1 x) i.2 (i.1, f)) (g, j) f) h (grp h) p j hpP
          (hjP j hj) (fun f => ⟨(hQ' f).1, (hQ' f).2.2⟩) (hxk j hj) _ _ (fun f => (hQ' f).2.1)
          (fun f => by rw [(hkey_des j hd' (grp h) f).2.1, hc]) NQ (fun i => if i.val = 62 then 14464 else 0) N.nq0
          (fun i => by split_ifs <;> norm_num) N.nq N.kf SF N.sf
        exact this.trans N.zf
    · obtain ⟨-, hy⟩ := hkey_ord j (by omega) (grp h)
      have := size_class hK (fun h p f => K.norm A.qn (fun (i : Fin 16 × Fin T) f => K.lin A.q (K.norm A.n1 x) i.2 (i.1, f)) (h, p) f)
        (fun g j f => K.norm A.kn (fun (i : Fin 8 × Fin T) f => K.lin A.k (K.norm A.n1 x) i.2 (i.1, f)) (g, j) f) h (grp h) p j hpP
        (hjP j hj) (fun f => ⟨(hQ' f).1, (hQ' f).2.2⟩) (hxk j hj) _ _ (fun f => (hQ' f).2.1) (fun f => rfl) NQ
        (fun i => if i.val = 63 then 18303 else 97) N.nq0 (fun i => by split_ifs <;> norm_num) N.nq (ordkeyv_norm hy) SO (N.so _ hy)
      exact this.trans N.zo
  have hs128 := sqrt_card128
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- exact copy
    intro js hjs hd' hc f
    have hjsp : js ≤ p := Fin.le_def.mpr (by omega)
    have hpk := head_pick hK (by norm_num) (fun h p f => K.norm A.qn (fun (i : Fin 16 × Fin T) f => K.lin A.q (K.norm A.n1 x) i.2 (i.1, f)) (h, p) f)
      (fun g j f => K.norm A.kn (fun (i : Fin 8 × Fin T) f => K.lin A.k (K.norm A.n1 x) i.2 (i.1, f)) (g, j) f)
      (K.vRows grp A (K.norm A.n1 x)) grp (by norm_num) hTm hqa hka hva h p js hjsp hpP (fun f => ⟨(hQ' f).1, (hQ' f).2.2⟩)
      hxk hsz (Ptgt - SP) ((hP js hjsp hd' hc).1 hjs) ?_ f ?_
    · refine ⟨hpk.1, hpk.2.trans ?_⟩
      exact (hval_des js hd' (grp h) f).2
    · intro j hj hne
      rw [hs128]
      by_cases hdj : cl j < ND
      · rcases hcls_all j hdj with hcj | hcj
        · have hjd : j.val + δ ≠ p.val := by
            intro h'; apply hne; apply Fin.ext; omega
          linarith [(hP j hj hdj hcj).2 hjd, N.m1]
        · linarith [(hF j hj hdj hcj).2, N.m2]
      · linarith [hO j hj (by omega), N.m3]
    · have hv := (hval_des js hd' (grp h) f).2
      show Nrm (K.lin A.v (K.norm A.n1 x) js (grp h, f))
      unfold Nrm; rw [hv]
      have := all_range (all_range hRvN (cl js) hd') (flatF f) (flatF_lt f)
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this
      rcases this with h0 | h1
      · left; exact val_eq_zero_of_iv h0
      · exact nrm_of_ex h1
  · -- exact zero
    intro hnone ⟨j0, hj0, hd0, hc0⟩ f
    have hz := head_zero hK (by norm_num) (fun h p f => K.norm A.qn (fun (i : Fin 16 × Fin T) f => K.lin A.q (K.norm A.n1 x) i.2 (i.1, f)) (h, p) f)
      (fun g j f => K.norm A.kn (fun (i : Fin 8 × Fin T) f => K.lin A.k (K.norm A.n1 x) i.2 (i.1, f)) (g, j) f)
      (K.vRows grp A (K.norm A.n1 x)) grp (by norm_num) hTm hqa hka hva h p hpP (fun f => ⟨(hQ' f).1, (hQ' f).2.2⟩) hxk hsz
      (fun j => cl j < ND ∧ cls.getD (cl j) 0 = cF) (Flo - SF) j0 hj0 ⟨hd0, hc0⟩ ?_ ?_ f ?_
    · exact hz
    · intro j hj ⟨hdj, hcj⟩
      exact (hF j hj hdj hcj).1
    · intro j hj hnot
      rw [hs128]
      by_cases hdj : cl j < ND
      · rcases hcls_all j hdj with hcj | hcj
        · have hjd : j.val + δ ≠ p.val := fun h' => hnone j h' ⟨hdj, hcj⟩
          linarith [(hP j hj hdj hcj).2 hjd, N.m4]
        · exact absurd ⟨hdj, hcj⟩ hnot
      · linarith [hO j hj (by omega), N.m5]
    · intro j hj ⟨hdj, hcj⟩
      show (K.lin A.v (K.norm A.n1 x) j (grp h, f)).val = 0
      rw [(hval_des j hdj (grp h) f).2]
      have := all_range hRvF (cl j) hdj
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at this
      rcases this with h1 | h1
      · exact absurd hcj h1
      · have := all_range h1 (flatF f) (flatF_lt f)
        simp only [beq_iff_eq] at this
        exact val_eq_zero_of_iv this
  · -- bounded
    intro f
    have hb := head_bd hK (fun h p f => K.norm A.qn (fun (i : Fin 16 × Fin T) f => K.lin A.q (K.norm A.n1 x) i.2 (i.1, f)) (h, p) f)
      (fun g j f => K.norm A.kn (fun (i : Fin 8 × Fin T) f => K.lin A.k (K.norm A.n1 x) i.2 (i.1, f)) (g, j) f)
      (K.vRows grp A (K.norm A.n1 x)) grp (by norm_num) hTm hqa hka hva h p f (2 ^ 27) (fun j _ => (hvbd h j f).2)
    refine ⟨hb.1, hb.2.trans (by norm_num), fun Bf hBf => ?_⟩
    exact (head_bd hK (fun h p f => K.norm A.qn (fun (i : Fin 16 × Fin T) f => K.lin A.q (K.norm A.n1 x) i.2 (i.1, f)) (h, p) f)
      (fun g j f => K.norm A.kn (fun (i : Fin 8 × Fin T) f => K.lin A.k (K.norm A.n1 x) i.2 (i.1, f)) (g, j) f)
      (K.vRows grp A (K.norm A.n1 x)) grp (by norm_num) hTm hqa hka hva h p f Bf hBf).2
  · -- every head, also those without a designed role, is finite and bounded at p
    intro h' f
    have hb := head_bd hK (fun h p f => K.norm A.qn (fun (i : Fin 16 × Fin T) f => K.lin A.q (K.norm A.n1 x) i.2 (i.1, f)) (h, p) f)
      (fun g j f => K.norm A.kn (fun (i : Fin 8 × Fin T) f => K.lin A.k (K.norm A.n1 x) i.2 (i.1, f)) (g, j) f)
      (K.vRows grp A (K.norm A.n1 x)) grp (by norm_num) hTm hqa hka hva h' p f (2 ^ 27) (fun j _ => (hvbd h' j f).2)
    exact ⟨hb.1, hb.2.trans (by norm_num)⟩

end NetSem2.M3
