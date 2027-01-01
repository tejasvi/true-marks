/-
M3.Sat3: **contract v3 can be met.**  The machine of NetSem2.Sat2 (`ideal2`: every exact result rounded once to a nearest bfloat16;
exponentials below e^-104 count as zero, as in single precision; a residual addition of exact sum 0 gives plus zero) meets
`Kernel.Ok3` for every eps, rope base, head size, Pmax, matrix shapes and norm lengths, and for sequences of at most 262144 tokens
(the bound of the attention clauses of contract v2 and stage one).  In particular with the constants of the M3 theorem
(eps = 1/10^6, rope base 10^6, head size 2*64, Tmax = Pmax = 4096, the shapes of Qwen3-0.6B): `contract3_qwen`.
* contract v2 (`Ok2`): NetSem2.ideal_ok2;
* rms_tight, lin_exact24, lin_fp32: the result is the exact value rounded once (t = the exact value, error 0);
* rope_ok, attn_pick: the clauses of stage one's contract (`Kernel.Ok`), proved for the same machine in NetSem.ideal_ok;
* attn_near, attn_zero: a position whose score is 200 or more below the top has weight exactly 0 (fexp cuts at -104), and every other
  visible position carries the shared value (or 0), so the exact output is that value and rounding returns it (`attn_exact_shared`).
(Its namespace is NetSem2.)
-/
import NetSem2.Contract3
import NetSem2.Sat2

open scoped BigOperators
open B16 NetSem

namespace NetSem2

/-- the top score is the score of a position that is not below any other visible one -/
theorem top_eq {T : ℕ} (s : Fin T → ℝ) (p js : Fin T) (hjs : js ≤ p) (htop : ∀ j ≤ p, s j ≤ s js) : top s p = s js := by
  unfold top
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun j hj => htop j (Finset.mem_filter.mp hj).2
  · exact Finset.le_sup' s (show js ∈ Finset.univ.filter (fun j => j ≤ p) from Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjs⟩)

/-- a position 200 or more below the top score has weight exactly 0 -/
theorem wgt_far {T : ℕ} (s : Fin T → ℝ) (p js j : Fin T) (hjs : js ≤ p) (htop : ∀ j ≤ p, s j ≤ s js)
    (hfar : s j + 200 ≤ s js) : wgt s p j = 0 := by
  unfold wgt
  split_ifs with hj
  · rw [top_eq s p js hjs htop]
    have h1 : fexp (s j - s js) = 0 := by
      unfold fexp
      rw [if_pos (by linarith)]
    rw [h1, zero_div]
  · rfl

/-- **the exact attention output is the shared value**: if every visible position within 200 of the top score (the score of js)
carries the value of js, the softmax-weighted sum is exactly that value -/
theorem attn_exact_shared {T : ℕ} (s : Fin T → ℝ) (p js : Fin T) (hjs : js ≤ p) (htop : ∀ j ≤ p, s j ≤ s js) (u : Fin T → ℝ)
    (hu : ∀ j ≤ p, s js < s j + 200 → u j = u js) : ∑ j, wgt s p j * u j = u js := by
  obtain ⟨-, w2⟩ := wgt_facts s p
  have e : ∀ j, wgt s p j * u j = wgt s p j * u js := by
    intro j
    by_cases hj : j ≤ p
    · by_cases hn : s js < s j + 200
      · rw [hu j hj hn]
      · rw [wgt_far s p js j hjs htop (by linarith), zero_mul, zero_mul]
    · have h0 : wgt s p j = 0 := by unfold wgt; rw [if_neg hj]
      rw [h0, zero_mul, zero_mul]
  rw [Finset.sum_congr rfl fun j _ => e j, ← Finset.sum_mul, w2, one_mul]

/-- **the machine of NetSem2.Sat2 meets contract v3** (sequences of at most 262144 tokens) -/
theorem ideal_ok3 {eps base : ℝ} {m0 Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ} (hT : Tmax ≤ 262144) :
    (ideal2 eps base).Ok3 eps base m0 Tmax Pmax Ws Ns where
  toOk2 := ideal_ok2 hT
  rms_tight := fun x i _ _ _ c _ => ⟨_, by rw [sub_self, abs_zero]; positivity, rnd_ok _⟩
  lin_exact24 := fun w x p i _ _ _ _ _ _ _ _ _ => rnd_ok _
  rope_ok := (ideal_ok (eps := eps) (base := base) (m0 := m0) (Pmax := Pmax) (Ws := Ws) (Ns := Ns)).rope_ok
  attn_pick := fun q k v hc hc2 hT' => (ideal_ok (eps := eps) (base := base) (m0 := m0) (Pmax := Pmax) (Ws := Ws) (Ns := Ns)).attn_pick
    q k v hc hc2 (hT'.trans hT)
  attn_near := by
    intro T H κ _ q k v _ _ _ _ _ hv a p js hjs _ htop hsh f _
    have ht : ∑ j, wgt (fun j => score (q a p) (k a j)) p j * (v a j f).val = (v a js f).val :=
      attn_exact_shared (fun j => score (q a p) (k a j)) p js hjs htop (fun j => (v a j f).val)
        (fun j hj hn => by show (v a j f).val = (v a js f).val; rw [hsh j hj hn f])
    have hr := rnd_ok (∑ j, wgt (fun j => score (q a p) (k a j)) p j * (v a j f).val)
    have hx : (rnd (∑ j, wgt (fun j => score (q a p) (k a j)) p j * (v a j f).val)).val = (v a js f).val := hr.exact (hv a js f).1 ht
    refine ⟨hr.fin, ?_⟩
    show |(rnd (∑ j, wgt (fun j => score (q a p) (k a j)) p j * (v a j f).val)).val - (v a js f).val| ≤ _
    rw [hx, sub_self, abs_zero]
    positivity
  attn_zero := by
    intro T H κ _ q k v _ _ _ _ _ _ a p js hjs _ htop f hz
    have hzs : (v a js f).val = 0 := hz js hjs (by linarith)
    have ht : ∑ j, wgt (fun j => score (q a p) (k a j)) p j * (v a j f).val = (v a js f).val :=
      attn_exact_shared (fun j => score (q a p) (k a j)) p js hjs htop (fun j => (v a j f).val)
        (fun j hj hn => by show (v a j f).val = (v a js f).val; rw [hz j hj hn, hzs])
    have hr := rnd_ok (∑ j, wgt (fun j => score (q a p) (k a j)) p j * (v a j f).val)
    refine ⟨hr.fin, ?_⟩
    show (rnd (∑ j, wgt (fun j => score (q a p) (k a j)) p j * (v a j f).val)).val = 0
    exact tiny_round (by rw [ht, hzs, abs_zero]; positivity)
  lin_fp32 := fun w x p i _ _ _ _ _ => ⟨_, by rw [sub_self, abs_zero]; positivity, rnd_ok _⟩

/-- **some machine meets contract v3**, for every choice of eps, rope base, head size, Pmax, shapes and norm lengths, and every
Tmax up to 262144 -/
theorem contract3_satisfiable (eps base : ℝ) (m0 Tmax Pmax : ℕ) (Ws : Finset (ℕ × ℕ)) (Ns : Finset ℕ) (hT : Tmax ≤ 262144) :
    ∃ K : Kernel, K.Ok3 eps base m0 Tmax Pmax Ws Ns := ⟨ideal2 eps base, ideal_ok3 hT⟩

/-! ### the constants and shapes of the M3 theorem (Qwen3-0.6B) -/

/-- the matrix shapes (outputs, terms) of the block layers and of the output head of Qwen3-0.6B: q, k, o, gate/up, down, head -/
def WsQ : Finset (ℕ × ℕ) := {(2048, 1024), (1024, 1024), (1024, 2048), (3072, 1024), (1024, 3072), (151936, 1024)}

/-- the norm lengths of Qwen3-0.6B: the stream (1024) and the query/key norms (128) -/
def NsQ : Finset ℕ := {1024, 128}

/-- the eight shape facts of M3Inst.Blk.QShapes for WsQ, NsQ -/
theorem shapesQ : Sz2 NsQ 1024 ∧ Sz2 NsQ 128 ∧ Sh2 WsQ (Fin 16 × HD 64) (Fin 1024) ∧ Sh2 WsQ (Fin 8 × HD 64) (Fin 1024) ∧
    Sh2 WsQ (Fin 1024) (Fin 16 × HD 64) ∧ Sh2 WsQ (Fin 3072) (Fin 1024) ∧ Sh2 WsQ (Fin 1024) (Fin 3072) ∧
    Sh2 WsQ (Fin 151936) (Fin 1024) := by
  have c1 : Fintype.card (Fin 16 × HD 64) = 2048 := by simp [HD]
  have c2 : Fintype.card (Fin 8 × HD 64) = 1024 := by simp [HD]
  unfold Sz2 Sh2
  refine ⟨⟨by norm_num, by simp [NsQ]⟩, ⟨by norm_num, by simp [NsQ]⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simp
  · rw [c1]; simp [WsQ]
  · simp
  · rw [c2]; simp [WsQ]
  · rw [c1]; norm_num
  · rw [c1]; simp [WsQ]
  · simp
  · simp [WsQ]
  · simp
  · simp [WsQ]
  · simp
  · simp [WsQ]

/-- **contract v3 can be met with the constants and shapes of the M3 theorem**: eps = 1/10^6, rope base 10^6, head size 2*64,
Tmax = Pmax = 4096 (= M3Inst.Blk.Lmax), the shapes WsQ and norm lengths NsQ -/
theorem contract3_qwen : ∃ K : Kernel, K.Ok3 (((1:ℕ):ℝ) / ((1000000:ℕ):ℝ)) 1000000 64 4096 4096 WsQ NsQ :=
  contract3_satisfiable _ _ _ _ _ _ _ (by norm_num)

end NetSem2
