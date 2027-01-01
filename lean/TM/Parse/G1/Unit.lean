/-
TM.Parse.G1.Unit: the joint paper's gate theorem for one class unit of a read layer.

The joint paper's `VC.TB.gate_all` (VC/TemplateBGateOwn.lean, copied unchanged; sha256 in VC/COPIED_VC.sha256) states the gate of
every unit of its 4B read layer: the class units 0 .. 1303 and the constant unit 1304.  Its two cases for a class unit,
`VC.TB.gate_own` (the own token: exactly 128) and `VC.TB.gate_mark_neg` (another ordinary token, or a MARK: at most -128), do not
depend on that layer's unit count.  `gate_unit` is gate_all's class-unit case for one unit of any read layer with the joint paper's
construction, without the constant unit and without the cover of 0 .. 1303; `markIn_of_markIn1` turns the hand-over of layer 1
(`TM.Parse.MarkIn1`, over TM.Parse.FeatC) into the joint paper's `VC.TB.MarkIn` (over VC.TB.FeatCol, the same four fields).
-/
import VC.TemplateBGateOwn
import TM.Parse.GateFacts

open scoped BigOperators
open B16 NetSem NetSem2

namespace TM.Parse.G1

open VC.TB

/-- a head feature of TM.Parse as the joint paper's feature column (the same four fields) -/
def toCol (f : FeatC) : FeatCol := ⟨f.col, f.src, f.oe, f.head⟩

@[simp] theorem toCol_col (f : FeatC) : (toCol f).col = f.col := rfl
@[simp] theorem toCol_src (f : FeatC) : (toCol f).src = f.src := rfl
@[simp] theorem toCol_oe (f : FeatC) : (toCol f).oe = f.oe := rfl
@[simp] theorem toCol_head (f : FeatC) : (toCol f).head = f.head := rfl

/-- **the hand-over of layer 1 is the joint paper's hand-over** with the ten anchors and the feature columns as FeatCol -/
theorem markIn_of_markIn1 {K : Kernel} {T : ℕ} {x y1 : Fin T → Fin 2560 → B16} {p : Fin T} {feats : List FeatC}
    {ordAt : Fin T → Prop} (h : MarkIn1 K x y1 p feats ordAt) : MarkIn K x y1 p anc (feats.map toCol) ordAt where
  anchor := h.anchor
  feat := by
    intro f hf c hc js hjs
    obtain ⟨f', hf', rfl⟩ := List.mem_map.mp hf
    exact h.feat f' hf' c hc js hjs
  rest := by
    intro c hc hf
    exact h.rest c hc (fun f' hf' => hf (toCol f') (List.mem_map_of_mem hf'))

/-- **the gate of one class unit of a read layer at a mark** (VC.TB.gate_all's class-unit case, for any unit count): the stored
gate of unit u is finite and either exactly 128 or at most -128, and it is 128 exactly when the place of u holds an ordinary token
equal to its class's token.  The checks: the unit's row against the gate matrix (unitChk), the own token's row (ownChk, brkChk), the
gate row's entries (hwfin, hw, from the block check), and the gate check of every other ordinary token's row (hgok) -/
theorem gate_unit {K : Kernel} {eps base : ℝ} {Tmax Pmax F : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}
    (hK : K.Ok3 eps base 64 Tmax Pmax Ws Ns) (heps : eps = 1 / 1000000) (hd : Sz2 Ns 2560)
    (hsh : Sh2 Ws (Fin F) (Fin 2560))
    {T : ℕ} (x y1 : Fin T → Fin 2560 → B16) (p : Fin T) (anc : List Nat) (feats : List FeatCol) (ordAt : Fin T → Prop)
    (hin : MarkIn K x y1 p anc feats ordAt)
    (hanc : anc = [1, 3, 6, 8, 9, 10, 11, 13, 15, 17])
    (hfeat : ∀ f ∈ feats, f.col ∉ anc ∧ f.oe ≤ -45 ∧ f.head + 1 ≤ p.val)
    (hord : ∀ js, ordAt js → ∀ c, (x js c).fin ∧ |(x js c).val| ≤ (2:ℝ) ^ (56:ℤ))
    (vq : ℕ) (hvA : ∀ a ∈ anc, Cert.fld vq a % 32768 = 0) (hvF : ∀ f ∈ feats, Cert.fld vq f.col % 32768 = 0)
    (rows : List Cert.RowSpec) (featsU : List FeatCol) (hsubU : ∀ f ∈ featsU, f ∈ feats)
    (u : UnitG) (cols : List ℕ) (g : GSpec) (od : OwnData) (rowOf : ℕ → ℕ) (tokAt : Fin T → ℕ)
    (hchk : unitChk rows anc featsU cols g u = true)
    (hown : ownChk (rowOf g.tok) cols g u od = true)
    (hbrk : brkChk (rowOf g.tok) od.R = true)
    (hhead : u.head + 1 ≤ p.val) (hk : u.k < F)
    (hwfin : ∀ c : Fin 2560, (Cert.bentry rows vq u.k c.val).fin)
    (hw : ∑ c : Fin 2560, |(Cert.bentry rows vq u.k c.val).val| ≤ (2:ℝ) ^ (83:ℤ))
    (hx : ∀ js, ordAt js → ∀ c, x js c = Cert.rowE (rowOf (tokAt js)) 2560 c)
    (hgok : ∀ js, ordAt js → g.tok ≠ tokAt js →
      gsum (rowOf (tokAt js)) cols g / rho eps (Cert.rowE (rowOf (tokAt js)) 2560) ≤ (g.bs : ℝ) / 2 ^ 40) :
    (K.lin (fun (j : Fin F) (c : Fin 2560) => Cert.bentry rows vq j.val c.val) (K.norm (fun _ => Cert.bv 16256) y1) p
      ⟨u.k, hk⟩).fin ∧
    ((K.lin (fun (j : Fin F) (c : Fin 2560) => Cert.bentry rows vq j.val c.val) (K.norm (fun _ => Cert.bv 16256) y1) p
        ⟨u.k, hk⟩).val = 128 ∨
      (K.lin (fun (j : Fin F) (c : Fin 2560) => Cert.bentry rows vq j.val c.val) (K.norm (fun _ => Cert.bv 16256) y1) p
        ⟨u.k, hk⟩).val ≤ -128) ∧
    ((K.lin (fun (j : Fin F) (c : Fin 2560) => Cert.bentry rows vq j.val c.val) (K.norm (fun _ => Cert.bv 16256) y1) p
        ⟨u.k, hk⟩).val = 128 ↔
      ∃ js : Fin T, js.val + u.head + 1 = p.val ∧ ordAt js ∧ tokAt js = g.tok) := by
  classical
  let js : Fin T := ⟨p.val - (u.head + 1), by omega⟩
  have hjs : js.val + u.head + 1 = p.val := by simp only [js]; omega
  have hjsu : ∀ js' : Fin T, js'.val + u.head + 1 = p.val → js' = js := fun js' h => Fin.ext (by simp only [js]; omega)
  by_cases hjo : ordAt js
  · by_cases htok : tokAt js = g.tok
    · -- the own token
      have hown' := hown
      rw [← htok] at hown'
      have hbrk' := hbrk
      rw [← htok] at hbrk'
      obtain ⟨hf, hv⟩ := gate_own hK heps hd hsh x y1 p anc feats ordAt hin hanc hfeat hord vq hvA hvF rows u hk
        cols g featsU hsubU hchk hwfin js hjs hjo (rowOf (tokAt js)) (hx js hjo) od hown' hbrk'
      exact ⟨hf, Or.inl hv, ⟨fun _ => ⟨js, hjs, hjo, htok⟩, fun _ => hv⟩⟩
    · -- another ordinary token
      obtain ⟨hf, hv⟩ := gate_mark_neg hK heps hd hsh x y1 p anc feats ordAt hin hanc hfeat hord vq hvA hvF rows u hk
        cols g featsU hsubU hchk hwfin hw js hjs
        (Or.inl ⟨hjo, rowOf (tokAt js), hx js hjo, hgok js hjo (fun h => htok h.symm)⟩)
      refine ⟨hf, Or.inr hv, ⟨fun h => absurd h (by linarith), fun h => ?_⟩⟩
      obtain ⟨js', hjs', -, htok'⟩ := h
      have := hjsu js' hjs'
      subst this
      exact absurd htok' htok
  · -- a MARK at the place
    obtain ⟨hf, hv⟩ := gate_mark_neg hK heps hd hsh x y1 p anc feats ordAt hin hanc hfeat hord vq hvA hvF rows u hk
      cols g featsU hsubU hchk hwfin hw js hjs (Or.inr hjo)
    refine ⟨hf, Or.inr hv, ⟨fun h => absurd h (by linarith), fun h => ?_⟩⟩
    obtain ⟨js', hjs', hjo', -⟩ := h
    have := hjsu js' hjs'
    subst this
    exact absurd hjo' hjo

end TM.Parse.G1
