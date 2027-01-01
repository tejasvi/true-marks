/-
TM.Parse.MarkChain: **one parse layer without heads on the whole stream.**  The invariant `StreamInv` of the stream at a text:
every row of a token other than MARK is its input row, every MARK row is in integer form with its integer row, 0 on the veto's
support.  A layer without heads that passes intLayerOK and BlockOK keeps the invariant, with the next integer rows, when the
regime of the integer model holds at every MARK (`step_noh`): other rows by the joint paper's quiet lemma (NetSem2.layer_quiet2
from TableOK and BlockOK), MARK rows by TM.Parse.MarkLayerInt.layer_int.
-/
import TM.Parse.MarkLayerInt
import TM.Parse.Veto

set_option maxRecDepth 100000

open scoped BigOperators
open B16 NetSem NetSem2

namespace TM.Parse

open Cert

variable {K : Kernel} {eps base : ℝ} {Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}

/-- the full veto is 0 at the anchors -/
theorem vq_anc : ∀ a ∈ anc, fld Models.Qwen3_4B.vq a % 32768 = 0 := by decide +kernel

/-- an integer row that is 0 from column 2560 on is its own extension -/
theorem zN_eq {z : ℕ → ℤ} (h : ∀ c, 2560 ≤ c → z c = 0) : zN (fun c : Fin 2560 => z c.val) = z := by
  funext c
  unfold zN
  split_ifs with hc
  · rfl
  · exact (h c (by omega)).symm

/-- a MARK row in integer form is finite and at most 1 in size -/
theorem IntRow.bound {y : Fin 2560 → B16} {z : Fin 2560 → ℤ} (h : IntRow y z) (c : Fin 2560) :
    (y c).fin ∧ |(y c).val| ≤ 1 := by
  refine ⟨h.fin c, ?_⟩
  by_cases hc : c.val ∈ anc
  · rw [h.at_anc c hc]; norm_num
  · rw [h.at_code c hc, abs_mul, abs_of_pos (by positivity : (0:ℝ) < (2:ℝ) ^ (-14:ℤ))]
    have hz : |(z c : ℝ)| ≤ 256 := by exact_mod_cast h.small c
    calc |(z c : ℝ)| * (2:ℝ) ^ (-14:ℤ) ≤ 256 * (2:ℝ) ^ (-14:ℤ) := by gcongr
      _ ≤ 1 := by norm_num

/-- **the invariant of the stream** at a text ts (isM: the MARK token; E: the input rows; Zr j: the integer row of the MARK row
j) -/
structure StreamInv {V T : ℕ} (vq : ℕ) (E : Fin V → Fin 2560 → B16) (isM : Fin V → Prop) (ts : Fin T → Fin V)
    (Zr : Fin T → ℕ → ℤ) (x : Fin T → Fin 2560 → B16) : Prop where
  others : ∀ j, ¬ isM (ts j) → x j = E (ts j)
  marks : ∀ j, isM (ts j) → IntRow (x j) (fun c => Zr j c.val)
  veto : ∀ j, isM (ts j) → ∀ c : Fin 2560, fld vq c.val % 32768 ≠ 0 → Zr j c.val = 0
  wide : ∀ j, isM (ts j) → ∀ c, 2560 ≤ c → Zr j c = 0

/-- every row of a stream with the invariant is finite and at most 2^20 in size -/
theorem StreamInv.bound {V T : ℕ} {vq : ℕ} {E : Fin V → Fin 2560 → B16} {isM : Fin V → Prop} {ts : Fin T → Fin V}
    {Zr : Fin T → ℕ → ℤ} {x : Fin T → Fin 2560 → B16} {thr : Fin 2560 → B16} {v : Fin 2560 → ℝ} {Kv : ℝ}
    (hT : TableOK E (fun t => ¬ isM t) eps v Kv thr) (h : StreamInv vq E isM ts Zr x) (j : Fin T) (c : Fin 2560) :
    (x j c).fin ∧ |(x j c).val| ≤ 2 ^ 20 := by
  by_cases hm : isM (ts j)
  · obtain ⟨h1, h2⟩ := (h.marks j hm).bound c
    exact ⟨h1, h2.trans (by norm_num)⟩
  · rw [h.others j hm]
    obtain ⟨h1, -, h3, -⟩ := hT.emb (ts j) hm c
    exact ⟨h1, h3⟩

/-- **one parse layer without heads keeps the invariant**, with the next integer rows -/
theorem step_noh (hK : K.Ok3 eps base 64 Tmax Pmax Ws Ns) (heps : eps = 1 / 1000000)
    {B : BlockData} {vq : Nat} {β Kv : ℝ} {thr : Fin 2560 → B16}
    (hB : BlockOK Ws Ns (layerOf B vq 2560 32 8 64 9728) β (vecV vq 2560) Kv thr)
    (hdata : intLayerOK B vq = true) (hvanc : ∀ a ∈ anc, fld vq a % 32768 = 0) (grp : Fin 32 → Fin 8)
    {V T : ℕ} {E : Fin V → Fin 2560 → B16} {isM : Fin V → Prop}
    (hT : TableOK E (fun t => ¬ isM t) eps (vecV vq 2560) Kv thr) (hTm : T ≤ Tmax) {ts : Fin T → Fin V}
    {Zr : Fin T → ℕ → ℤ} {x : Fin T → Fin 2560 → B16} (hx : StreamInv vq E isM ts Zr x)
    {fired : Fin T → ℕ → Bool} {Zr' : Fin T → ℕ → ℤ}
    (hreg : ∀ j, isM (ts j) → Regime B vq (Zr j) (fired j) (Zr' j))
    (hwide : ∀ j, isM (ts j) → ∀ c, 2560 ≤ c → Zr' j c = 0) :
    StreamInv vq E isM ts Zr' (K.layer grp (layerOf B vq 2560 32 8 64 9728) x) := by
  have heps0 : 0 < eps := by rw [heps]; norm_num
  have hall : ∀ j c, (x j c).fin ∧ |(x j c).val| ≤ 2 ^ 20 := fun j c => hx.bound hT j c
  have hall56 : ∀ j c, (x j c).fin ∧ |(x j c).val| ≤ (2:ℝ) ^ (56:ℤ) := fun j c =>
    ⟨(hall j c).1, (hall j c).2.trans (by norm_num)⟩
  refine ⟨fun j hm => ?_, fun j hm => ?_, fun j hm c hc => ?_, hwide⟩
  · have hq := layer_quiet2 (qk := true) (grp := grp) hK.toOk2 heps0 (quiet_of_ok heps0 hT hB) x (ts j) j hTm hall
      (hx.others j hm) hm
    rw [← hx.others j hm]
    exact hq
  · have hz := zN_eq (hx.wide j hm)
    have hr := hreg j hm
    rw [← hz] at hr
    exact layer_int hK heps hB hdata hvanc grp hTm x hall56 j (hx.marks j hm)
      (fun c hc => hx.veto j hm c hc) hr
  · exact (hreg j hm).veto c.val c.isLt hc

end TM.Parse
