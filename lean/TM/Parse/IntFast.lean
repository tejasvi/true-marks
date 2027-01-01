/-
TM.Parse.IntFast: a faster kernel check of the data checks `intLayerOK` (TM.Parse.MarkLayer).  intLayerOK looks up the up row of
the unit of every down entry (a linear search over the up rows) and adds the down sizes as rational numbers; the kernel runs out of
memory on that for layer 3.  Here the units whose up row reads a column that is no anchor are one natural number, the bit mask
`nonAncMask` (bit j set for unit j), and the down sizes are whole numbers (`dnSizeZ`, units of 2^-124).  `intFast_sound`: the fast
check with the mask of the up rows implies intLayerOK.
-/
import TM.Parse.MarkLayer

set_option maxRecDepth 100000

namespace TM.Parse

open Cert

/-- the test of upNonAnc on a found rest -/
def upNonAncRest (o : Option (List (Nat × Nat))) : Bool :=
  match (match o with
    | some [(c, 14848)] => some c
    | _ => none) with
  | some c0 => !(anc.contains c0)
  | none => false

theorem upNonAnc_eq (B : BlockData) (j : Nat) : upNonAnc B j = upNonAncRest (restOf B.u j) := rfl

/-- the up row reads a single column that is no anchor with the entry 2^-11 -/
def upNonAncRow (r : RowSpec) : Bool := upNonAncRest (some r.rest)

/-- the bit mask of the units whose up row reads a column that is no anchor -/
def nonAncMask : List RowSpec → Nat
  | [] => 0
  | r :: l => if upNonAncRow r then nonAncMask l ||| (1 <<< r.i) else nonAncMask l

/-- the columns of a rest ascend strictly -/
def sortedE : List (Nat × Nat) → Bool
  | [] => true
  | [_] => true
  | a :: b :: l => decide (a.1 < b.1) && sortedE (b :: l)

/-- a down entry, with the mask -/
def dnEntOKM (M : Nat) (e : Nat × Nat) : Bool :=
  decide (e.1 < 9728) && (if M.testBit e.1 then ivb e.2 % 2 ^ 132 == 0 else ivb e.2 % 2 ^ 118 == 0)

/-- the size of a down row in units of 2^-124, with the mask -/
def dnSizeZ (M : Nat) (rest : List (Nat × Nat)) : ℤ :=
  (rest.map fun e => |ivb e.2| * (if M.testBit e.1 then 1 else 16384)).sum

/-- gateRowOK with ascending columns in place of the distinctness test -/
def gateRowOKFast (vq : Nat) (rest : List (Nat × Nat)) : Bool :=
  sortedE rest &&
  rest.all (fun e => decide (e.1 < 2560) && fld vq e.1 % 32768 == 0 && coefOK e.1 e.2) &&
  decide (gateSize rest ≤ 2 ^ 24)

/-- the check of one gate row -/
def gRowF (vq : Nat) (r : RowSpec) : Bool := gateRowOKFast vq r.rest

/-- the check of one down row, with the mask -/
def dnRowF (vq M : Nat) (r : RowSpec) : Bool :=
  r.vexp.isNone && decide (r.i < 2560) && !(anc.contains r.i) && fld vq r.i % 32768 == 0 &&
    sortedE r.rest && r.rest.all (dnEntOKM M) && decide (dnSizeZ M r.rest ≤ 2 ^ 148)

/-- **the fast data checks** of a parse layer without heads, with a mask M -/
def intFast (B : BlockData) (vq M : Nat) : Bool :=
  B.q.isEmpty && B.k.isEmpty && B.v.isEmpty && B.o.isEmpty &&
  sortedI B.g && sortedI B.u && sortedI B.dn &&
  B.g.all (gRowF vq) &&
  B.u.all upOK &&
  B.dn.all (dnRowF vq M)

/-! ## Soundness -/

theorem testBit_mask : ∀ (l : List RowSpec) (j : Nat),
    (nonAncMask l).testBit j = true ↔ ∃ r ∈ l, r.i = j ∧ upNonAncRow r = true
  | [], j => by simp [nonAncMask]
  | r :: l, j => by
    have ih := testBit_mask l j
    unfold nonAncMask
    by_cases hr : upNonAncRow r = true
    · rw [if_pos hr, Nat.testBit_or, Bool.or_eq_true, ih, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
      constructor
      · rintro (⟨r', hr', h1, h2⟩ | h)
        · exact ⟨r', List.mem_cons_of_mem _ hr', h1, h2⟩
        · exact ⟨r, List.mem_cons_self .., decide_eq_true_iff.mp h, hr⟩
      · rintro ⟨r', hr', h1, h2⟩
        rcases List.mem_cons.mp hr' with h3 | h3
        · subst h3; exact Or.inr (decide_eq_true_iff.mpr h1)
        · exact Or.inl ⟨r', h3, h1, h2⟩
    · rw [if_neg hr, ih]
      constructor
      · rintro ⟨r', hr', h1, h2⟩; exact ⟨r', List.mem_cons_of_mem _ hr', h1, h2⟩
      · rintro ⟨r', hr', h1, h2⟩
        rcases List.mem_cons.mp hr' with h3 | h3
        · subst h3; exact absurd h2 hr
        · exact ⟨r', h3, h1, h2⟩

theorem upNonAnc_of_find {B : BlockData} {j : Nat} {r : RowSpec} (h : B.u.find? (fun r => r.i == j) = some r) :
    upNonAnc B j = upNonAncRow r := by
  rw [upNonAnc_eq]
  unfold restOf
  rw [h]
  rfl

theorem upNonAnc_of_none {B : BlockData} {j : Nat} (h : B.u.find? (fun r => r.i == j) = none) : upNonAnc B j = false := by
  rw [upNonAnc_eq]
  unfold restOf
  rw [h]
  rfl

/-- with sorted up rows, the mask tells the units whose up row reads a column that is no anchor -/
theorem upNonAnc_mask {B : BlockData} (hs : sortedI B.u = true) (j : Nat) : upNonAnc B j = (nonAncMask B.u).testBit j := by
  cases hf : B.u.find? (fun r => r.i == j) with
  | none =>
    rw [upNonAnc_of_none hf]
    symm
    rw [Bool.eq_false_iff]
    intro hb
    obtain ⟨r, hr, h1, -⟩ := (testBit_mask B.u j).mp hb
    have := List.find?_eq_none.mp hf r hr
    exact this (by simp [h1])
  | some r =>
    rw [upNonAnc_of_find hf]
    have hr := List.mem_of_find?_eq_some hf
    have hi : r.i = j := by simpa using List.find?_some hf
    apply Bool.eq_iff_iff.mpr
    rw [testBit_mask]
    constructor
    · intro h; exact ⟨r, hr, hi, h⟩
    · rintro ⟨r', hr', h1, h2⟩
      have h3 := find_self hs r' hr'
      rw [h1, hf] at h3
      cases h3
      exact h2

theorem sortedE_lt : ∀ {c : Nat × Nat} {l : List (Nat × Nat)}, sortedE (c :: l) = true → ∀ y ∈ l.map (·.1), c.1 < y
  | _, [], _, y, hy => by simp at hy
  | c, d :: l, hc, y, hy => by
    simp only [sortedE, Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases List.mem_cons.mp hy with h1 | h1
    · rw [h1]; exact hc.1
    · exact lt_trans hc.1 (sortedE_lt hc.2 y h1)

theorem sortedE_nodup : ∀ {l : List (Nat × Nat)}, sortedE l = true → (l.map (·.1)).Nodup
  | [], _ => List.nodup_nil
  | [_], _ => List.nodup_singleton _
  | a :: b :: l, h => by
    have hlt := sortedE_lt h
    simp only [sortedE, Bool.and_eq_true] at h
    have ih := sortedE_nodup h.2
    rw [List.map_cons]
    exact List.nodup_cons.mpr ⟨fun hm => lt_irrefl _ (hlt a.1 hm), ih⟩

theorem dnEntOK_mask {B : BlockData} (hs : sortedI B.u = true) (e : Nat × Nat) :
    dnEntOK B e = dnEntOKM (nonAncMask B.u) e := by
  unfold dnEntOK dnEntOKM
  rw [upNonAnc_mask hs]

theorem dnSize_mask {B : BlockData} (hs : sortedI B.u = true) (rest : List (Nat × Nat)) :
    dnSize B rest = (dnSizeZ (nonAncMask B.u) rest : ℚ) / 2 ^ 124 := by
  unfold dnSize dnSizeZ
  induction rest with
  | nil => simp
  | cons e rest ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih, upNonAnc_mask hs]
    push_cast
    unfold valQ
    rw [abs_div, abs_of_pos (by positivity : (0:ℚ) < 2 ^ 133)]
    split_ifs <;> ring

theorem gateRowOK_of_fast {vq : Nat} {rest : List (Nat × Nat)} (h : gateRowOKFast vq rest = true) :
    gateRowOK vq rest = true := by
  unfold gateRowOKFast at h
  unfold gateRowOK
  simp only [Bool.and_eq_true] at h ⊢
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  exact ⟨⟨decide_eq_true (sortedE_nodup h1), h2⟩, h3⟩

/-- **the fast check implies the data checks** -/
theorem intFast_sound {B : BlockData} {vq : Nat} (h : intFast B vq (nonAncMask B.u) = true) : intLayerOK B vq = true := by
  unfold intFast at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hq, hk⟩, hv⟩, ho⟩, hsg⟩, hsu⟩, hsd⟩, hgok⟩, hup⟩, hdn⟩ := h
  unfold intLayerOK
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨hq, hk⟩, hv⟩, ho⟩, hsg⟩, hsu⟩, hsd⟩, ?_⟩, hup⟩, ?_⟩
  · rw [List.all_eq_true] at hgok ⊢
    intro r hr
    exact gateRowOK_of_fast (hgok r hr)
  rw [List.all_eq_true] at hdn ⊢
  intro r hr
  have h1 := hdn r hr
  unfold dnRowF at h1
  simp only [Bool.and_eq_true] at h1 ⊢
  obtain ⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩ := h1
  refine ⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, ?_⟩, ?_⟩, ?_⟩
  · exact decide_eq_true (sortedE_nodup a5)
  · rw [List.all_eq_true] at a6 ⊢
    intro e he
    rw [dnEntOK_mask hsu]
    exact a6 e he
  · rw [decide_eq_true_eq] at a7 ⊢
    rw [dnSize_mask hsu]
    have h2 : ((dnSizeZ (nonAncMask B.u) r.rest : ℤ) : ℚ) ≤ 2 ^ 148 := by exact_mod_cast a7
    calc ((dnSizeZ (nonAncMask B.u) r.rest : ℤ) : ℚ) / 2 ^ 124 ≤ 2 ^ 148 / 2 ^ 124 := by gcongr
      _ = 2 ^ 24 := by norm_num

end TM.Parse
