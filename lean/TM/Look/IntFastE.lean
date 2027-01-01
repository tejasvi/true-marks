/-
TM.Look.IntFastE: a fast kernel check of the data checks `intLayerOKE` (TM.Look.MarkE3) for shifts that take only the values
0, 44 and 45.  Adapted from the parse framework's TM.Parse.IntFast: the units whose up row reads a column that is no anchor are bit masks
(one per shift of that column, `maskE`), the distinctness of the columns of a row is their ascending order (`sortedE`), and the
down sizes are whole numbers (`dnSizeZ3`, in units of 2^(-184 + 15 + s c)).  `intFastE_sound`: the fast check with the masks of
the up rows implies intLayerOKE.  Also `maskOf`, the bit mask of a list of columns.
-/
import TM.Look.MarkE3
import TM.Parse.IntFast

set_option maxRecDepth 100000

namespace TM.Look

open Cert TM.Parse

/-- the bit mask of a list of columns -/
def maskOf : List ℕ → ℕ
  | [] => 0
  | c :: l => maskOf l ||| (1 <<< c)

theorem testBit_maskOf : ∀ (l : List ℕ) (c : ℕ), (maskOf l).testBit c = true ↔ c ∈ l
  | [], c => by simp [maskOf]
  | a :: l, c => by
    unfold maskOf
    rw [Nat.testBit_or, Bool.or_eq_true, testBit_maskOf l c, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow,
      List.mem_cons, decide_eq_true_iff]
    constructor
    · rintro (h | h)
      · exact Or.inr h
      · exact Or.inl h.symm
    · rintro (h | h)
      · exact Or.inr h.symm
      · exact Or.inl h

/-- the column of a found up rest, if it is the single entry 2^-11 -/
def upColOpt (o : Option (List (ℕ × ℕ))) : Option ℕ :=
  match o with
  | some [(c0, 14848)] => some c0
  | _ => none

theorem upCol_eq (B : BlockData) (j : ℕ) : upCol B j = upColOpt (restOf B.u j) := rfl

/-- the column of an up row, if it is the single entry 2^-11 -/
def upColRow (r : RowSpec) : Option ℕ := upColOpt (some r.rest)

/-- the mask of the units whose up row reads a column that is no anchor, with the shift t -/
def maskE (s : ℕ → ℕ) (t : ℕ) : List RowSpec → ℕ
  | [] => 0
  | r :: l => if upNonAncRow r = true ∧ (upColRow r).map s = some t then maskE s t l ||| (1 <<< r.i) else maskE s t l

theorem testBit_maskE (s : ℕ → ℕ) (t : ℕ) : ∀ (l : List RowSpec) (j : ℕ),
    (maskE s t l).testBit j = true ↔ ∃ r ∈ l, r.i = j ∧ upNonAncRow r = true ∧ (upColRow r).map s = some t
  | [], j => by simp [maskE]
  | r :: l, j => by
    have ih := testBit_maskE s t l j
    unfold maskE
    by_cases hr : upNonAncRow r = true ∧ (upColRow r).map s = some t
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

theorem upCol_of_find {B : BlockData} {j : ℕ} {r : RowSpec} (h : B.u.find? (fun r => r.i == j) = some r) :
    upCol B j = upColRow r := by
  rw [upCol_eq]; unfold restOf; rw [h]; rfl

/-- with sorted up rows, the mask with the shift t tells the units whose up row reads a non-anchor column of shift t -/
theorem mask_iff {s : ℕ → ℕ} {t : ℕ} {B : BlockData} (hs : sortedI B.u = true) (j : ℕ) :
    (maskE s t B.u).testBit j = true ↔ upNonAnc B j = true ∧ s (upC B j) = t := by
  rw [testBit_maskE]
  cases hf : B.u.find? (fun r => r.i == j) with
  | none =>
    rw [upNonAnc_of_none hf]
    constructor
    · rintro ⟨r, hr, h1, -⟩
      have := List.find?_eq_none.mp hf r hr
      exact (this (by simp [h1])).elim
    · rintro ⟨h, -⟩; exact absurd h Bool.false_ne_true
  | some r =>
    rw [upNonAnc_of_find hf]
    have hr := List.mem_of_find?_eq_some hf
    have hi : r.i = j := by simpa using List.find?_some hf
    have hup : upC B j = (upColRow r).getD 0 := by unfold upC; rw [upCol_of_find hf]
    constructor
    · rintro ⟨r', hr', h1, h2, h3⟩
      have h4 := find_self hs r' hr'
      rw [h1, hf] at h4
      cases h4
      refine ⟨h2, ?_⟩
      rw [hup]
      cases hc : upColRow r with
      | none => rw [hc] at h3; exact absurd h3 (by simp)
      | some c => rw [hc] at h3; simpa using h3
    · rintro ⟨h2, h3⟩
      refine ⟨r, hr, hi, h2, ?_⟩
      have hsome : ∃ c, upColRow r = some c := by
        have e : upNonAncRow r = match upColRow r with | some c0 => !(anc.contains c0) | none => false := rfl
        rw [e] at h2
        cases hc : upColRow r with
        | none => rw [hc] at h2; exact absurd h2 Bool.false_ne_true
        | some c => exact ⟨c, rfl⟩
      obtain ⟨c, hc⟩ := hsome
      rw [hup, hc] at h3
      rw [hc]; simpa using h3

/-- a down entry at column c, with the masks of the shifts 0, 44, 45 -/
def dnEntOKM3 (s : ℕ → ℕ) (c M0 M44 M45 : ℕ) (e : ℕ × ℕ) : Bool :=
  decide (e.1 < 9728) &&
    (if M0.testBit e.1 then ivb e.2 * 2 ^ s c % 2 ^ 132 == 0
     else if M44.testBit e.1 then ivb e.2 * 2 ^ s c % 2 ^ 176 == 0
     else if M45.testBit e.1 then ivb e.2 * 2 ^ s c % 2 ^ 177 == 0
     else ivb e.2 * 2 ^ s c % 2 ^ 118 == 0)

/-- the size of a down row as a whole number, with the masks -/
def dnSizeZ3 (M0 M44 M45 : ℕ) (rest : List (ℕ × ℕ)) : ℤ :=
  (rest.map fun e => |ivb e.2| * (if M0.testBit e.1 then 2 ^ 45 else if M44.testBit e.1 then 2
    else if M45.testBit e.1 then 1 else 2 ^ 59)).sum

/-- gateRowOKE with ascending columns in place of the distinctness test -/
def gRowFE (s : ℕ → ℕ) (vq : ℕ) (r : RowSpec) : Bool :=
  sortedE r.rest && r.rest.all (fun e => decide (e.1 < 2560) && fld vq e.1 % 32768 == 0 && coefOKE s e.1 e.2) &&
  decide (gateSizeE s r.rest ≤ 2 ^ 24)

/-- the check of one down row, with the masks -/
def dnRowFE (s : ℕ → ℕ) (vq M0 M44 M45 : ℕ) (r : RowSpec) : Bool :=
  r.vexp.isNone && decide (r.i < 2560) && !(anc.contains r.i) && fld vq r.i % 32768 == 0 &&
    sortedE r.rest && r.rest.all (dnEntOKM3 s r.i M0 M44 M45) && decide (dnSizeZ3 M0 M44 M45 r.rest ≤ 2 ^ (193 - s r.i))

/-- **the fast data checks** with the masks -/
def intFastE (s : ℕ → ℕ) (B : BlockData) (vq M0 M44 M45 : ℕ) : Bool :=
  B.q.isEmpty && B.k.isEmpty && B.v.isEmpty && B.o.isEmpty && sortedI B.u &&
  B.g.all (gRowFE s vq) && B.u.all upOK && B.dn.all (dnRowFE s vq M0 M44 M45)

/-! ## Soundness -/

theorem mask_cases {s : ℕ → ℕ} (hr : ∀ c, s c = 0 ∨ s c = 44 ∨ s c = 45) {B : BlockData} (hs : sortedI B.u = true)
    (j : ℕ) :
    (upNonAnc B j = true ∧ s (upC B j) = 0 ∧ (maskE s 0 B.u).testBit j = true) ∨
    (upNonAnc B j = true ∧ s (upC B j) = 44 ∧ (maskE s 0 B.u).testBit j = false ∧ (maskE s 44 B.u).testBit j = true) ∨
    (upNonAnc B j = true ∧ s (upC B j) = 45 ∧ (maskE s 0 B.u).testBit j = false ∧ (maskE s 44 B.u).testBit j = false ∧
      (maskE s 45 B.u).testBit j = true) ∨
    (upNonAnc B j = false ∧ (maskE s 0 B.u).testBit j = false ∧ (maskE s 44 B.u).testBit j = false ∧
      (maskE s 45 B.u).testBit j = false) := by
  have f0 := mask_iff (s := s) (t := 0) hs j
  have f44 := mask_iff (s := s) (t := 44) hs j
  have f45 := mask_iff (s := s) (t := 45) hs j
  cases hu : upNonAnc B j
  · right; right; right
    refine ⟨rfl, ?_, ?_, ?_⟩
    · cases h : (maskE s 0 B.u).testBit j
      · rfl
      · exact absurd (f0.mp h).1 (by rw [hu]; exact Bool.false_ne_true)
    · cases h : (maskE s 44 B.u).testBit j
      · rfl
      · exact absurd (f44.mp h).1 (by rw [hu]; exact Bool.false_ne_true)
    · cases h : (maskE s 45 B.u).testBit j
      · rfl
      · exact absurd (f45.mp h).1 (by rw [hu]; exact Bool.false_ne_true)
  · have bf : ∀ t, s (upC B j) ≠ t → (maskE s t B.u).testBit j = false := by
      intro t ht
      cases h : (maskE s t B.u).testBit j
      · rfl
      · exact absurd ((mask_iff hs j).mp h).2 ht
    rcases hr (upC B j) with h | h | h
    · left; exact ⟨rfl, h, f0.mpr ⟨hu, h⟩⟩
    · right; left; exact ⟨rfl, h, bf 0 (by omega), f44.mpr ⟨hu, h⟩⟩
    · right; right; left; exact ⟨rfl, h, bf 0 (by omega), bf 44 (by omega), f45.mpr ⟨hu, h⟩⟩

theorem dnEntOKE_mask3 {s : ℕ → ℕ} (hr : ∀ c, s c = 0 ∨ s c = 44 ∨ s c = 45) {B : BlockData} (hs : sortedI B.u = true)
    (c : ℕ) (e : ℕ × ℕ) :
    dnEntOKE s B c e = dnEntOKM3 s c (maskE s 0 B.u) (maskE s 44 B.u) (maskE s 45 B.u) e := by
  unfold dnEntOKE dnEntOKM3
  rcases mask_cases hr hs e.1 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h3, h4, h5⟩
  · rw [h1, h2, h3]; rfl
  · rw [h1, h2, h3, h4]; rfl
  · rw [h1, h2, h3, h4, h5]; rfl
  · rw [h1, h3, h4, h5]; rfl

theorem dnSizeE_mask3 {s : ℕ → ℕ} (hr : ∀ c, s c = 0 ∨ s c = 44 ∨ s c = 45) {B : BlockData} (hs : sortedI B.u = true)
    (c : ℕ) (rest : List (ℕ × ℕ)) :
    dnSizeE s B c rest = (dnSizeZ3 (maskE s 0 B.u) (maskE s 44 B.u) (maskE s 45 B.u) rest : ℚ) * 2 ^ (15 + s c) / 2 ^ 184 := by
  unfold dnSizeE dnSizeZ3
  induction rest with
  | nil => simp
  | cons e rest ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih]
    push_cast
    unfold valQ
    rw [abs_div, abs_of_pos (by positivity : (0:ℚ) < 2 ^ 133)]
    rcases mask_cases hr hs e.1 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h3, h4, h5⟩
    · rw [if_pos h1, h2, if_pos h3]; push_cast; ring
    · rw [if_pos h1, h2, if_neg (by rw [h3]; exact Bool.false_ne_true), if_pos h4]; push_cast; ring
    · rw [if_pos h1, h2, if_neg (by rw [h3]; exact Bool.false_ne_true), if_neg (by rw [h4]; exact Bool.false_ne_true),
        if_pos h5]; push_cast; ring
    · rw [if_neg (by rw [h1]; exact Bool.false_ne_true), if_neg (by rw [h3]; exact Bool.false_ne_true),
        if_neg (by rw [h4]; exact Bool.false_ne_true), if_neg (by rw [h5]; exact Bool.false_ne_true)]; push_cast; ring

theorem gateRowOKE_of_fast {s : ℕ → ℕ} {vq : ℕ} {r : RowSpec} (h : gRowFE s vq r = true) : gateRowOKE s vq r.rest = true := by
  unfold gRowFE at h
  unfold gateRowOKE
  simp only [Bool.and_eq_true] at h ⊢
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  exact ⟨⟨decide_eq_true (sortedE_nodup h1), h2⟩, h3⟩

/-- **the fast check implies the data checks** -/
theorem intFastE_sound {s : ℕ → ℕ} (hr : ∀ c, s c = 0 ∨ s c = 44 ∨ s c = 45) {B : BlockData} {vq : ℕ}
    (h : intFastE s B vq (maskE s 0 B.u) (maskE s 44 B.u) (maskE s 45 B.u) = true) : intLayerOKE s B vq = true := by
  unfold intFastE at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hq, hk⟩, hv⟩, ho⟩, hsu⟩, hgok⟩, hup⟩, hdn⟩ := h
  unfold intLayerOKE
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨hq, hk⟩, hv⟩, ho⟩, ?_⟩, hup⟩, ?_⟩
  · rw [List.all_eq_true] at hgok ⊢
    intro r hr'
    exact gateRowOKE_of_fast (hgok r hr')
  rw [List.all_eq_true] at hdn ⊢
  intro r hr'
  have h1 := hdn r hr'
  unfold dnRowFE at h1
  unfold dnRowOKE
  simp only [Bool.and_eq_true] at h1 ⊢
  obtain ⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩ := h1
  refine ⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, ?_⟩, ?_⟩, ?_⟩
  · exact decide_eq_true (sortedE_nodup a5)
  · rw [List.all_eq_true] at a6 ⊢
    intro e he
    rw [dnEntOKE_mask3 hr hsu]
    exact a6 e he
  · rw [decide_eq_true_eq] at a7 ⊢
    rw [dnSizeE_mask3 hr hsu]
    have hsl : s r.i ≤ 45 := by rcases hr r.i with h | h | h <;> omega
    have h2 : ((dnSizeZ3 (maskE s 0 B.u) (maskE s 44 B.u) (maskE s 45 B.u) r.rest : ℤ) : ℚ) ≤ 2 ^ (193 - s r.i) := by
      exact_mod_cast a7
    have e1 : (2:ℚ) ^ (193 - s r.i) * 2 ^ (15 + s r.i) = 2 ^ 208 := by
      rw [← pow_add]; congr 1; omega
    calc ((dnSizeZ3 (maskE s 0 B.u) (maskE s 44 B.u) (maskE s 45 B.u) r.rest : ℤ) : ℚ) * 2 ^ (15 + s r.i) / 2 ^ 184
        ≤ 2 ^ (193 - s r.i) * 2 ^ (15 + s r.i) / 2 ^ 184 := by gcongr
      _ = 2 ^ 24 := by rw [e1]; norm_num

end TM.Look
