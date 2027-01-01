/-
TM.Parse.Sem.OpForm5: a window that shows a valid operation line has no bad neighbour (lemma P, part P5).  The rules BP1-BP6
are rules on neighbouring tokens: they hold on every pair of the line from its first sign on (a chain over the line); BP7 and BP8
are rules on the digit runs, each of which is one VALUE: at most 9 digits and no leading zero.
-/
import TM.Parse.Sem.OpForm4

namespace TM.Parse.Sem

open Finset TM.System1

/-- two neighbouring tokens (a before b) that no rule BP1-BP6 refuses -/
def goodPair (a b : Sym) : Prop :=
  (a.isSg = true → b = .sp ∨ b.isSk = false) ∧ (a = .sp → b.isDig = true) ∧
    (a.isDig = true → b ≠ .sp ∧ b.isSk = true) ∧ (a.isSk = false → b.isN = true ∧ b ≠ .sp) ∧
    (a = .cm → b = .sp) ∧ (b = .cm → a.isDig = true)

theorem chain_get {R : Sym → Sym → Prop} :
    ∀ {l : List Sym}, List.IsChain R l → ∀ i (h : i + 1 < l.length), R (l[i]'(by omega)) (l[i + 1])
  | [], _, i, h => by simp at h
  | [a], _, i, h => by simp at h
  | a :: b :: l, hc, i, h => by
    rw [List.isChain_cons_cons] at hc
    cases i with
    | zero => simpa using hc.1
    | succ i =>
      have := chain_get hc.2 i (by simp at h ⊢; omega)
      simpa using this

theorem isChain_cons' {R : Sym → Sym → Prop} {x y : Sym} {l : List Sym} (h : R x y) (hc : List.IsChain R (y :: l)) :
    List.IsChain R (x :: y :: l) :=
  List.isChain_cons_cons.2 ⟨h, hc⟩

variable {w : ℕ → Sym}

/-- a chain over the line from its second token on gives the rule at every pair of places p + 1, p in the body -/
theorem Shows.pairs {ln : List Sym} (hs : Shows w ln) {R : Sym → Sym → Prop} (hc : List.IsChain R (ln.drop 1))
    (p : ℕ) (h1 : 1 ≤ p) (h2 : p + 2 ≤ ln.length) : R (w (p + 1)) (w p) := by
  have := chain_get hc (ln.length - p - 2) (by simp; omega)
  have e1 := hs.at' (ln.length - p - 1) (by omega)
  have e2 := hs.at' (ln.length - p) (by omega)
  rw [show ln.length - (ln.length - p - 1) = p + 1 by omega] at e1
  rw [show ln.length - (ln.length - p) = p by omega] at e2
  rw [e1, e2]
  simp only [List.getElem_drop, show 1 + (ln.length - p - 2) = ln.length - p - 1 by omega,
    show 1 + (ln.length - p - 2 + 1) = ln.length - p by omega] at this
  exact this

/-! ## The line is a chain of good pairs -/

theorem good_sign (s t : Sym) (hs : s.isSg = true) (ht : t = .sp ∨ t.isSk = false) : goodPair s t := by
  refine ⟨fun _ => ht, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    (cases s <;> simp_all [Sym.isSg, Sym.isDig, Sym.isSk, Sym.code])

theorem good_dig_dig (a b : Sym) (ha : a.isDig = true) (hb : b.isDig = true) : goodPair a b := by
  refine ⟨fun h => ?_, fun h => ?_, fun _ => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · cases a <;> simp_all [Sym.isSg, Sym.isDig]
  · subst h; simp [Sym.isDig] at ha
  · refine ⟨fun h => ?_, (Sym.isSk_iff _).2 (Or.inl hb)⟩; subst h; simp [Sym.isDig] at hb
  · have := (Sym.isSk_iff a).2 (Or.inl ha); rw [h] at this; simp at this
  · subst h; simp [Sym.isDig] at ha
  · exact ha

theorem good_sp_dig (b : Sym) (hb : b.isDig = true) : goodPair .sp b := by
  refine ⟨fun h => by simp [Sym.isSg] at h, fun _ => hb, fun h => by simp [Sym.isDig] at h,
    fun h => by simp [Sym.isSk, Sym.code] at h, fun h => by simp at h, fun h => ?_⟩
  subst h; simp [Sym.isDig] at hb

/-- the last token of an operand (a digit or a non-skeleton token) before a sign -/
theorem good_end_sign (a s : Sym) (ha : a.isDig = true ∨ a.isSk = false) (hs : s.isSg = true) : goodPair a s := by
  have hsk : s.isSk = true := (Sym.isSk_iff _).2 (Or.inr (Sym.isSg_isN hs))
  have hn : s.isN = true := Sym.isSg_isN hs
  have hsp : s ≠ .sp := by intro h; subst h; simp [Sym.isSg] at hs
  refine ⟨fun h => ?_, fun h => ?_, fun _ => ⟨hsp, hsk⟩, fun _ => ⟨hn, hsp⟩, fun h => ?_, fun h => ?_⟩
  · rcases ha with ha | ha <;> cases a <;> simp_all [Sym.isSg, Sym.isDig, Sym.isSk, Sym.code]
  · subst h; rcases ha with ha | ha <;> simp [Sym.isDig, Sym.isSk, Sym.code] at ha
  · subst h; rcases ha with ha | ha <;> simp [Sym.isDig, Sym.isSk, Sym.code] at ha
  · subst h; simp [Sym.isSg] at hs

theorem good_dig_cm (a : Sym) (ha : a.isDig = true) : goodPair a .cm := by
  refine ⟨fun h => ?_, fun h => ?_, fun _ => ⟨by simp, by simp [Sym.isSk, Sym.code]⟩, fun h => ?_, fun h => ?_, fun _ => ha⟩
  · cases a <;> simp_all [Sym.isSg, Sym.isDig]
  · subst h; simp [Sym.isDig] at ha
  · have := (Sym.isSk_iff a).2 (Or.inl ha); rw [h] at this; simp at this
  · subst h; simp [Sym.isDig] at ha

theorem good_cm_sp : goodPair .cm .sp := by
  refine ⟨fun h => by simp [Sym.isSg] at h, fun h => by simp at h, fun h => by simp [Sym.isDig] at h,
    fun h => by simp [Sym.isSk, Sym.code] at h, fun _ => rfl, fun h => by simp at h⟩

/-- the digits of a value form a chain -/
theorem chain_dec (v : ℕ) : List.IsChain goodPair (decS v) := by
  unfold decS
  induction Alphabet.decimal v with
  | nil => exact List.isChain_nil
  | cons d ds ih =>
    cases ds with
    | nil => exact List.isChain_singleton _
    | cons e es =>
      simp only [List.map_cons] at ih ⊢
      exact isChain_cons' (good_dig_dig _ _ rfl rfl) ih

theorem chain_val (v : ℕ) : List.IsChain goodPair (valS v) := by
  unfold valS
  have hd := chain_dec v
  cases h : decS v with
  | nil => exact List.isChain_singleton _
  | cons d ds =>
    rw [h] at hd
    have : d.isDig = true := mem_decS (h ▸ List.mem_cons_self ..)
    exact isChain_cons' (good_sp_dig d this) hd

theorem decS_head (v : ℕ) : ∃ d ds, decS v = d :: ds ∧ d.isDig = true := by
  have := decimal_ne_nil v
  unfold decS
  cases h : Alphabet.decimal v with
  | nil => exact absurd h this
  | cons d ds => exact ⟨.dig d, ds.map Sym.dig, by simp, rfl⟩

theorem decS_last (v : ℕ) : ∃ d, (decS v).getLast? = some d ∧ d.isDig = true := by
  obtain ⟨d, ds, h, _⟩ := decS_head v
  have hne : decS v ≠ [] := by rw [h]; simp
  refine ⟨(decS v).getLast hne, List.getLast?_eq_getLast hne, mem_decS (List.getLast_mem hne)⟩

theorem atom_chain (pa : Part) (hs : pa.1.isSg = true) (ha : pa.2.ok) : List.IsChain goodPair (partS pa) := by
  unfold partS
  cases h : pa.2 with
  | nm t =>
    rw [h] at ha
    simp only [GAtom.syms]
    exact isChain_cons' (good_sign _ _ hs (Or.inr ha)) (List.isChain_singleton _)
  | num v =>
    simp only [GAtom.syms, valS]
    exact isChain_cons' (good_sign _ _ hs (Or.inl rfl)) (chain_val v)

theorem atom_last (a : GAtom) (ha : a.ok) : ∃ x, a.syms.getLast? = some x ∧ (x.isDig = true ∨ x.isSk = false) := by
  cases a with
  | nm t => exact ⟨t, by simp [GAtom.syms], Or.inr ha⟩
  | num v =>
    obtain ⟨d, hd, hdig⟩ := decS_last v
    refine ⟨d, ?_, Or.inl hdig⟩
    simp only [GAtom.syms, valS]
    obtain ⟨e, es, he, _⟩ := decS_head v
    rw [he] at hd ⊢
    rw [List.getLast?_cons_cons]
    exact hd

theorem partS_last (pa : Part) (ha : pa.2.ok) : ∃ x, (partS pa).getLast? = some x ∧ (x.isDig = true ∨ x.isSk = false) := by
  obtain ⟨x, hx, h⟩ := atom_last pa.2 ha
  refine ⟨x, ?_, h⟩
  unfold partS
  cases hh : pa.2.syms with
  | nil => rw [hh] at hx; simp at hx
  | cons y ys =>
    rw [hh] at hx
    rw [List.getLast?_cons_cons]
    exact hx

theorem parts_chain (ps : List Part) (tl : List Sym) (hsg : ∀ pa ∈ ps, pa.1.isSg = true) (hok : ∀ pa ∈ ps, pa.2.ok)
    (htl : List.IsChain goodPair tl) (hhd : ∀ y ∈ tl.head?, y.isSg = true) :
    List.IsChain goodPair (ps.flatMap partS ++ tl) := by
  induction ps with
  | nil => simpa using htl
  | cons pa ps ih =>
    have ih' := ih (fun q hq => hsg q (List.mem_cons_of_mem _ hq)) (fun q hq => hok q (List.mem_cons_of_mem _ hq))
    rw [List.flatMap_cons, List.append_assoc, List.isChain_append]
    refine ⟨atom_chain pa (hsg pa (List.mem_cons_self ..)) (hok pa (List.mem_cons_self ..)), ih', ?_⟩
    intro x hx y hy
    obtain ⟨x', hx', hxd⟩ := partS_last pa (hok pa (List.mem_cons_self ..))
    rw [hx'] at hx
    cases hx
    -- the next token: the next part's sign, or the tail's first token
    cases ps with
    | nil =>
      simp at hy
      exact good_end_sign _ _ hxd (hhd y hy)
    | cons pb ps =>
      simp [partS] at hy
      subst hy
      exact good_end_sign _ _ hxd (hsg pb (by simp))

theorem tail_chain {tl : List Sym} (ht : (∃ v, v < 10 ^ 9 ∧ tl = .eq :: valS v) ∨
    (∃ q r, q < 10 ^ 9 ∧ r < 10 ^ 9 ∧ tl = [.eq] ++ valS q ++ [.cm] ++ valS r)) :
    List.IsChain goodPair tl ∧ ∀ y ∈ tl.head?, y.isSg = true := by
  rcases ht with ⟨v, _, rfl⟩ | ⟨q, r, _, _, rfl⟩
  · refine ⟨?_, by simp [Sym.isSg]⟩
    unfold valS
    exact isChain_cons' (good_sign _ _ rfl (Or.inl rfl)) (by have := chain_val v; unfold valS at this; exact this)
  · refine ⟨?_, by simp [Sym.isSg]⟩
    have h1 : List.IsChain goodPair ([Sym.eq] ++ valS q) := by
      unfold valS
      exact isChain_cons' (good_sign _ _ rfl (Or.inl rfl)) (by have := chain_val q; unfold valS at this; exact this)
    have h2 : List.IsChain goodPair ([Sym.cm] ++ valS r) := by
      unfold valS
      exact isChain_cons' good_cm_sp (by have := chain_val r; unfold valS at this; exact this)
    rw [List.append_assoc ([Sym.eq] ++ valS q), List.isChain_append]
    refine ⟨h1, h2, ?_⟩
    intro x hx y hy
    simp at hy
    subst hy
    obtain ⟨d, hd, hdig⟩ := decS_last q
    have : x = d := by
      have hne : decS q ≠ [] := by obtain ⟨e, es, he, _⟩ := decS_head q; rw [he]; simp
      simp only [valS] at hx
      obtain ⟨e, es, he, _⟩ := decS_head q
      rw [he] at hx hd
      rw [List.getLast?_append_of_ne_nil _ (by simp)] at hx
      rw [List.getLast?_cons_cons] at hx
      rw [hx] at hd
      exact Option.some.inj hd
    subst this
    exact good_dig_cm _ hdig

variable {t0 : Sym} {parts : List Part} {tl : List Sym}

theorem opLine_chain (ho : OpOK t0 parts tl) : List.IsChain goodPair ((opLine t0 parts tl).drop 1) := by
  unfold opLine
  simp only [List.drop_succ_cons, List.drop_zero]
  obtain ⟨hc, hh⟩ := tail_chain ho.tail
  refine parts_chain parts tl (fun pa hpa => ?_) (fun pa hpa => ?_) hc hh
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hpa
    exact sign_sg ho i hi
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hpa
    exact ho.atoms i hi

/-- every pair of places in the body is a good pair -/
theorem op_good (ho : OpOK t0 parts tl) (hs : Shows w (opLine t0 parts tl)) (p : ℕ) (h1 : 1 ≤ p)
    (h2 : p + 2 ≤ (opLine t0 parts tl).length) : goodPair (w (p + 1)) (w p) :=
  hs.pairs (opLine_chain ho) p h1 h2

end TM.Parse.Sem
