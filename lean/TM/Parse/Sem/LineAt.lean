/-
TM.Parse.Sem.LineAt: the line in front of a MARK and the MARK's window (lemma P, part P5).

For a text of the shape and a MARK at position j, w = symWin (winAt ts j) (place p holds the symbol of the token at j - p), and a
parser that meets the specification on qAlpha: the interface holds the line L (`okParse parse (lineAt q4 ts j) = some L`)
exactly when the window shows `symLine L` behind a break and the interface can hold L (`lineOk L`) (`shows_of_held`,
`held_of_shows`).  The tokens of a written line are fixed by their symbols (`tok_eq_of_sym`).
-/
import TM.Parse.Sem.Alpha
import TM.Glue
import TM.Parse.IntChain

namespace TM.Parse.Sem

open TM TM.System1 TM.Parse

/-! ## Line symbols and their tokens -/

/-- a symbol of a written line: not a break, not another token -/
def lineSymB : Sym → Bool
  | .br => false
  | .oth => false
  | _ => true

theorem lsb_valS (v : ℕ) : ∀ s ∈ valS v, lineSymB s = true := by
  intro s h
  simp only [valS, List.mem_cons] at h
  rcases h with rfl | h
  · rfl
  · have hd := mem_decS h
    cases s <;> simp_all [Sym.isDig, lineSymB]

theorem lsb_opSym (a : Operand Nm) : ∀ s ∈ opSym a, lineSymB s = true := by
  cases a with
  | name n => intro s h; simp only [opSym, List.mem_singleton] at h; subst h; rfl
  | num k => exact lsb_valS k

theorem lsb_more (more : List (Sign × Operand Nm)) :
    ∀ s ∈ more.flatMap (fun sq => signS sq.1 :: opSym sq.2), lineSymB s = true := by
  intro s h
  rw [List.mem_flatMap] at h
  obtain ⟨⟨sg, o⟩, _, h⟩ := h
  rw [List.mem_cons] at h
  rcases h with rfl | h
  · cases sg <;> rfl
  · exact lsb_opSym o s h

/-- every symbol of a written line is a line symbol -/
theorem lsb_symLine (L : Line Nm) : ∀ s ∈ symLine L, lineSymB s = true := by
  cases L <;> simp only [symLine, List.forall_mem_append, List.forall_mem_cons] <;> (repeat' constructor) <;>
    first
      | exact lsb_valS _
      | exact lsb_opSym _
      | exact lsb_more _
      | (intro s hs; simp at hs)

/-- the token of a line symbol -/
def symTok : Sym → ℕ
  | .dig d => Q4.digitIds.getD d.val 0
  | .sp => Q4.spaceId
  | .eq => 284
  | .pl => 488
  | .mi => 481
  | .ti => 353
  | .dv => 608
  | .fd => 442
  | .mo => 1018
  | .lt => 366
  | .gt => 861
  | .cm => 11
  | .pn n => plainId n.val
  | .sn n => spacedId n.val
  | .br => 0
  | .oth => 0

theorem symTok_signSym : ∀ i < 10, symTok (signSym i) = Q4.signIds.getD i 0 := by decide +kernel

theorem digitIds_length : Q4.digitIds.length = 10 := rfl
theorem signIds_length : Q4.signIds.length = 10 := rfl

theorem nameIds_length : Q4.nameIds.length = 474 := by decide +kernel

theorem getD_eq_get {l : List ℕ} {i : ℕ} (h : i < l.length) : l.getD i 0 = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rfl

/-- every token is a break, another token, or the token of its symbol -/
theorem tokSym_cases (t : ℕ) : tokSym t = .br ∨ tokSym t = .oth ∨ t = symTok (tokSym t) := by
  cases hd : idxIn Q4.digitIds t with
  | some d =>
    have hlt : d < 10 := by have := idxIn_lt hd; rw [digitIds_length] at this; exact this
    have e : tokSym t = .dig ⟨d, hlt⟩ := by simp [tokSym, hd, hlt]
    right; right
    rw [e]
    simp only [symTok]
    rw [getD_eq_get (idxIn_lt hd)]
    exact (idxIn_get hd).symm
  | none =>
    by_cases hsp : t = Q4.spaceId
    · right; right
      have e : tokSym t = .sp := by unfold tokSym; rw [hd]; exact if_pos hsp
      rw [e]
      exact hsp
    · cases hsg : idxIn Q4.signIds t with
      | some i =>
        have hlt : i < 10 := by have := idxIn_lt hsg; rw [signIds_length] at this; exact this
        have e : tokSym t = signSym i := by simp [tokSym, hd, hsp, hsg]
        right; right
        rw [e, symTok_signSym i hlt, getD_eq_get (idxIn_lt hsg)]
        exact (idxIn_get hsg).symm
      | none =>
        by_cases hbr : t ∈ Q4.breakIds
        · left
          simp [tokSym, hd, hsp, hsg, hbr]
        · cases hpl : idxIn (Q4.nameIds.map Prod.fst) t with
          | some n =>
            have hlt : n < 474 := by have := idxIn_lt hpl; simpa [nameIds_length] using this
            have e : tokSym t = .pn ⟨n, hlt⟩ := by simp [tokSym, hd, hsp, hsg, hbr, hpl, hlt]
            right; right
            rw [e]
            simp only [symTok, plainId]
            have hg := idxIn_get hpl
            have hl2 : n < Q4.nameIds.length := by rw [nameIds_length]; exact hlt
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl2]
            simp only [Option.getD_some]
            rw [← hg, List.getElem_map]
          | none =>
            cases hsn : idxIn (Q4.nameIds.map Prod.snd) t with
            | some n =>
              have hlt : n < 474 := by have := idxIn_lt hsn; simpa [nameIds_length] using this
              have e : tokSym t = .sn ⟨n, hlt⟩ := by simp [tokSym, hd, hsp, hsg, hbr, hpl, hsn, hlt]
              right; right
              rw [e]
              simp only [symTok, spacedId]
              have hg := idxIn_get hsn
              have hl2 : n < Q4.nameIds.length := by rw [nameIds_length]; exact hlt
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl2]
              simp only [Option.getD_some]
              rw [← hg, List.getElem_map]
            | none =>
              right; left
              simp [tokSym, hd, hsp, hsg, hbr, hpl, hsn]

/-- **two tokens with the same line symbol are the same token** -/
theorem tok_eq_of_sym {t t' : ℕ} (h : tokSym t = tokSym t') (hl : lineSymB (tokSym t') = true) : t = t' := by
  rcases tokSym_cases t' with h2 | h2 | h2
  · rw [h2] at hl; simp [lineSymB] at hl
  · rw [h2] at hl; simp [lineSymB] at hl
  · rcases tokSym_cases t with h1 | h1 | h1
    · rw [h1] at h; rw [← h] at hl; simp [lineSymB] at hl
    · rw [h1] at h; rw [← h] at hl; simp [lineSymB] at hl
    · rw [h1, h2, h]

/-! ## The last break before a position -/

variable {T : ℕ} (ts : Fin T → Fin Vq)

theorem lastBreak_some {j b : ℕ} (hj : j ≤ T) (hb : b < j) (hbk : ∀ h : b < T, q4.brk (ts ⟨b, h⟩) = true)
    (hno : ∀ i (h : i < T), b < i → i < j → q4.brk (ts ⟨i, h⟩) = false) : lastBreak q4 ts j = some b := by
  rw [lastBreak_eq_range, filter_range_cut _ hj (fun i hi => by simp; omega)]
  have hsplit : List.range j = List.range b ++ [b] ++ (List.range (j - b - 1)).map (fun x => b + 1 + x) := by
    rw [← List.range_succ, ← List.range_add]
    congr 1
    omega
  rw [hsplit, List.filter_append, List.filter_append]
  have h3 : ((List.range (j - b - 1)).map (fun x => b + 1 + x)).filter
      (fun i => decide (i < j) && (if h : i < T then q4.brk (ts ⟨i, h⟩) else false)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    simp only [List.mem_map, List.mem_range] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    have hT : b + 1 + y < T := by omega
    simp [show b + 1 + y < j by omega, hT, hno (b + 1 + y) hT (by omega) (by omega)]
  have h2 : [b].filter (fun i => decide (i < j) && (if h : i < T then q4.brk (ts ⟨i, h⟩) else false)) = [b] := by
    have hT : b < T := by omega
    simp [hb, hT, hbk hT]
  rw [h3, h2, List.append_nil, List.getLast?_concat]

theorem lastBreak_none_imp {j : ℕ} (hj : j ≤ T) (h : lastBreak q4 ts j = none) :
    ∀ i (hi : i < T), i < j → q4.brk (ts ⟨i, hi⟩) = false := by
  rw [lastBreak_eq_range, List.getLast?_eq_none_iff, List.filter_eq_nil_iff] at h
  intro i hi hij
  have := h i (List.mem_range.2 hi)
  simpa [hij, hi] using this

theorem lastBreak_some_lt {j b : ℕ} (h : lastBreak q4 ts j = some b) : b < j := by
  rw [lastBreak_eq_range] at h
  have hm := List.mem_of_getLast? h
  rw [List.mem_filter] at hm
  have := hm.2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.1

theorem brk_iff (t : Fin Vq) : q4.brk t = true ↔ tokSym t.val = .br := by
  rw [tokSym_br_iff]
  show decide (t.val ∈ Q4.breakIds) = true ↔ _
  simp

theorem mem_breaks_iff (t : Fin Vq) : t ∈ qAlpha.breaks ↔ t.val ∈ Q4.breakIds := by
  rw [← qAlpha_breaks, List.mem_map]
  constructor
  · intro h; exact ⟨t, h, rfl⟩
  · rintro ⟨t', h, e⟩; rw [← Fin.ext e]; exact h

/-! ## The window of a MARK -/

variable {ts}

theorem win_at {j : Fin T} (hj32 : 32 ≤ j.val) (p : ℕ) (hp : p ≤ 32) :
    symWin (winAt ts j.val) p = tokSym (ts ⟨j.val - p, by omega⟩).val := by
  unfold symWin winAt
  rw [dif_pos ⟨by omega, by omega⟩]

theorem lineAt_get (j b : ℕ) (hj : j ≤ T) (hb : b ≤ j) (i : ℕ) (hi : i < (((List.ofFn ts).take j).drop b).length) :
    (((List.ofFn ts).take j).drop b)[i] = ts ⟨b + i, by simp at hi; omega⟩ := by
  simp only [List.getElem_drop, List.getElem_take, List.getElem_ofFn]

theorem lineAt_len (j b : ℕ) (hj : j ≤ T) : (((List.ofFn ts).take j).drop b).length = j - b := by
  simp only [List.length_drop, List.length_take, List.length_ofFn]
  omega

theorem symLine_length (L : Line Nm) : (symLine L).length = (qAlpha.render L).length := by
  rw [← render_sym, symsOf, List.length_map]

/-- **the interface holds L: the window shows L behind a break** -/
theorem shows_of_held (parse : List (Fin Vq) → Option (Line Nm)) (hps : qAlpha.ParseSpec parse) (hsh : Shape q4 ts)
    (j : Fin T) (hjm : ts j = q4.MARK) (L : Line Nm) (h : okParse parse (lineAt q4 ts j.val) = some L) :
    Shows (symWin (winAt ts j.val)) (symLine L) ∧ lineOk L = true := by
  have hj32 : 32 ≤ j.val := hsh.2 j (Or.inl hjm)
  unfold okParse at h
  rw [Option.filter_eq_some_iff] at h
  obtain ⟨hp, hok⟩ := h
  obtain ⟨b, hb, hl, hlen⟩ := (hps _ L).1 hp
  refine ⟨?_, hok⟩
  have hsl := symLine_length L
  set n := (qAlpha.render L).length with hn
  -- the line starts at the last break
  cases hlb : lastBreak q4 ts j.val with
  | none =>
    exfalso
    have hno := lastBreak_none_imp ts j.isLt.le hlb 0 (by omega) (by omega)
    have h0 : (lineAt q4 ts j.val)[0]'(by rw [hl]; simp) = b := by simp only [hl, List.getElem_cons_zero]
    unfold lineAt at h0
    simp only [hlb, Option.getD_none] at h0
    rw [lineAt_get (ts := ts) j.val 0 j.isLt.le (by omega) 0] at h0
    simp only [Nat.add_zero] at h0
    rw [h0] at hno
    have h1 := (brk_iff b).2 (tokSym_breaks b hb)
    rw [hno] at h1
    exact Bool.false_ne_true h1
  | some b0 =>
    have hb0 := lastBreak_some_lt ts hlb
    have hL : ((List.ofFn ts).take j.val).drop b0 = b :: qAlpha.render L := by
      rw [← hl]; unfold lineAt; rw [hlb]; rfl
    have hlen2 := congrArg List.length hL
    rw [lineAt_len (ts := ts) j.val b0 j.isLt.le, List.length_cons] at hlen2
    have hget : ∀ i (hi : i < n + 1), ts ⟨b0 + i, by omega⟩ = (b :: qAlpha.render L)[i]'(by simp; omega) := by
      intro i hi
      rw [← lineAt_get (ts := ts) j.val b0 j.isLt.le (by omega) i (by rw [lineAt_len (ts := ts) j.val b0 j.isLt.le]; omega)]
      congr 1
    refine ⟨by omega, ?_, ?_, ?_⟩
    · rw [hsl, win_at hj32 _ (by omega)]
      have := hget 0 (by omega)
      simp only [Nat.add_zero, List.getElem_cons_zero] at this
      rw [show (⟨j.val - (n + 1), by omega⟩ : Fin T) = ⟨b0 + 0, by omega⟩ from Fin.ext (by simp; omega)]
      simp only [Nat.add_zero]
      rw [this]
      exact tokSym_breaks b hb
    · intro i hi
      rw [hsl] at hi ⊢
      rw [win_at hj32 _ (by omega)]
      have := hget (i + 1) (by omega)
      simp only [List.getElem_cons_succ] at this
      rw [show (⟨j.val - (n - i), by omega⟩ : Fin T) = ⟨b0 + (i + 1), by omega⟩ from Fin.ext (by simp; omega), this]
      have e := congrArg (fun l => l[i]?) (render_sym L)
      simp only [symsOf, List.getElem?_map] at e
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by rw [hsl]; omega)] at e
      simpa using e
    · intro hmem
      have := lsb_symLine L _ hmem
      simp [lineSymB] at this

/-- **the window shows a line the interface can hold behind a break: the interface holds it** -/
theorem held_of_shows (parse : List (Fin Vq) → Option (Line Nm)) (hps : qAlpha.ParseSpec parse) (hsh : Shape q4 ts)
    (j : Fin T) (hjm : ts j = q4.MARK) (L : Line Nm) (hs : Shows (symWin (winAt ts j.val)) (symLine L))
    (hok : lineOk L = true) : okParse parse (lineAt q4 ts j.val) = some L := by
  have hj32 : 32 ≤ j.val := hsh.2 j (Or.inl hjm)
  have hsl := symLine_length L
  set n := (symLine L).length with hn
  have hn31 := hs.len
  have hbrk : q4.brk (ts ⟨j.val - (n + 1), by omega⟩) = true := by
    rw [brk_iff, ← win_at hj32 _ (by omega)]
    exact hs.brk
  have hin : ∀ p, 1 ≤ p → p ≤ n → q4.brk (ts ⟨j.val - p, by omega⟩) = false := by
    intro p hp1 hp2
    have h1 := hs.at' (n - p) (by omega)
    rw [show n - (n - p) = p by omega, win_at hj32 _ (by omega)] at h1
    have h2 := lsb_symLine L _ (List.getElem_mem (by omega : n - p < (symLine L).length))
    rw [← h1] at h2
    cases hb : q4.brk (ts ⟨j.val - p, by omega⟩) with
    | false => rfl
    | true => rw [brk_iff] at hb; rw [hb] at h2; simp [lineSymB] at h2
  have hlb : lastBreak q4 ts j.val = some (j.val - (n + 1)) := by
    apply lastBreak_some ts j.isLt.le (by omega)
    · intro h; exact hbrk
    · intro i hi h1 h2
      have := hin (j.val - i) (by omega) (by omega)
      rw [show (⟨j.val - (j.val - i), by omega⟩ : Fin T) = ⟨i, hi⟩ from Fin.ext (by simp; omega)] at this
      exact this
  have hline : lineAt q4 ts j.val = ts ⟨j.val - (n + 1), by omega⟩ :: qAlpha.render L := by
    unfold lineAt
    rw [hlb, Option.getD_some]
    apply List.ext_getElem
    · rw [lineAt_len (ts := ts) j.val _ j.isLt.le, List.length_cons, ← hsl]; omega
    · intro i h1 h2
      rw [lineAt_get (ts := ts) j.val _ j.isLt.le (by omega) i h1]
      cases i with
      | zero => simp
      | succ i =>
        simp only [List.getElem_cons_succ]
        apply Fin.ext
        have hi : i < n := by rw [lineAt_len (ts := ts) j.val _ j.isLt.le] at h1; omega
        apply tok_eq_of_sym
        · have h3 := hs.at' i (by omega)
          rw [win_at hj32 _ (by omega)] at h3
          rw [show (⟨j.val - (n + 1) + (i + 1), by omega⟩ : Fin T) = ⟨j.val - (n - i), by omega⟩ from
            Fin.ext (by simp; omega), h3]
          have e := congrArg (fun l => l[i]?) (render_sym L)
          simp only [symsOf, List.getElem?_map] at e
          rw [List.getElem?_eq_getElem (by rw [← hsl]; omega), List.getElem?_eq_getElem (by omega)] at e
          simpa using e.symm
        · have e := congrArg (fun l => l[i]?) (render_sym L)
          simp only [symsOf, List.getElem?_map] at e
          rw [List.getElem?_eq_getElem (by rw [← hsl]; omega), List.getElem?_eq_getElem (by omega)] at e
          simp only [Option.map_some, Option.some.injEq] at e
          rw [e]
          exact lsb_symLine L _ (List.getElem_mem _)
  unfold okParse
  rw [hline, Option.filter_eq_some_iff]
  refine ⟨(hps _ L).2 ⟨_, (mem_breaks_iff _).2 ((tokSym_br_iff _).1 ((brk_iff _).1 hbrk)), rfl, by omega⟩, hok⟩

end TM.Parse.Sem
