"""Port the joint paper's R1/Attn4B.lean to layer 1 of the true-marks file: writes TM/Parse/Attn1.lean.
  python3 -I port_attn1.py ATTN4B_LEAN OUT_LEAN"""
import sys

src_path, out_path = sys.argv[1:3]
src = open(src_path).read()
body = src[src.index('import R1.Rows4B'):]
rep = [
    ('import R1.Rows4B', 'import TM.Parse.Rows1'),
    ('namespace R1.Attn4B', 'namespace TM.Parse.Attn1'),
    ('end R1.Attn4B', 'end TM.Parse.Attn1'),
    ('R1 R1.Lay4B R1.Rows4B Models.Qwen3_4B', 'R1 TM.Parse.Lay1 TM.Parse.Rows1 Models.Qwen3_4B'),
    ('Read4B.B', 'Data.L01.B'),
    ('Read4B.A', 'A'),
    ('KeyInst4B.anc_card', 'KeyInst1.ancF_card'),
    ('KeyInst4B.anc', 'KeyInst1.ancF'),
    ('Lay4B.A_n1', 'A_n1'),
    ('2176', '4096'),
    ('(oW c = 10112 ∨ oW c = 10240 ∨ oW c = 10368 ∨ oW c = 10496)', '(oW c = 9984 ∨ oW c = 10112 ∨ oW c = 10240)'),
    ('fld tq', 'fld TM.Parse.tqZ'),
    ('|(thr s).val|', '|(rowE TM.Parse.tqZ 2560 s).val|'),
    ('(thr s).ex', '(rowE TM.Parse.tqZ 2560 s).ex'),
    ('(b := thr s)', '(b := rowE TM.Parse.tqZ 2560 s)'),
    ('|(thr c).val|', '|(rowE TM.Parse.tqZ 2560 c).val|'),
]
for a, b in rep:
    assert a in body, a
    body = body.replace(a, b)
old_ivw = body[body.index('theorem iv_w'):body.index('/-- the threshold of a column')]
new_ivw = '''theorem iv_w (w : ℕ) (hw : w = 9984 ∨ w = 10112 ∨ w = 10240) :
    ∃ k : ℕ, 47 ≤ k ∧ k ≤ 49 ∧ (bv w).fin ∧ 1 ≤ (bv w).ex ∧ (bv w).val = (2:ℝ) ^ (-(k:ℤ)) := by
  rcases hw with h | h | h <;> subst h
  · refine ⟨49, by norm_num, by norm_num, by decide, by decide, ?_⟩
    rw [val_iv, show iv 9984 = 2 ^ 84 by decide]; norm_num [zpow_neg]
  · refine ⟨48, by norm_num, by norm_num, by decide, by decide, ?_⟩
    rw [val_iv, show iv 10112 = 2 ^ 85 by decide]; norm_num [zpow_neg]
  · refine ⟨47, by norm_num, by norm_num, by decide, by decide, ?_⟩
    rw [val_iv, show iv 10240 = 2 ^ 86 by decide]; norm_num [zpow_neg]

'''
body = body.replace(old_ivw, new_ivw)
old4 = '''    · rcases hw with ((h | h) | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))'''
new3 = '''    · rcases hw with (h | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)'''
assert body.count(old4) == 1, body.count(old4)
body = body.replace(old4, new3)
for a, b in [('(hgrp : ∀ h : Fin 32, h.val < 17 → (grp h).val = h.val / 4)', '(hgrp : ∀ h : Fin 32, h.val < 32 → (grp h).val = h.val / 4)'),
             ('h.val < 17 → js.val + (h.val + 1) = p.val →', 'h.val < 32 → js.val + (h.val + 1) = p.val →'),
             ('have hh17 : h.val < 17 := by omega', 'have hh17 : h.val < 32 := h.isLt')]:
    assert a in body, a
    body = body.replace(a, b)
old_tail = body[body.index('  exact y1_gen hK heps hd hm hsq hsk hso (A := A)'):body.index('end TM.Parse.Attn1')]
new_tail = '''  exact y1_gen hK heps hd hm hsq hsk hso (A := A) hB hβ A_n1 (fun _ _ => rfl) (fun _ _ => rfl) grp hgrp hTm x p
    hxb (fun h f js _ hjs hn => HInst1.head_mk1 hK heps hE hd hm hsq hsk hB hβ hN grp hT4 hTm hPm x p hxb hKv hrow' hxp h
      js hjs f hn) hxp c

'''
body = body.replace(old_tail, new_tail)
old_sig = '''    {β Kv0 : ℝ} {thr0 : Fin 2560 → B16} (hB : BlockOK Ws Ns A β (vecV vq 2560) Kv0 thr0) (hβ : β ≤ 2 ^ 20)
    (grp : Fin 32 → Fin 8) (hgrp : ∀ h : Fin 32, h.val < 32 → (grp h).val = h.val / 4)
    {T : ℕ} (hT4 : T ≤ 4096)'''
new_sig = '''    {β Kv0 : ℝ} {thr0 : Fin 2560 → B16} (hB : BlockOK Ws Ns A β (vecV vq 2560) Kv0 thr0) (hβ : β ≤ 2 ^ 20)
    (hN : HInst1.NumsAll) (grp : Fin 32 → Fin 8) (hgrp : ∀ h : Fin 32, h.val < 32 → (grp h).val = h.val / 4)
    {T : ℕ} (hT4 : T ≤ 4096)'''
assert body.count(old_sig) == 1, body.count(old_sig)
body = body.replace(old_sig, new_sig)
hdr = '''/-
TM.Parse.Attn1: the row after the attention part of layer 1 (TM.Parse.Lay1.A) at a MARK p, column by column (the hand-over to the
class gates): the joint paper's R1.Attn4B, restated for layer 1's 32 heads, value and output rows (TM.Parse.Rows1) and thresholds
tqZ.  With y1 = K.res x (K.attnPart grp A x), on a text whose rows up to p are a MARK's input rows or ordinary rows (`RowAt`):
* at the 10 anchors, y1 p c = 1 (bits 16256);
* at an output column c (`isOut c`: its output row has one entry, of the head h = oJ c / 128, dimension oJ c % 128, weight bits
  oW c, 2^-49 .. 2^-47), with js = p - (h + 1): if the row at js is ordinary, y1 p c is finite, nonzero, and exactly (bv (oW c))
  times the normalised entry of that row at the source column oSrc c of the head's value row; if js holds a MARK's input row,
  y1 p c = +0;
* at every other column, y1 p c = +0.
Heads: TM.Parse.HInst1.head_mk1 (with the profile numbers `HInst1.NumsAll`); exact scaling: TM.Parse.Rows1.scale_down.
-/
'''
open(out_path, 'w').write(hdr + body)
print('ok')
