/-
TM.Parse.TableFile: the table conditions (NetSem2.TableOK) for the input rows of the true-marks file, on every token but MARK.

The joint paper's table certificate gives TableOK for the host's table with the veto vq, margin Kn / 2^64 and thresholds tq on
every ordinary token.  The file replaces the rows of the four new tokens: MARK (handled apart), YES = GIVEN = the zeroed row
PYES (TM.Parse.Rows), NO = the host's row of token 902.  With half the margin (Kh = Kn / 2) and the thresholds tqZ (tq with the
101 reserved columns at 0, where PYES is 0), the conditions hold on every token but MARK: for the host's rows by the certificate,
for PYES by one kernel check of the row (Cert.rowChk).
-/
import TM.Parse.Rows
import TM.Parse.Veto
import Cert.Sound
import NetSem2.Compose

set_option maxRecDepth 100000

open scoped BigOperators
open B16 NetSem NetSem2

namespace TM.Parse

open Cert Models.Qwen3_4B

/-- the zeroed verdict row meets the table conditions with half the margin and the thresholds tqZ -/
theorem yes_chk : rowChk PYES vq tqZ 2560 Kh 64 1 1000000 = true := by decide +kernel

/-- tqZ is tq with the reserved columns at 0 -/
theorem tqZ_chk : (List.range 2560).all (fun c => fld tqZ c == if zeroCols.contains c then 0 else fld tq c) = true := by
  decide +kernel

theorem tqZ_fld (c : Fin 2560) : fld tqZ c.val = 0 ∨ fld tqZ c.val = fld tq c.val := by
  have h := List.all_eq_true.mp tqZ_chk c.val (List.mem_range.mpr c.isLt)
  simp only [beq_iff_eq] at h
  split_ifs at h with hc
  · exact Or.inl h
  · exact Or.inr h

/-- the thresholds tqZ are at most the thresholds tq -/
theorem thr_le (c : Fin 2560) : |(rowE tqZ 2560 c).val| ≤ |(rowE tq 2560 c).val| := by
  rw [abs_val_rowE, abs_val_rowE]
  rcases tqZ_fld c with h | h
  · rw [h]
    have : magOf 0 = 0 := by decide
    rw [this, Nat.cast_zero, zero_mul]
    positivity
  · rw [h]

/-- the margin of a veto condition can be lowered -/
theorem vetoOK_mono {V d : ℕ} {E : Fin V → Fin d → B16} {ord : Fin V → Prop} {eps : ℝ} {v : Fin d → ℝ} {Kv Kv' : ℝ}
    (heps : 0 < eps) (h : VetoOK E ord eps v Kv) (hK : Kv' ≤ Kv) : VetoOK E ord eps v Kv' := by
  intro t ht
  have := h t ht
  have hr := rho_pos heps (E t)
  nlinarith

/-- **the table conditions for the file's input rows**: E' is the host's table E on every token that is not new, PYES on YES and
GIVEN, and E's row of token 902 on NO; the certificate holds for E on every token but MARK.  Then TableOK holds for E' on every
token but MARK, with the margin Kh / 2^64 and the thresholds tqZ. -/
theorem tableOK_file {E E' : Fin 151936 → Fin 2560 → B16} {eps : ℝ} (heps : eps = ((1:ℕ):ℝ) / ((1000000:ℕ):ℝ))
    (hT : TableOK E (fun t => t.val ≠ 151669) eps (vecV vq 2560) ((Kn : ℝ) / 2 ^ 64) (rowE tq 2560))
    (hold : ∀ t : Fin 151936, t.val ≠ 151669 → t.val ≠ 151670 → t.val ≠ 151671 → t.val ≠ 151672 → E' t = E t)
    (hyes : E' ⟨151670, by decide⟩ = rowE PYES 2560) (hgiven : E' ⟨151672, by decide⟩ = rowE PYES 2560)
    (hno : E' ⟨151671, by decide⟩ = E ⟨902, by decide⟩) :
    TableOK E' (fun t => t.val ≠ 151669) eps (vecV vq 2560) ((Kh : ℝ) / 2 ^ 64) (rowE tqZ 2560) := by
  have heps0 : 0 < eps := by rw [heps]; norm_num
  have hKh : (Kh : ℝ) / 2 ^ 64 ≤ (Kn : ℝ) / 2 ^ 64 := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    have := two_Kh
    have h2 : (2 * Kh : ℕ) = Kn := this
    have h3 : ((2 * Kh : ℕ) : ℝ) = (Kn : ℝ) := by exact_mod_cast h2
    push_cast at h3
    have : (0:ℝ) ≤ Kh := by positivity
    linarith
  obtain ⟨hyE, hyV⟩ := rowChk_sound (P := PYES) (Q := vq) (R := tqZ) (d := 2560) (Kn := Kh) (Ks := 64) (enum := 1)
    (eden := 1000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) yes_chk
  have hyV' : ∑ c, vecV vq 2560 c * (rowE PYES 2560 c).val + (∑ c, |vecV vq 2560 c * (rowE PYES 2560 c).val|) / 100 ≤
      -((Kh : ℝ) / 2 ^ 64) * rho eps (rowE PYES 2560) := by
    rw [heps]; exact_mod_cast hyV
  -- the host's rows, with the lower margin and thresholds
  have hE : ∀ t : Fin 151936, t.val ≠ 151669 → ∀ c, (E t c).fin ∧ ((E t c).val ≠ 0 ∨ E t c = 0#16) ∧
      |(E t c).val| ≤ 2 ^ 20 ∧ |(rowE tqZ 2560 c).val| ≤ |(E t c).val| := by
    intro t ht c
    obtain ⟨h1, h2, h3, h4⟩ := hT.emb t ht c
    exact ⟨h1, h2, h3, (thr_le c).trans h4⟩
  have hV : VetoOK E (fun t => t.val ≠ 151669) eps (vecV vq 2560) ((Kh : ℝ) / 2 ^ 64) := vetoOK_mono heps0 hT.veto hKh
  refine ⟨?_, ?_⟩
  · intro t ht c
    by_cases h70 : t.val = 151670
    · have : t = ⟨151670, by decide⟩ := Fin.ext h70
      rw [this, hyes]; exact hyE c
    by_cases h72 : t.val = 151672
    · have : t = ⟨151672, by decide⟩ := Fin.ext h72
      rw [this, hgiven]; exact hyE c
    by_cases h71 : t.val = 151671
    · have : t = ⟨151671, by decide⟩ := Fin.ext h71
      rw [this, hno]; exact hE ⟨902, by decide⟩ (by decide) c
    · rw [hold t ht h70 h71 h72]; exact hE t ht c
  · intro t ht
    by_cases h70 : t.val = 151670
    · have : t = ⟨151670, by decide⟩ := Fin.ext h70
      rw [this, hyes]; exact hyV'
    by_cases h72 : t.val = 151672
    · have : t = ⟨151672, by decide⟩ := Fin.ext h72
      rw [this, hgiven]; exact hyV'
    by_cases h71 : t.val = 151671
    · have : t = ⟨151671, by decide⟩ := Fin.ext h71
      rw [this, hno]; exact hV ⟨902, by decide⟩ (by decide)
    · rw [hold t ht h70 h71 h72]; exact hV t ht

end TM.Parse
