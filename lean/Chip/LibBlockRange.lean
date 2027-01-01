/-
Chip.LibBlockRange: the block addition of a matrix unit with the limits of the format.  Where the place at which the unit cuts off lies in range, `2 ^ -126` or more, its result is a sum in the sense of `Sum32 (Lim Op32)`, which is
what the rule for rows assumes (`LibRow`).
-/
import Chip.LibBlock
import Chip.LibRange

open scoped BigOperators

namespace Chip

theorem allows_lim {f : ℤ} (hf : -126 ≤ f) : Allows f (Lim Op32) := fun x y h hx => by
  refine ⟨fun _ => h, fun low => ?_⟩
  rcases hx with rfl | hx
  · rw [h.zero, abs_zero]; norm_num
  · -- only the smallest number of the range itself, which no operation changes
    have a : (1 : ℚ) / 2 ^ 126 ≤ (2 : ℚ) ^ f := by rw [small_zpow]; exact zpow_le_zpow_right₀ (by norm_num) hf
    have e : |x| = (2 : ℚ) ^ (-126 : ℤ) := by rw [← small_zpow]; exact le_antisymm low (a.trans hx)
    have b : Bits24 x := by
      rcases abs_choice x with c | c <;> rw [c] at e
      · exact ⟨1, -126, by norm_num, by rw [e]; simp⟩
      · exact ⟨-1, -126, by norm_num, by push_cast; linarith⟩
    rw [h.exact b]; exact low

/-- **The published unit, with the limits of the format.** -/
theorem blockAdd_sumL {f : ℤ} (hf : -126 ≤ f) {ts cs : List ℚ} {c : ℚ} (hn : ts.length ≤ 16) (ht : ∀ t ∈ ts, BitsP 16 t) (hs : Sum32 (Lim Op32) cs c) (hc : Bits24 c) (big : ∃ t ∈ c :: ts, 2 ^ 24 * (2 : ℚ) ^ f ≤ |t|) :
    Sum32 (Lim Op32) (cs ++ ts) (blockAdd f c ts) := hs.block (allows_lim hf) (cutAt_cut f) hn ht hc big (cut24_beside _)

end Chip
