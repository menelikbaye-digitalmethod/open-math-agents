import Mathlib

/-!
# String of integers puzzle

Source: https://mathoverflow.net/questions/33426
Credit: @SantaDemolisher

The word is linear. The first and final blocks of four equal letters may
use different letters, as clarified by the author.
-/

namespace OMA.S_mo_33426

/-- The support of the four consecutive letters starting at position i. -/
def window (w : Fin 796 → Fin 12) (i : Fin 793) : Finset (Fin 12) :=
  Finset.univ.image (fun j : Fin 4 => w ⟨i.val + j.val, by omega⟩)

/-- A word with the requested starting block and the additional ending block.
The unique start for each support counts overlaps and ignores multiplicities. -/
theorem main :
    ∃ w : Fin 796 → Fin 12,
      (window w 0).card = 1 ∧ (window w 792).card = 1 ∧
      ∀ S : Finset (Fin 12), S.Nonempty → S.card ≤ 4 →
        ∃! i : Fin 793, window w i = S := by
  sorry

end OMA.S_mo_33426
