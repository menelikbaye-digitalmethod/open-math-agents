import Mathlib

/-!
# Colorings of an N x N board with no all-white 2 x 2 square
Question: cover an `N × N` board with two kinds of boxes (black and white) so that no `2 × 2`
square is entirely white; can the number of ways be calculated? Variant (1): the up/left
boundary is glued to the down/right boundary (a torus), and the `2 × 2` condition also applies
across the seam.

Formalized here: the two counts are defined as in the question (a coloring is a function
`Fin N → Fin N → Bool`, `true` = white), and the small values are stated (not a general
formula): on the board, `2, 15, 417` colorings for `N = 1, 2, 3`; on the torus (variant (1)),
`334` colorings for `N = 3`.

Source: https://mathoverflow.net/questions/359899
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_359899

/-- Colorings of the `N × N` board (`true` = white) with no all-white `2 × 2` square. -/
def board (N : ℕ) : Finset (Fin N → Fin N → Bool) :=
  Finset.univ.filter fun g => ∀ i j : Fin N, i.val + 1 < N → j.val + 1 < N →
    ¬ (g i j = true ∧ g i (finRotate N j) = true ∧ g (finRotate N i) j = true ∧
      g (finRotate N i) (finRotate N j) = true)

/-- The same on the torus: the `2 × 2` squares wrap around the seams. -/
def torus (N : ℕ) : Finset (Fin N → Fin N → Bool) :=
  Finset.univ.filter fun g => ∀ i j : Fin N,
    ¬ (g i j = true ∧ g i (finRotate N j) = true ∧ g (finRotate N i) j = true ∧
      g (finRotate N i) (finRotate N j) = true)

theorem main : (board 1).card = 2 ∧ (board 2).card = 15 ∧ (board 3).card = 417 ∧
    (torus 3).card = 334 := by sorry

end OMA.S_mo_359899
