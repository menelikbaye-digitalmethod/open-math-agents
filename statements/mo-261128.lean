import Mathlib

/-!
# Finding largest triangular submatrix in binary matrices

Source: https://mathoverflow.net/questions/261128

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

The question calls a square 0/1 matrix *triangular* if all entries below (or above) the main
diagonal (or the off diagonal) are zero and all entries on that diagonal are equal to one.
It gives the `6 × 6` matrix `M` (rows `111111 / 101111 / 111001 / 001011 / 111111 / 101001`) and
states two examples: the `3 × 3` submatrix `M([3,4,5],[4,5,6])` (rows 3,4,5 and columns 4,5,6,
1-indexed, in this order) which is triangular, and the "less obvious" `4 × 4` submatrix
`M([2,3,6,4],[4,2,1,5])`. This file formalizes exactly these two stated examples (with the row
and column index lists as written, with injective index lists); the algorithmic question about
finding the largest triangular submatrix is not formalized, and nothing is claimed about
maximality. `IsTri` encodes the four variants: ones on the main diagonal with zeros below it, or
above it; ones on the off (anti-) diagonal with zeros on the side of the corner `(0,0)`, or on the
opposite side.
-/

namespace OMA.S_mo_261128

/-- The matrix of the question. -/
def M : Matrix (Fin 6) (Fin 6) ℕ :=
  !![1, 1, 1, 1, 1, 1;
     1, 0, 1, 1, 1, 1;
     1, 1, 1, 0, 0, 1;
     0, 0, 1, 0, 1, 1;
     1, 1, 1, 1, 1, 1;
     1, 0, 1, 0, 0, 1]

/-- Triangular in the sense of the question (four variants, `k × k` 0/1 matrices). -/
def IsTri {k : ℕ} (A : Matrix (Fin k) (Fin k) ℕ) : Prop :=
  ((∀ i, A i i = 1) ∧ ∀ i j, j < i → A i j = 0) ∨
  ((∀ i, A i i = 1) ∧ ∀ i j, i < j → A i j = 0) ∨
  ((∀ i, A i (Fin.rev i) = 1) ∧ ∀ i j, j < Fin.rev i → A i j = 0) ∨
  ((∀ i, A i (Fin.rev i) = 1) ∧ ∀ i j, Fin.rev i < j → A i j = 0)

theorem main :
    Function.Injective (![2, 3, 4] : Fin 3 → Fin 6) ∧
    Function.Injective (![3, 4, 5] : Fin 3 → Fin 6) ∧
    IsTri (M.submatrix (![2, 3, 4] : Fin 3 → Fin 6) (![3, 4, 5] : Fin 3 → Fin 6)) ∧
    Function.Injective (![1, 2, 5, 3] : Fin 4 → Fin 6) ∧
    Function.Injective (![3, 1, 0, 4] : Fin 4 → Fin 6) ∧
    IsTri (M.submatrix (![1, 2, 5, 3] : Fin 4 → Fin 6) (![3, 1, 0, 4] : Fin 4 → Fin 6)) := by
  sorry

end OMA.S_mo_261128
