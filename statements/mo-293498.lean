import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Divisible orientation preserving diffeomorphism which is time-1 map of no smooth flow

Source: https://mathoverflow.net/questions/293498
Credit: @xor2k

The post ends with a related question of its own:

  'As a related question: Is $SL(2,\mathbb{Z})$ a divisible group?'

Only this related question is stated here. The main question of the post (a smooth
orientation preserving diffeomorphism of a compact manifold that has smooth n-th roots for
every n but is not the time-1 map of any smooth vector field, and the square root of the
linear Anosov map of the 2-torus given by the matrix [[2,1],[1,1]]) is not stated here.

Reading choices:
* SL(2,Z) is Mathlib's `Matrix.SpecialLinearGroup (Fin 2) ℤ` (2 by 2 integer matrices of
  determinant 1, with matrix multiplication).
* Divisible is taken in the usual sense for a (not necessarily abelian) group: for every
  element g and every integer n with n at least 1 there is an element h with h ^ n = g.
  The answer is expected to be negative; `main` is the positive claim as asked.

Disclosure: the dump of the page (ending April 2024) contains no answers to this question;
later answers were not available.
-/

namespace OMA.S_mo_293498

/-- The question as asked: SL(2,Z) is a divisible group. -/
theorem main : ∀ (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (n : ℕ), 1 ≤ n →
    ∃ h : Matrix.SpecialLinearGroup (Fin 2) ℤ, h ^ n = g := by
  sorry

end OMA.S_mo_293498
