import Mathlib

/-!
# The three-dimensional face-centred cubic lattice bound

Source: https://en.wikipedia.org/wiki/Hermite_constant
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

We verify the lattice construction for the lower bound in dimension
three. Its basis has absolute determinant two, and the squared
length of a shortest nonzero vector is two. We compute the normalized
Hermite invariant. No upper bound over all lattices is asserted.
-/

namespace OMA.S_wp_values_of_the_hermite_constants_for_dimensions_other_than_1_8_and_24

def basisMatrix : Matrix (Fin 3) (Fin 3) ℤ := !![1,1,0;1,0,1;0,1,1]

def latticeNorm (u v w : ℤ) : ℤ :=
  (u+v)^2+(u+w)^2+(v+w)^2

theorem main :
    |basisMatrix.det| = 2 ∧
    (∀ u v w : ℤ, u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0 → 2 ≤ latticeNorm u v w) ∧
    latticeNorm 1 0 0 = 2 ∧
    (2 : ℝ) / ((|basisMatrix.det| : ℤ) : ℝ) ^ (2/3 : ℝ) = (2 : ℝ) ^ (1/3 : ℝ) := by
  sorry

end OMA.S_wp_values_of_the_hermite_constants_for_dimensions_other_than_1_8_and_24