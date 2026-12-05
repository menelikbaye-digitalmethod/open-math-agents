import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Data.Fintype.Card

/-!
# Efficient decoding of the E8/Leech lattice

Source: https://mathoverflow.net/questions/457634
Credit: @yhay81

The question encodes blocks of 8 Gaussian samples by the points of the `E8` lattice in the ball
of radius `√10` around the origin, and asks how to decode a 16-bit pattern into such a vector
efficiently. To save one bit it says: observe that all vectors in `E8` have an even number of
negative components, so we can store the sign for each component with 7 bits and calculate the
last one through parity.

That observation is stated here, restricted to the asker's ball, for the standard model of
`E8` (as in Conway and Sloane): the vectors `x ∈ ℝ^8` whose coordinates are either all
integers or all in `ℤ + 1/2`, with even coordinate sum. The claim is: every `x ∈ E8` with
`∑ x_i^2 ≤ 10` has an even number of negative coordinates.

Not stated here: the questions themselves (efficient decoding, and why `E8` beats
quantizing each sample separately).
-/

namespace OMA.S_mo_457634

/-- The `E8` lattice in its standard coordinates. -/
def E8 : Set (Fin 8 → ℝ) :=
  {x | ((∀ i, ∃ k : ℤ, x i = k) ∨ (∀ i, ∃ k : ℤ, x i = k + 1 / 2)) ∧
    ∃ m : ℤ, ∑ i, x i = 2 * m}

/-- Every vector of `E8` in the ball of radius `√10` has an even number of negative
coordinates. -/
theorem main :
    ∀ x ∈ E8, ∑ i, x i ^ 2 ≤ 10 →
      Even (Finset.univ.filter (fun i => x i < 0)).card := by
  sorry

end OMA.S_mo_457634
