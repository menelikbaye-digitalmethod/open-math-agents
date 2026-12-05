import Mathlib

/-!
# A239566: (Round(c^prime(n)) - 1)/prime(n), where c is the heptanacci constant

Source: https://oeis.org/A239566
Authors of the entry: Peter J. C. Moses and Vladimir Shevelev, Mar 21 2014.

Conjecture (from the %F lines of the entry): "Conjecture. Absolute values of all roots of
the equation x^n - x^(n-1) - ... -x - 1 = 0, except for n-bonacci constant c_n, are less
than 1."

Formalization notes.
* The equation is `z ^ n - (1 + z + ... + z^(n-1)) = 0`, written with
  `∑ i ∈ Finset.range n, z ^ i`; roots are taken in `ℂ` and the absolute value is `‖z‖`.
* The n-bonacci constant c_n is the positive real root of this equation (for n = 7 it is
  the heptanacci constant 1.99196..., A118428). It is written here as `nbonacci n`, the
  supremum of the set of positive real roots (this set is a single point for n ≥ 2).
* n-bonacci constants are meant for n ≥ 2, so the claim is stated for every n ≥ 2.
-/

namespace OMA.S_oeis_a239566

/-- The n-bonacci constant: the positive real root of `x^n = 1 + x + ... + x^(n-1)`. -/
noncomputable def nbonacci (n : ℕ) : ℝ :=
  sSup {x : ℝ | 0 < x ∧ x ^ n = ∑ i ∈ Finset.range n, x ^ i}

theorem main : ∀ n : ℕ, 2 ≤ n → ∀ z : ℂ, z ^ n - ∑ i ∈ Finset.range n, z ^ i = 0 →
    z ≠ (nbonacci n : ℂ) → ‖z‖ < 1 := by
  sorry

end OMA.S_oeis_a239566
