import Mathlib

/-!
# OEIS A273432: sums of four squares with 2x + y - z a nonnegative cube

Source: https://oeis.org/A273432
Credit: Sudharsan Rajendiran

A273432(n) (offset 0) is the number of ordered ways to write `n` as `x^2 + y^2 + z^2 + w^2` with
`2x + y - z` a nonnegative cube, where `x, y, z, w` are nonnegative integers with `y ≤ z`.
Zhi-Wei Sun conjectured:
(i) for each `c = 1, 2, 4` and `n = 0, 1, 2, ...`, we can write `n` as `x^2 + y^2 + z^2 + w^2` with
`c(2x + y - z)` a nonnegative cube, where `x, y, z, w` are nonnegative integers with `y ≤ z`
(the case `c = 1` says `a(n) > 0`);
(ii) each `n = 0, 1, 2, ...` can be written as `x^2 + y^2 + z^2 + w^2` with `x - y + z` a nonnegative
cube, where `x, y, z, w` are integers with `x ≥ y ≥ 0` and `x ≥ |z|`.
We state both parts as a conjunction.

Conventions: in (i) the variables are natural numbers and `c(2x + y - z)` is computed in `ℤ`;
a nonnegative cube is `m^3` for some natural `m`.
-/

namespace OMA.S_oeis_a273432

theorem main :
    (∀ c ∈ ({1, 2, 4} : Finset ℤ), ∀ n : ℕ, ∃ x y z w : ℕ, y ≤ z ∧
      n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      ∃ m : ℕ, c * (2 * (x : ℤ) + y - z) = (m : ℤ) ^ 3) ∧
    (∀ n : ℕ, ∃ x y z w : ℤ, 0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧
      (n : ℤ) = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℕ, x - y + z = (m : ℤ) ^ 3) := by
  sorry

end OMA.S_oeis_a273432
