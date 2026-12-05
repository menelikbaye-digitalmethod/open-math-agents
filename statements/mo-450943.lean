import Mathlib

/-!
# Diophantine equations involving the difference between a perfect square and a perfect cube

Source: https://mathoverflow.net/questions/450943 (asked by Bogdan Grechuk)

The question asks:
(a) Do there exist infinitely many triples `(x, y, z)` of integers with `z ≠ 0` such that
`z (x^3 - y^2) = x + 1`?
(b) The same question for `z (x^3 - y^2) = y + 1`.
In other words, are there infinitely many pairs of integers `(x, y)`, with the relevant
coordinate not equal to `-1`, such that `x^3 - y^2` divides (a) `x + 1`, resp. (b) `y + 1`?

Formalization notes:
* `main` formalizes part (b): the set of integer pairs `(x, y)` with `y ≠ -1` for which some
  nonzero integer `z` satisfies `z (x^3 - y^2) = y + 1` is infinite.
* The condition `y ≠ -1` excludes the degenerate solutions in which `y + 1 = 0`
  (then `x = 1`, `y = -1` works with any `z`).
* Part (a) is not formalized here; it is a separate question about the other equation.
-/

namespace OMA.S_mo_450943

/-- Part (b): there are infinitely many integer pairs `(x, y)` with `y ≠ -1` such that
`z (x^3 - y^2) = y + 1` for some nonzero integer `z`. -/
theorem main : Set.Infinite {p : ℤ × ℤ | p.2 ≠ -1 ∧ ∃ z : ℤ, z ≠ 0 ∧
    z * (p.1 ^ 3 - p.2 ^ 2) = p.2 + 1} := by
  sorry

end OMA.S_mo_450943
