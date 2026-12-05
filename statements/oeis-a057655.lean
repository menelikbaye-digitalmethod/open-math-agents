import Mathlib

/-!
# OEIS A057655: the circle problem

Source: https://oeis.org/A057655
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

`a(n)` is the number of points `(x, y)` of the square lattice with `x² + y² ≤ n` (offset 0:
`a(0) = 1`, `a(1) = 5`, `a(2) = 9`, `a(3) = 9`, `a(4) = 13`, …). The entry recalls that
`a(n) - π n = O(√n)` (Gauss), `a(n) - π n = O(n^c)` for `c = 23/73 + ε` (Huxley), and that if
`a(n) - π n = O(n^c)` then `c > 1/4` (Landau, Hardy); it states the conjecture

  `a(n) - π n = O(n^(1/4 + ε))` for all `ε > 0`.

Conventions:
* Lattice points are pairs of integers; `a n` is the cardinality of the (finite) set of
  `(x, y) : ℤ × ℤ` with `x² + y² ≤ n`.
* `O` is asymptotic as `n → ∞` over the natural numbers (Mathlib's `=O[atTop]`), with a
  constant that may depend on `ε`, and `n^(1/4 + ε)` is the real power `(n : ℝ) ^ (1/4 + ε)`.
* Compare `GaussCircleProblem.error_isBigO` in formal-conjectures, stated in the radius
  `r = √n` with an `o(1)` exponent; this file states the entry's own form.
-/

namespace OMA.S_oeis_a057655

open Filter Asymptotics

/-- A057655: the number of lattice points `(x, y)` with `x² + y² ≤ n`. -/
noncomputable def a (n : ℕ) : ℕ :=
  {p : ℤ × ℤ | p.1 ^ 2 + p.2 ^ 2 ≤ (n : ℤ)}.ncard

/-- The conjecture stated in the entry: `a(n) - π n = O(n^(1/4 + ε))` for every `ε > 0`. -/
theorem main : ∀ ε : ℝ, 0 < ε →
    (fun n : ℕ => (a n : ℝ) - Real.pi * n) =O[atTop] (fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 4 + ε)) := by
  sorry

end OMA.S_oeis_a057655
