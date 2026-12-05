import Mathlib

/-!
# OEIS A275115: least prime of the form x^2 + n*y^2 with x > 0 and y > 0

Source: https://oeis.org/A275115
Credit: Sudharsan Rajendiran

A275115(n) (offset 1) is the least prime of the form `x^2 + n*y^2` with `x > 0` and `y > 0`.
The OEIS entry observes that the differences `d = a(n) - n` are mostly perfect squares; the nonsquare
differences found are 24, 132, 258, 1032, 1167, 1518, 2103, 2472, 2652, 2706, 5793 (first occurring at
n = 5, 41, 59, 341, 314, 479, 626, 749, 881, 755, 1784), and it is conjectured that this list is complete.

We state the conjecture as an equality of sets: the set of nonsquare values `a(n) - n` over all `n ≥ 1`
is exactly the listed finite set.

Conventions: `S n` is the set of primes `x^2 + n*y^2` with `x, y ≥ 1`; `a(n)` is described as the least
element of `S n` via `IsLeast` (so no claim is made about `n` for which `S n` might be empty). Since
`x, y ≥ 1`, every element of `S n` is at least `n + 1`, so the natural-number subtraction `p - n` is exact.
-/

namespace OMA.S_oeis_a275115

/-- The set of primes of the form `x^2 + n*y^2` with `x > 0` and `y > 0`. -/
def S (n : ℕ) : Set ℕ :=
  {p | p.Prime ∧ ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ p = x ^ 2 + n * y ^ 2}

/-- The conjecturally complete list of nonsquare differences `a(n) - n`. -/
def known : Finset ℕ := {24, 132, 258, 1032, 1167, 1518, 2103, 2472, 2652, 2706, 5793}

theorem main :
    {d : ℕ | ∃ n p : ℕ, 1 ≤ n ∧ IsLeast (S n) p ∧ d = p - n ∧ ¬ IsSquare d} = (known : Set ℕ) := by
  sorry

end OMA.S_oeis_a275115
