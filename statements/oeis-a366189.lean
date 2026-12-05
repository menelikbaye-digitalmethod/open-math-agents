import Mathlib

/-!
# OEIS A366189: integral index of the Bernoulli polynomials

Source: https://oeis.org/A366189
Credit: Sudharsan Rajendiran

A366189(n) (offset 1) is the positive integer `k` such that the `k`-th derivative of the `n`-th
Bernoulli polynomial `B(n, x)` contains only integer coefficients but no lower derivative of
`B(n, x)` has this property (the integral index of `B(n, x)`; 1, 1, 2, 1, 2, 1, 2, 3, ...).
The entry conjectures that every integer appears in this sequence only a finite number of times.
We state: for every `k`, the set of `n ≥ 1` with `a(n) = k` is finite.

Conventions: `B(n, x)` is Mathlib's `Polynomial.bernoulli n` over `ℚ` (with `B(1, x) = x - 1/2`);
a rational polynomial has integer coefficients when every coefficient has denominator 1. The
integral index is the least such `k` (`sInf`; the set is nonempty since the `(n+1)`-st derivative
is 0).
-/

namespace OMA.S_oeis_a366189

/-- A366189(n): the least `k` such that the `k`-th derivative of `B(n, x)` has integer
coefficients. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∀ i : ℕ, ((Polynomial.derivative^[k] (Polynomial.bernoulli n)).coeff i).den = 1}

theorem main : ∀ k : ℕ, Set.Finite {n : ℕ | 1 ≤ n ∧ a n = k} := by
  sorry

end OMA.S_oeis_a366189
