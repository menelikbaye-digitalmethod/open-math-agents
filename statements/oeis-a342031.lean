import Mathlib

/-!
# OEIS A342031: starts of runs of 5 consecutive numbers with mutually distinct exponents

Source: https://oeis.org/A342031
Credit: Sudharsan Rajendiran

A342031 lists the starts of runs of 5 consecutive numbers that have mutually distinct exponents in
their prime factorization (A130091): `1, 16, 241, 2644, 4372, 1431124, ...`. Aktaş and Ram Murty
(2017) said that we may conjecture (based on numerical evidence) that there are no 6 consecutive
numbers with this property. We state: no run of 6 consecutive positive integers all have mutually
distinct exponents.

Conventions: `n` has mutually distinct exponents if distinct primes dividing `n` occur with
distinct exponents in `n.factorization`; `1` qualifies (empty factorization), as in A130091. The
run must consist of positive integers: `0` would satisfy the condition vacuously in Mathlib (its
factorization is `0`), and `0, 1, ..., 5` would otherwise be a spurious run. Checked: no such run of
6 starts below `3 * 10^6`, and the runs of 5 there reproduce the first 6 terms.
-/

namespace OMA.S_oeis_a342031

/-- `n` has mutually distinct exponents in its prime factorization (A130091). -/
def DistinctExps (n : ℕ) : Prop :=
  ∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, n.factorization p = n.factorization q → p = q

/-- Conjecture (Aktaş and Murty): there are no 6 consecutive positive integers with mutually
distinct exponents. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ¬ ∀ i : ℕ, i < 6 → DistinctExps (n + i) := by
  sorry

end OMA.S_oeis_a342031
