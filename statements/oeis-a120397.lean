import Mathlib

/-!
# A120397: representing a prime as sums of at most 3 primes covering all smaller odd primes

Source: https://oeis.org/A120397 (Robin Garcia, Jul 01 2006)

A120397(n) is the "minimal number of steps needed to represent a prime >=5 as a sum of at most 3
primes such that all the previous odd primes are represented", e.g. 13 = 2+11 = 3+5+5 = 3+3+7
(3 steps). The entry states: "Conjecture: Every prime >=5 can be represented as a sum of at most
3 primes, such that all the previous odd primes are represented."

Conventions:
* A "step" is one representation of p as a sum of at most 3 primes (a list of at most three
  primes with sum p). A finite family of such representations covers every odd prime q < p
  exactly when each such q occurs in at least one representation, which is what we state.
* Checked numerically: the property holds for all primes 5 ≤ p < 3000.
-/

namespace OMA.S_oeis_a120397

/-- For every prime `p ≥ 5` and every odd prime `q < p`, some representation of `p` as a sum
of at most three primes uses `q`. -/
theorem main : ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ q : ℕ, q.Prime → q ≠ 2 → q < p →
    ∃ l : List ℕ, l.length ≤ 3 ∧ (∀ x ∈ l, x.Prime) ∧ q ∈ l ∧ l.sum = p := by
  sorry

end OMA.S_oeis_a120397
