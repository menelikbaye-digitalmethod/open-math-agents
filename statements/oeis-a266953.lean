import Mathlib

/-!
# OEIS A266953: simultaneous Goldbach decompositions of 6n-2, 6n, 6n+2 with four primes

Source: https://oeis.org/A266953
Credit: Sudharsan Rajendiran

A266953(n) is the least prime `p` such that `p - 2` and `6n - p` and either `6n + 2 - p` or
`6n + 4 - p` are also prime, or 0 if no such prime exists. M. F. Hasler observed (January 2016)
that up to `10^5` the only indices with `a(n) = 0` are 0, 1, 16, 86, 131, 151, 186, 191, 211, 226,
541, 701, and conjectured that this list is finite (and probably complete). We state the
finiteness conjecture: the set of `n` with `a(n) = 0` is finite.

Conventions: the offset is 0; `p ≤ 6n` is required so that the natural-number subtractions are
exact (it is forced anyway by `6n - p` being prime); a found `p` is at least 5, so `a(n) = 0`
holds exactly when no such prime exists. The least `p` is `Nat.find` under `open Classical in`.
-/

namespace OMA.S_oeis_a266953

/-- The condition on the prime `p` for index `n`. -/
def Cond (n p : ℕ) : Prop :=
  p.Prime ∧ (p - 2).Prime ∧ p ≤ 6 * n ∧ (6 * n - p).Prime ∧
    ((6 * n + 2 - p).Prime ∨ (6 * n + 4 - p).Prime)

open Classical in
/-- A266953(n): the least such prime, or 0 if none exists. -/
noncomputable def a (n : ℕ) : ℕ := if h : ∃ p, Cond n p then Nat.find h else 0

theorem main : Set.Finite {n : ℕ | a n = 0} := by
  sorry

end OMA.S_oeis_a266953
