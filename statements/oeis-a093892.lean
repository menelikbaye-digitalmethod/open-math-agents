import Mathlib

/-!
# OEIS A093892: first occurrence of n in A093890

Source: https://oeis.org/A093892
Credit: Sudharsan Rajendiran

A093890(m) (for m ≥ 1) is the number of primes arising as the sum of one or more (distinct)
divisors of m. A093892(n) (offset 0) is the index of the first occurrence of n in A093890, or 0
if no such index exists. The entry conjectures that there are infinitely many zeros in A093892,
i.e. infinitely many n that are never a value of A093890.

Conventions: a sum of one or more divisors of m is the sum of a nonempty subset of
`m.divisors`; such a sum is at most `σ(m)`, so primes are searched in `[0, σ(m)]`.
A093892(n) is `sInf {m | 1 ≤ m ∧ A093890(m) = n}`, which is 0 exactly when the set is empty.
-/

namespace OMA.S_oeis_a093892

/-- A093890(m): the number of primes that are the sum of a nonempty set of divisors of m. -/
def b (m : ℕ) : ℕ :=
  ((Finset.range (∑ d ∈ m.divisors, d + 1)).filter
    (fun p => p.Prime ∧ ∃ S ∈ m.divisors.powerset, S.Nonempty ∧ ∑ d ∈ S, d = p)).card

/-- A093892(n): the least m ≥ 1 with A093890(m) = n, or 0 if there is none. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {m : ℕ | 1 ≤ m ∧ b m = n}

theorem main : Set.Infinite {n : ℕ | a n = 0} := by
  sorry

end OMA.S_oeis_a093892
