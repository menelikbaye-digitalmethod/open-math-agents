import Mathlib

/-!
# OEIS A238506: primes of the forms |P_i ± P_n/P_i| and |P_i/2 ± 2 P_n/P_i|

Source: https://oeis.org/A238506
Credit: Sudharsan Rajendiran

A238506(n), for `n ≥ 2`, counts the primes among `|P_i + P_n/P_i|`, `|P_i - P_n/P_i|`,
`|P_i/2 + 2 P_n/P_i|` and `|P_i/2 - 2 P_n/P_i|` for `2 ≤ i ≤ n`, where `P_i` is the `i`-th
primorial (product of the first `i` primes, A002110); equal primes arising from different cases
are counted separately. Lei Zhou (February 2014) conjectures that all terms are greater than zero.

Conventions: `P i = Product_{j < i} prime(j+1)`, so `P 2 = 6`; all quantities are integers
(`P i ∣ P n` for `i ≤ n`, and `P i` is even for `i ≥ 1`), computed in `ℤ` with `ℕ` division
of exact quotients, and primality of an absolute value is `Nat.Prime` of `Int.natAbs`. The
count `a n` sums, over `i`, the number of the four cases giving a prime.
-/

namespace OMA.S_oeis_a238506

/-- The `i`-th primorial A002110(i): the product of the first `i` primes. -/
noncomputable def P (i : ℕ) : ℕ := ∏ j ∈ Finset.range i, Nat.nth Nat.Prime j

/-- The four numbers tested for the pair `(i, n)`. -/
noncomputable def cases (n i : ℕ) : List ℤ :=
  [(P i : ℤ) + (P n / P i : ℕ), (P i : ℤ) - (P n / P i : ℕ),
    (P i / 2 : ℕ) + 2 * (P n / P i : ℕ), (P i / 2 : ℕ) - 2 * (P n / P i : ℕ)]

/-- A238506(n): the number of primes among the cases, counted with multiplicity over `2 ≤ i ≤ n`. -/
noncomputable def a (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc 2 n, ((cases n i).filter fun v => decide (Nat.Prime v.natAbs)).length

theorem main : ∀ n : ℕ, 2 ≤ n → 0 < a n := by
  sorry

end OMA.S_oeis_a238506
