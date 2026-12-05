import Mathlib

/-!
# OEIS A293756: under the prime k-tuple conjecture, A293756 is infinite

Source: https://oeis.org/A293756
Credit: Sudharsan Rajendiran

A293756(n) is the smallest number `k` with `n` prime factors such that `d + k/d` is prime for every
divisor `d` of `k` (1, 2, 6, 30, 210, 186162, ...). Carl Pomerance remarked (Nov 2017) that if the
k-tuple conjecture is true, then this sequence is infinite, i.e., `a(n)` exists for every `n`. We state
this implication, with the k-tuple conjecture in its standard form for linear forms (Dickson's
conjecture): if `k` linear forms `c_i m + b_i` with `c_i ≥ 1` have no fixed prime divisor of their
product, then they are simultaneously positive primes for infinitely many `m`.

Conventions: the number of prime factors is `k.primeFactors.card` (any such `k` is squarefree, since
`p^2 ∣ k` makes `p + k/p` divisible by `p` and larger than `p`, so this agrees with counting with
multiplicity); `k / d` is exact for `d ∣ k`. The sequence is infinite iff for every `n` some `k` with
the property has `n` prime factors.
-/

namespace OMA.S_oeis_a293756

/-- The prime k-tuple conjecture (Dickson's conjecture) for linear forms. -/
def KTuple : Prop :=
  ∀ (k : ℕ) (c b : Fin k → ℤ), (∀ i, 1 ≤ c i) →
    (∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ∣ ∏ i, (c i * m + b i)) →
      Set.Infinite {m : ℕ | ∀ i, 0 < c i * m + b i ∧ (c i * m + b i).natAbs.Prime}

/-- `k` has the property of A293756: `d + k/d` is prime for every divisor `d` of `k`. -/
def Good (k : ℕ) : Prop := ∀ d ∈ k.divisors, (d + k / d).Prime

theorem main : KTuple → ∀ n : ℕ, ∃ k : ℕ, k.primeFactors.card = n ∧ Good k := by
  sorry

end OMA.S_oeis_a293756
