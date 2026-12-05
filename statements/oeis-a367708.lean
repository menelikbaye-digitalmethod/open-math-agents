import Mathlib

/-!
# A367708: Numbers k that are neither squarefree nor prime powers such that max(A119288(k), A053669(k)) <= A003557(k) < A007947(k).

Source: https://oeis.org/A367708
Credit: @rantech-za

Conjecture (Michael De Vlieger, in the comments of A367708): the sequence contains most highly
composite numbers (A002182).

Formalization notes:
* k is a term iff k is not squarefree, not a prime power, and
  max(A119288(k), A053669(k)) <= A003557(k) < A007947(k), where
  - A007947(k) = rad(k), the product of the distinct primes dividing k;
  - A003557(k) = k / rad(k);
  - A119288(k) = the second smallest prime factor of k (k has at least two distinct primes
    because it is not a prime power), written as the least prime dividing k other than
    `k.minFac`;
  - A053669(k) = the least prime not dividing k.
  The least elements are written with `sInf`; both sets are nonempty for the k concerned.
  This reproduces the 53 terms of DATA (50, 75, 80, ..., 756) exactly.
* A highly composite number is a positive m with more divisors than every smaller positive
  integer (1, 2, 4, 6, 12, 24, 36, 48, 60, 120, ...).
* The source says only most. The standard reading taken here is all but finitely many: the
  set of highly composite numbers that are not terms is finite. Some are not terms, so all
  cannot be meant: among the 423 highly composite numbers below 10^40 the only non-terms are
  1, 2, 4, 6, 12, 24, 36, 48, 60, 120, 180, 840, 1260, 1680, 27720, 45360 and 50400.
-/

namespace OMA.S_oeis_a367708

theorem main :
    {m : ℕ | (0 < m ∧ ∀ j : ℕ, 0 < j → j < m → j.divisors.card < m.divisors.card) ∧
      ¬ (¬ Squarefree m ∧ ¬ IsPrimePow m ∧
        max (sInf {p : ℕ | p.Prime ∧ p ∣ m ∧ p ≠ m.minFac})
            (sInf {p : ℕ | p.Prime ∧ ¬ p ∣ m}) ≤ m / ∏ p ∈ m.primeFactors, p ∧
        m / ∏ p ∈ m.primeFactors, p < ∏ p ∈ m.primeFactors, p)}.Finite := by
  sorry

end OMA.S_oeis_a367708
