import OMAStatements.S_oeis_a030173

-- Reduction oeis-a030173.R1 of A030173: Differences p(i)-p(j) between primes, sorted in numerical order.
-- Credit: @alpofreely
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Polignac's conjecture is stated here as an equality of two sets of positive integers. An
-- equality of sets is the conjunction of the two inclusions, which are independent claims: the
-- forward one analyses a difference of primes, the backward one has to produce a difference of
-- primes from an even number or from an odd prime minus two.

namespace OMA.R_oeis_a030173_R1

open OMA.S_oeis_a030173

/-- Every positive difference of two primes is even or an odd prime minus two. -/
def H1 : Prop :=
  {d : ℕ | 0 < d ∧ IsPrimeDifference d} ⊆
    {d : ℕ | 0 < d ∧ IsEvenOrOddPrimeMinusTwo d}

/-- Conversely, every positive number that is even or an odd prime minus two is a difference of
two primes. -/
def H2 : Prop :=
  {d : ℕ | 0 < d ∧ IsEvenOrOddPrimeMinusTwo d} ⊆
    {d : ℕ | 0 < d ∧ IsPrimeDifference d}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a030173.main :=
  fun h1 h2 => Set.Subset.antisymm h1 h2

end OMA.R_oeis_a030173_R1
