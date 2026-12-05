import Mathlib

/-!
# A236443: Primes which start a Cunningham chain of length 4 where every entity of the chain is smallest of twin prime.

Source: https://oeis.org/A236443
Credit: @chmillera-hub

The entry records that this sequence is infinite under the conjecture of Dickson. The statement
below is that infinitude.

A Cunningham chain of length 4 starting at `p` is `p, 2p + 1, 4p + 3, 8p + 7`, all prime. The
entry lists every prime whose four chain members are each the smaller member of a twin prime
pair, whether or not the chain can be continued: the listed term `392071679` has
`16p + 15` prime as well. The first term is `253679`.
-/

namespace OMA.S_oeis_a236443

/-- There are infinitely many primes `p` such that `p`, `2 * p + 1`, `4 * p + 3` and
`8 * p + 7` are all prime and each of them plus `2` is also prime. -/
theorem main : {p : ℕ | p.Prime ∧ (p + 2).Prime ∧
    (2 * p + 1).Prime ∧ (2 * p + 3).Prime ∧
    (4 * p + 3).Prime ∧ (4 * p + 5).Prime ∧
    (8 * p + 7).Prime ∧ (8 * p + 9).Prime}.Infinite := by
  sorry

end OMA.S_oeis_a236443
