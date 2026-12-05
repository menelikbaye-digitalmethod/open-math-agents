import Mathlib

/-!
# A364004: orders of simple groups `PSL(2,K)` with exactly 4 prime divisors

Source: https://oeis.org/A364004
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

A364004 lists the orders of the simple groups `PSL(2,q)` that have exactly 4 distinct prime
divisors: 660, 1092, 4080, 3420, 6072, 7800, 9828, 14880, ... (in the order of the
corresponding `q` = 11, 13, 16, 19, 23, 25, 27, 31, ..., listed in A364003). For instance
`|PSL(2,11)| = 660 = 2^2 * 3 * 5 * 11`.

Conjecture (OEIS comment, see Bugeaud, Cao and Mignotte): the sequence is infinite.

Formalization notes:
* The order of `PSL(2,q)` is `q*(q^2-1)/gcd(2, q-1)` for a prime power `q`, and the group is
  simple exactly for `q >= 4`. The statement is written with this order formula rather than
  with the groups themselves.
* The set of orders with exactly 4 distinct prime divisors is asserted to be infinite.
-/

namespace OMA.S_oeis_a364004

/-- The order of `PSL(2,q)`. -/
def pslOrder (q : ℕ) : ℕ :=
  q * (q ^ 2 - 1) / Nat.gcd 2 (q - 1)

/-- Infinitely many orders of simple groups `PSL(2,q)` have exactly 4 prime divisors. -/
theorem main :
    {N : ℕ | ∃ q : ℕ, IsPrimePow q ∧ 4 ≤ q ∧ N = pslOrder q ∧ N.primeFactors.card = 4}.Infinite := by
  sorry

end OMA.S_oeis_a364004
