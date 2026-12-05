import Mathlib

/-!
# A directed graph on sets of primes

Source: https://mathoverflow.net/questions/413105
Credit: @zarnab222-dev

The question considers the directed graph on nonempty finite sets of primes in which the number
of arcs from S to T is the number of integers n > 1 whose set of prime divisors is S while the set
of prime divisors of n + 1 is T. It asserts: in fact there are two edges from {2} to {3} because
of n=2 and n=8 and an edge from {3} to {2} because of n=3, and that the graph is bipartite with
respect to whether a set contains 2. Stated here: the n > 1 giving arcs from {2} to {3} are
exactly 2 and 8; the n > 1 giving arcs from {3} to {2} are exactly 3 (the source names n = 3;
that it is the only one is included); and for every n > 1, exactly one of n and n + 1 has 2 among
its prime divisors. The set of prime divisors is Nat.primeFactors.
-/

namespace OMA.S_mo_413105

theorem main :
    {n : ℕ | 1 < n ∧ n.primeFactors = {2} ∧ (n + 1).primeFactors = {3}} = {2, 8} ∧
    {n : ℕ | 1 < n ∧ n.primeFactors = {3} ∧ (n + 1).primeFactors = {2}} = {3} ∧
    ∀ n : ℕ, 1 < n → (2 ∈ n.primeFactors ↔ 2 ∉ (n + 1).primeFactors) := by
  sorry

end OMA.S_mo_413105
