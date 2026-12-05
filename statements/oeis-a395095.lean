import Mathlib

/-!
# A395095: Indices of records in A295741(n) = min {d > 0 | primorial(n)/d + d is a prime}.

Source: https://oeis.org/A395095 (see also https://oeis.org/A295741)
Credit: @rantech-za

A395095 says: it is still only conjectured that A295741(n) > 0 for all n.
A295741(n) is the smallest divisor d of the n-th primorial prime(n)# (A002110,
the product of the first n primes, with prime(0)# = 1) such that
d + prime(n)#/d is prime. A295741 notes that it is unproven that a(n) always
exists, so the conjecture is that such a divisor d > 0 exists for every n >= 0
(A295741 has offset 0, and the record list A395095 starts at n = 0).
The quotient prime(n)#/d in the name of A395095 is an integer only when d
divides prime(n)#, as in the definition of A295741.

Here `Nat.nth Nat.Prime i` is the (i+1)-th prime, so the product over
`Finset.range n` is prime(n)#.
-/

namespace OMA.S_oeis_a395095

theorem main :
    ∀ n : ℕ, ∃ d : ℕ, 0 < d ∧ d ∣ ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i ∧
      (d + (∏ i ∈ Finset.range n, Nat.nth Nat.Prime i) / d).Prime := by
  sorry

end OMA.S_oeis_a395095
