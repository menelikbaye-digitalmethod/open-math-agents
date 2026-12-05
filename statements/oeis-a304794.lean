import Mathlib

/-!
# A304794: a(n) is the least possible difference between the greatest and the smallest prime in any partition of prime(n) into three primes p

Source: https://oeis.org/A304794
Credit: @myonlinecode1988

OEIS name: a(n) is the least possible difference between the greatest and the smallest
prime in any partition of prime(n) into three primes p + q + r, with p <= q <= r, n >= 4.
OFFSET 4.

The open claim, from the COMMENTS of the entry:
  For n >= 5 at least 2 different partitions of this kind are possible for the same prime.

Reading chosen: a partition of prime(n) into three primes is a triple (p, q, r) of primes
with p <= q <= r and p + q + r = prime(n) (as in the name and in the PARI and Mathematica
programs of the entry). The claim is that for every n >= 5 there are at least two such
triples. Here prime(n) is the OEIS n-th prime (prime(1) = 2), i.e. Nat.nth Nat.Prime (n - 1).
The other remarks in that comment (the share above 90 percent, the list of exceptions) are
observations about the computed terms, not a conjecture, and are not formalized.
-/

namespace OMA.S_oeis_a304794

/-- The partitions of `N` into three primes: triples `(p, q, r)` of primes with
`p ≤ q ≤ r` and `p + q + r = N`. -/
def threePrimePartitions (N : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.range (N + 1)) ×ˢ (Finset.range (N + 1)) ×ˢ (Finset.range (N + 1))).filter
    fun t => t.1.Prime ∧ t.2.1.Prime ∧ t.2.2.Prime ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧
      t.1 + t.2.1 + t.2.2 = N

/-- A304794 (offset 4): the least `r - p` over the partitions `p + q + r` of `prime(n)`
into three primes with `p ≤ q ≤ r`. Here `prime(n) = Nat.nth Nat.Prime (n - 1)`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf ((fun t : ℕ × ℕ × ℕ => t.2.2 - t.1) ''
    (threePrimePartitions (Nat.nth Nat.Prime (n - 1)) : Set (ℕ × ℕ × ℕ)))

/-- Comment of A304794: for `n ≥ 5`, `prime(n)` has at least two different partitions
into three primes. -/
theorem main :
    ∀ n : ℕ, 5 ≤ n → 2 ≤ (threePrimePartitions (Nat.nth Nat.Prime (n - 1))).card := by
  sorry

end OMA.S_oeis_a304794
