import Mathlib

/-!
# A379899: a(1) = 2. For n > 1, a(n) = smallest prime factor of c=a(n-1)+4 that is not in {a(1), ..., a(n-1)}; if all prime factors of c are in {a(1), ..., a(n-1)}, then we try the next value of c, which is c+4; and so on.

Source: https://oeis.org/A379899
Credit: @sobrien032

Definition (Robert C. Lyons, 2025; offset 1, OEIS %O 1,1). Start at a(1) = 2.
For each n > 1, scan a(n-1) + 4k for positive integers k in increasing order.
At the first candidate with a prime divisor outside {a(1), ..., a(n-1)},
choose its smallest such divisor. This takes two minima in order, first over k
and then over eligible prime divisors of the selected candidate.

The recursion stores the most recent term and the finite set of terms seen so
far. State 0 records a(1), and state n records the prefix through a(n+1).
The positive indices use state (n - 1). The value at 0 lies outside the
sequence's domain in the conjecture. Each minimum is expressed using the
infimum on naturals, which is the least member of a nonempty set. The default
value 0 for an empty set is unreachable in this recursion.

"Conjecture: this sequence is a permutation of the primes."
This means the sequence is a bijection from the positive natural numbers
onto the set of prime natural numbers.
-/

namespace OMA.S_oeis_a379899

/-- The prime divisors of the candidate that have not yet appeared. -/
def eligible (seen : Finset ℕ) (candidate : ℕ) : Set ℕ :=
  {p | p.Prime ∧ p ∣ candidate ∧ p ∉ seen}

/-- The first positive scan index with an eligible divisor. -/
noncomputable def scanIndex (previous : ℕ) (seen : Finset ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ (eligible seen (previous + 4 * k)).Nonempty}

/-- The latest term and the set of all terms through it, starting with a(1). -/
noncomputable def state : ℕ → ℕ × Finset ℕ
  | 0 => (2, {2})
  | n + 1 =>
    let prior := state n
    let k := scanIndex prior.1 prior.2
    let next := sInf (eligible prior.2 (prior.1 + 4 * k))
    (next, insert next prior.2)

/-- The n-th term for n ≥ 1. -/
noncomputable def a (n : ℕ) : ℕ := (state (n - 1)).1

/-- The sequence is a permutation of the primes. -/
theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {p : ℕ | p.Prime} := by
  sorry

end OMA.S_oeis_a379899
