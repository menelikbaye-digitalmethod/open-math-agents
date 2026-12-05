import Mathlib

/-!
# A355956: indices `k` such that `p(k)` is a member of a cousin prime pair

Source: https://oeis.org/A355956
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

A355956 lists the indices `k` of the partition function `p` such that `p(k)` is a member of a
cousin prime pair: 3, 5, 6, 13, 36, 157, 302, 546, 2502, 2732, 19439060. For instance
`p(5) = 7` and 11 are cousin primes, and `p(13) = 101` and 97 are cousin primes.

Conjecture (OEIS comment): the sum of the prime probabilities is diverging and there are no
obvious restrictions on primality; therefore, this sequence may be conjectured to be infinite.

Formalization notes:
* The partition number `p(k)` (A000041) is the number of elements of `Nat.Partition k`.
* `p(k)` is a member of a cousin prime pair when it is prime and `p(k) + 4` or `p(k) - 4`
  is prime.
-/

namespace OMA.S_oeis_a355956

/-- The number of partitions of `k` (A000041). -/
def partNum (k : ℕ) : ℕ :=
  Fintype.card (Nat.Partition k)

/-- Infinitely many `k` are such that `p(k)` belongs to a cousin prime pair. -/
theorem main :
    {k : ℕ | (partNum k).Prime ∧ ((partNum k + 4).Prime ∨ (partNum k - 4).Prime)}.Infinite := by
  sorry

end OMA.S_oeis_a355956
