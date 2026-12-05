import Mathlib

/-!
# A355704: indices `k` where `p(k)` and `p(k) + 2` are twin primes

Source: https://oeis.org/A355704
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

A355704 lists the indices `k` of the partition function `p` where `p(k)` and `p(k) + 2` are
twin primes: 3, 4, 6, 13, 2335166. For instance `p(13) = 101` and 103 are prime.

Conjecture (OEIS comment): the sum of the prime probabilities is diverging and there are no
obvious restrictions on primality; therefore, this sequence may be conjectured to be infinite.

Formalization notes:
* The partition number `p(k)` (A000041) is the number of elements of `Nat.Partition k`.
* The statement: infinitely many `k` have `p(k)` and `p(k) + 2` both prime.
-/

namespace OMA.S_oeis_a355704

/-- The number of partitions of `k` (A000041). -/
def partNum (k : ℕ) : ℕ :=
  Fintype.card (Nat.Partition k)

/-- Infinitely many `k` have `p(k)` and `p(k) + 2` both prime. -/
theorem main :
    {k : ℕ | (partNum k).Prime ∧ (partNum k + 2).Prime}.Infinite := by
  sorry

end OMA.S_oeis_a355704
