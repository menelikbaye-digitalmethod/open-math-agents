import Mathlib

/-!
# A355705: indices `k` where `p(k)` and `p(k) - 2` are twin primes

Source: https://oeis.org/A355705
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

A355705 lists the indices `k` of the partition function `p` where `p(k)` and `p(k) - 2` are
twin primes: 4, 5, 186, 3542. For instance `p(4) = 5` and 3 are prime.

Conjecture (OEIS comment): the sum of the prime probabilities is diverging and there are no
obvious restrictions on primality; therefore, this sequence may be conjectured to be infinite.

Formalization notes:
* The partition number `p(k)` (A000041) is the number of elements of `Nat.Partition k`.
* The statement: infinitely many `k` have `p(k)` and `p(k) - 2` both prime (a prime `p(k)`
  is at least 2, so the subtraction is exact).
-/

namespace OMA.S_oeis_a355705

/-- The number of partitions of `k` (A000041). -/
def partNum (k : ℕ) : ℕ :=
  Fintype.card (Nat.Partition k)

/-- Infinitely many `k` have `p(k)` and `p(k) - 2` both prime. -/
theorem main :
    {k : ℕ | (partNum k).Prime ∧ (partNum k - 2).Prime}.Infinite := by
  sorry

end OMA.S_oeis_a355705
