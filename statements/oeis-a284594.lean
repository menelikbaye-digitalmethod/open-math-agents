import Mathlib

/-!
# A284594: numbers whose square has a prime number of partitions

Source: https://oeis.org/A284594
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

A284594 lists the numbers `n` such that the number of partitions of `n^2` is prime:
2, 6, 29, 36, 2480, 14881. For instance `p(6^2) = 17977` is prime.

Conjecture (OEIS comment): the sum of the prime probabilities is diverging and there are no
obvious restrictions on primality; therefore, this sequence may be conjectured to be infinite.

Formalization notes:
* The partition number `p(k)` (A000041) is the number of elements of `Nat.Partition k`.
* The statement: infinitely many `n` have `p(n^2)` prime.
-/

namespace OMA.S_oeis_a284594

/-- The number of partitions of `k` (A000041). -/
def partNum (k : ℕ) : ℕ :=
  Fintype.card (Nat.Partition k)

/-- Infinitely many `n` have a prime number of partitions of `n^2`. -/
theorem main :
    {n : ℕ | (partNum (n ^ 2)).Prime}.Infinite := by
  sorry

end OMA.S_oeis_a284594
