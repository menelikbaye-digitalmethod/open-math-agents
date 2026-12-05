import Mathlib

/-!
# A285086: numbers `n` such that the number of partitions of `n^2+1` is prime

Source: https://oeis.org/A285086
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

A285086 lists the numbers `n` such that the number of partitions of `n^2+1` is prime:
1, 2, 3914. For instance `p(2^2+1) = 7` is prime.

Conjecture (OEIS comment): the sum of the prime probabilities is diverging and there are no
obvious restrictions on primality; therefore, this sequence may be conjectured to be infinite.

Formalization notes:
* The partition number `p(k)` (A000041) is the number of elements of `Nat.Partition k`.
* The statement: infinitely many `n` have `p(n^2+1)` prime.
-/

namespace OMA.S_oeis_a285086

/-- The number of partitions of `k` (A000041). -/
def partNum (k : ℕ) : ℕ :=
  Fintype.card (Nat.Partition k)

/-- Infinitely many `n` have a prime number of partitions of `n^2 + 1`. -/
theorem main :
    {n : ℕ | (partNum (n ^ 2 + 1)).Prime}.Infinite := by
  sorry

end OMA.S_oeis_a285086
