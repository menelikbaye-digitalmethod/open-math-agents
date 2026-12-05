import Mathlib

/-!
# A285087: numbers `n` such that the number of partitions of `n^2-1` is prime

Source: https://oeis.org/A285087
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

A285087 lists the numbers `n` such that the number of partitions of `n^2-1` is prime:
2, 13, 21, 46909. For instance `p(13^2-1) = 228204732751` is prime.

Conjecture (OEIS comment): the sum of the prime probabilities is diverging and there are no
obvious restrictions on primality; therefore, this sequence may be conjectured to be infinite.

Formalization notes:
* The partition number `p(k)` (A000041) is the number of elements of `Nat.Partition k`.
* The statement: infinitely many `n >= 1` have `p(n^2-1)` prime (`n >= 1` keeps the
  subtraction exact in the natural numbers).
-/

namespace OMA.S_oeis_a285087

/-- The number of partitions of `k` (A000041). -/
def partNum (k : ℕ) : ℕ :=
  Fintype.card (Nat.Partition k)

/-- Infinitely many `n ≥ 1` have a prime number of partitions of `n^2 - 1`. -/
theorem main :
    {n : ℕ | 1 ≤ n ∧ (partNum (n ^ 2 - 1)).Prime}.Infinite := by
  sorry

end OMA.S_oeis_a285087
