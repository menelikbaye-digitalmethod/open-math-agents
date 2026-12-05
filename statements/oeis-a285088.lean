import Mathlib

/-!
# A285088: numbers `n` such that the number of partitions of `n(n+1)/2` is prime

Source: https://oeis.org/A285088
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

A285088 lists the numbers `n` such that the number of partitions of the triangular number
`n(n+1)/2` is prime: 2, 3, 8, 3947, 43968, 61681. For instance `p(8*9/2) = 17977` is prime.

Conjecture (OEIS comment): the sum of the prime probabilities is diverging and there are no
obvious restrictions on primality; therefore, this sequence may be conjectured to be infinite.

Formalization notes:
* The partition number `p(k)` (A000041) is the number of elements of `Nat.Partition k`.
* The statement: infinitely many `n` have `p(n(n+1)/2)` prime (`n(n+1)` is even, so the
  division is exact).
-/

namespace OMA.S_oeis_a285088

/-- The number of partitions of `k` (A000041). -/
def partNum (k : ℕ) : ℕ :=
  Fintype.card (Nat.Partition k)

/-- Infinitely many `n` have a prime number of partitions of `n(n+1)/2`. -/
theorem main :
    {n : ℕ | (partNum (n * (n + 1) / 2)).Prime}.Infinite := by
  sorry

end OMA.S_oeis_a285088
