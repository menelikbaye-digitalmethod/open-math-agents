import Mathlib

/-!
# A355706: indices `k` where `p(k)` is a twin prime

Source: https://oeis.org/A355706
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

A355706 lists the indices `k` of the partition function `p` where `p(k)` is a twin prime:
3, 4, 5, 6, 13, 186, 3542, 2335166. For instance `p(13) = 101` is prime and so is 103.

Conjecture (OEIS comment): the sum of the prime probabilities is diverging and there are no
obvious restrictions on primality; therefore, this sequence may be conjectured to be infinite.

Formalization notes:
* The partition number `p(k)` (A000041) is the number of elements of `Nat.Partition k`.
* `p(k)` is a twin prime when it is prime and `p(k) + 2` or `p(k) - 2` is prime.
-/

namespace OMA.S_oeis_a355706

/-- The number of partitions of `k` (A000041). -/
def partNum (k : ℕ) : ℕ :=
  Fintype.card (Nat.Partition k)

/-- Infinitely many `k` are such that `p(k)` is a twin prime. -/
theorem main :
    {k : ℕ | (partNum k).Prime ∧ ((partNum k + 2).Prime ∨ (partNum k - 2).Prime)}.Infinite := by
  sorry

end OMA.S_oeis_a355706
