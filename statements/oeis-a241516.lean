import Mathlib

/-!
# A241516: least primitive root `g < prime(n)` modulo `prime(n)` that is a partition number

Source: https://oeis.org/A241516
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

A241516(n) (offset 1) is the least positive primitive root `g < prime(n)` modulo `prime(n)`
which is also a partition number (A000041: 1, 1, 2, 3, 5, 7, 11, 15, 22, ...), or 0 if such a
number `g` does not exist: 1, 2, 2, 3, 2, 2, 3, 2, 5, 2, 3, 2, 7, ... For instance `a(4) = 3`
since 3 is a primitive root modulo 7, but neither 1 nor 2 is.

Conjecture (OEIS comment, from a conjecture of Zhi-Wei Sun in A241504): `a(n)` should be
always positive, that is, every prime `p` has a primitive root `g < p` that is a partition
number.

Formalization notes:
* The partition number of `k` is the number of elements of `Nat.Partition k`.
* `g` is a primitive root modulo the prime `p` when its multiplicative order in `ZMod p` is
  `p - 1` (for `p = 2` this holds for `g = 1`, matching `a(1) = 1`).
-/

namespace OMA.S_oeis_a241516

/-- The number of partitions of `k` (A000041). -/
def partNum (k : ℕ) : ℕ :=
  Fintype.card (Nat.Partition k)

/-- Every prime `p` has a primitive root `g < p` that is a partition number. -/
theorem main :
    ∀ p : ℕ, p.Prime → ∃ k : ℕ, partNum k < p ∧ orderOf ((partNum k : ℕ) : ZMod p) = p - 1 := by
  sorry

end OMA.S_oeis_a241516
