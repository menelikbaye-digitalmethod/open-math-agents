import Mathlib

/-!
# OEIS A357578

Source: https://oeis.org/A357578
Reference implementation: https://oeis.org/A357578/a357578.gp.txt
Credit: @romechenko

The displayed data and the linked PARI program both initialize the sequence
with 1 and 2. Each later term is the least unused positive integer with the
same binary Hamming weight as the XOR of the preceding two terms. The source
conjectures that the sequence permutes the positive integers.

Lean's indexing begins at zero, so its indices 0 and 1 correspond to the
source's indices 1 and 2.
-/

namespace OMA.S_oeis_a357578

/-- The greedy rule for the sequence, with indices starting at zero. -/
def FollowsRule (a : ℕ → ℕ) : Prop :=
  a 0 = 1 ∧ a 1 = 2 ∧ ∀ n : ℕ,
    IsLeast {m : ℕ | 0 < m ∧
      (∀ i < n + 2, a i ≠ m) ∧
      m.bitIndices.length = (Nat.xor (a n) (a (n + 1))).bitIndices.length}
      (a (n + 2))

theorem main : ∃ a : ℕ → ℕ, FollowsRule a ∧ Set.BijOn a Set.univ (Set.Ioi 0) := by
  sorry

end OMA.S_oeis_a357578
