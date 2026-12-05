import Mathlib

namespace OMA.S_oeis_a003989

/-- OEIS A003989, the polygonal torus interpretation. Label the `m` face tracks cyclically.
One trip around the torus advances the face label by `n`, and each cycle of this permutation
gives one independent closed track. -/
theorem main : ∀ (m n : ℕ), 1 < m → 0 < n →
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (Equiv.addRight (n : ZMod m)))) =
      Nat.gcd m n := by
  sorry

end OMA.S_oeis_a003989
