import Mathlib

/-!
# Infinitely many primes giving prime order for the curve y² = x³ + 7

Source: https://oeis.org/A399358
Conjecture: Sajid Khan Hussain

The filter counts affine points through their representatives
0 through p - 1. The extra point is the point at infinity.
The singular reduction at 7 is excluded, as in the source.
-/

namespace OMA.S_oeis_a399358

def pointCount (p : ℕ) : ℕ :=
  ((Finset.range p ×ˢ Finset.range p).filter fun xy =>
    xy.2 ^ 2 % p = (xy.1 ^ 3 + 7) % p).card + 1

theorem main : {p : ℕ | p.Prime ∧ 3 < p ∧ p ≠ 7 ∧ (pointCount p).Prime}.Infinite := by
  sorry

end OMA.S_oeis_a399358
