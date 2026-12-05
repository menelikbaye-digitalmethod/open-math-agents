import Mathlib

/-!
# Boundary coefficient for the averaged Weierstrass divisor

Irene Schwarz, *On the Kodaira dimension of the moduli space of hyperelliptic
curves with marked points*, Section 4, calculation of the coefficient
of the two-point rational tail in equation (4.18).
https://arxiv.org/abs/2002.03417

The three retention cases for a pair contribute multiplicities zero, one,
and three according to how many of its points survive the forgetful map.
Their combined count, normalized by the number of retained sets containing a
fixed point, gives the positive coefficient reported for this boundary class.
-/

namespace OMA.S_arxiv_2002_03417

theorem main : ∀ (g n : ℕ), 2 ≤ g → g ≤ n →
    (2 * ((n - 2).choose (g - 1) : ℚ) + 3 * ((n - 2).choose (g - 2) : ℚ)) /
      ((n - 1).choose (g - 1) : ℚ) = 2 + ((g : ℚ) - 1) / ((n : ℚ) - 1) := by
  sorry

end OMA.S_arxiv_2002_03417
