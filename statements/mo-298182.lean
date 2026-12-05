import Mathlib

/-!
# An explicit separation from the Gaussian integer lattice

Source: https://mathoverflow.net/questions/298182
Credit: @marcusbuffett

For an algebraic number a, take p to be its primitive integer minimal
polynomial. Its degree is the degree of a, and its Mahler measure is the
absolute multiplicative height raised to that degree. Thus the hypotheses
below follow from degree at most d and height at most H with H ≥ 1.
The bound applies to each Gaussian integer and hence to distance from
the lattice. With B = H^d, the lower bound is 1 / (B * (B + 2)^d).
-/

namespace OMA.S_mo_298182

open Polynomial

theorem main : ∀ (p : ℤ[X]) (a : ℂ) (d : ℕ) (H : ℝ),
    Irreducible (p.map (Int.castRingHom ℚ)) →
    (p.map (Int.castRingHom ℂ)).eval a = 0 →
    p.natDegree ≤ d → 1 ≤ H →
    (p.map (Int.castRingHom ℂ)).mahlerMeasure ≤ H ^ d →
    (∀ z : GaussianInt, a ≠ (z : ℂ)) →
    ∀ z : GaussianInt, (H ^ d * (H ^ d + 2) ^ d)⁻¹ ≤ ‖a - (z : ℂ)‖ := by
  sorry

end OMA.S_mo_298182
