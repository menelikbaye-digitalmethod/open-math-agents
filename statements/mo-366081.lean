import Mathlib

/-! Source: https://mathoverflow.net/questions/366081 -/

namespace OMA.S_mo_366081

open Polynomial

/-- Ordinary Legendre polynomial in the standard, unshifted coordinate. -/
noncomputable def legendre (n : ℕ) : ℝ[X] :=
  ((shiftedLegendre n).map (Int.castRingHom ℝ)).comp ((1 - X) * C (1 / 2))

/-- The standard Ferrers function of the first kind at nonnegative integral
degree n and order m, using the Condon–Shortley convention. -/
noncomputable def ferrers (m n : ℕ) (x : ℝ) : ℝ :=
  (-1 : ℝ)^m * (Real.sqrt (1 - x^2))^m * ((derivative^[m]) (legendre n)).eval x

/-- In the requested integral-order case the order exceeds the degree,
so the associated function and its integral both vanish. -/
theorem main :
    ∀ m n : ℕ, n < m →
      (∫ θ in (0 : ℝ)..(Real.pi / 2), (ferrers m n (Real.cos θ))^2) = 0 := by sorry

end OMA.S_mo_366081
