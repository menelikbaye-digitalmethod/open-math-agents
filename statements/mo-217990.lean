import Mathlib

namespace OMA.S_mo_217990

noncomputable def flux3 (x : ℝ) : ℝ := x * |x|
noncomputable def fluxThreeHalves (y : ℝ) : ℝ :=
  if 0 ≤ y then Real.sqrt y else -Real.sqrt (-y)

/-- Source: https://mathoverflow.net/questions/217990
For the conjugate exponents p=3 and q=3/2, the one-dimensional nonlinear
flux maps are mutual inverses: x ↦ |x|x and y ↦ sign(y)sqrt(|y|). This is
an algebraic part of p–q duality; Hodge duality and spectra are not proved. -/
theorem main :
    (∀ x, fluxThreeHalves (flux3 x) = x) ∧
    (∀ y, flux3 (fluxThreeHalves y) = y) := by
  sorry

end OMA.S_mo_217990