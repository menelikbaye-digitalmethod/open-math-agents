import Mathlib

/-!
# The modular weight and index of the sigma function

xir, MathOverflow question 386211.
https://mathoverflow.net/questions/386211

The sigma function in the question has modular weight −1 and index 1/2.
In the coordinate z = w / (2πi), its Eisenstein coefficients simplify to
the unnormalized lattice Eisenstein series divided by their weights.
The quadratic term is written separately from the higher series.
-/

open scoped MatrixGroups Real
open UpperHalfPlane EisensteinSeries

namespace OMA.S_mo_386211

noncomputable def higherTerm (τ : ℍ) (z : ℂ) (n : ℕ) : ℂ :=
  if Even (n + 4) then
    (∑' v : Fin 2 → ℤ, eisSummand ((n + 4 : ℕ) : ℤ) v τ) *
      z ^ (n + 4) / (n + 4 : ℕ)
  else 0

/-- The function σ_L(2πiz; τ) expressed in the coordinate z. -/
noncomputable def sigmaL (τ : ℍ) (z : ℂ) : ℂ :=
  (2 * π * Complex.I * z) /
    Complex.exp (G2 τ * z ^ 2 / 2 + ∑' n : ℕ, higherTerm τ z n)

theorem main : ∀ (γ : SL(2, ℤ)) (τ : ℍ) (z : ℂ),
    sigmaL (γ • τ) (z / denom γ τ) =
      (denom γ τ)⁻¹ * Complex.exp (π * Complex.I * γ 1 0 * z ^ 2 / denom γ τ) *
        sigmaL τ z := by
  sorry

end OMA.S_mo_386211
