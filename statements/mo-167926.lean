import Mathlib

open scoped TensorProduct
open KaehlerDifferential

namespace OMA.S_mo_167926

abbrev P₀ := MvPolynomial Bool ℚ

open MvPolynomial in
noncomputable def x₀ : P₀ := X false

open MvPolynomial in
noncomputable def y₀ : P₀ := X true

noncomputable def f₀ : P₀ := x₀ ^ 2 * y₀ ^ 2 + x₀ ^ 5 + y₀ ^ 5

noncomputable def g₀ : P₀ := 2 * x₀ * y₀ ^ 2 + 5 * x₀ ^ 4

noncomputable def h₀ : P₀ := 2 * x₀ ^ 2 * y₀ + 5 * y₀ ^ 4

noncomputable def J₀ : Ideal P₀ := Ideal.span {g₀, h₀, x₀ ^ 6, y₀ ^ 6}

noncomputable abbrev A₀ := P₀ ⧸ J₀

noncomputable def e₀ : A₀ := Ideal.Quotient.mk J₀ f₀

noncomputable abbrev B₀ := A₀ ⧸ Ideal.span {e₀}

abbrev K₂ := RatFunc (ZMod 2)

noncomputable def f₂ : Polynomial K₂ := Polynomial.X ^ 2 - Polynomial.C RatFunc.X

abbrev A₂ := Polynomial K₂

noncomputable abbrev B₂ := A₂ ⧸ Ideal.span {f₂}

/-- The differential test fails over the rationals. It also fails with a reduced source
over an imperfect field of positive characteristic. -/
theorem main : Algebra.FinitePresentation ℚ A₀ ∧ Algebra.FinitePresentation ℚ B₀ ∧
    Module.Flat ℤ ℚ ∧ Module.Flat ℚ A₀ ∧ Module.Flat ℚ B₀ ∧
    Function.Bijective (mapBaseChange ℚ A₀ B₀) ∧ ¬ Algebra.Etale A₀ B₀ ∧
    Algebra.FinitePresentation K₂ A₂ ∧ Algebra.FinitePresentation K₂ B₂ ∧
    Module.Flat K₂ A₂ ∧ Module.Flat K₂ B₂ ∧ IsReduced B₂ ∧
    Function.Bijective (mapBaseChange K₂ A₂ B₂) ∧ ¬ Algebra.Etale A₂ B₂ := by
  sorry

end OMA.S_mo_167926
