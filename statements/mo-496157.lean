import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.FieldTheory.Galois.Basic

/-!
# An observation regarding cubic norm forms

Source: https://mathoverflow.net/questions/496157
Credit: @koganei

A Galois extension of degree three has cyclic Galois group. An integral
linear automorphism of the three coordinates represents an element of GL₃(ℤ).
Equality at every integral triple is equivalent to equality of the forms.
-/

namespace OMA.S_mo_496157

open scoped NumberField

/-- The two-parameter family of integral ternary cubic forms from the question. -/
def cubic (a b : ℤ) (x : Fin 3 → ℤ) : ℤ :=
  let u := x 0
  let s := x 1
  let t := x 2
  let c := a ^ 2 - a * b + b ^ 2
  (-(u ^ 3)) + 3 * c * (s ^ 2 - s * t + t ^ 2) * u +
    c * ((2 * a - b) * s ^ 3 - 3 * (a + b) * s ^ 2 * t +
      3 * (2 * b - a) * s * t ^ 2 + (2 * a - b) * t ^ 3)

/-- Field norm of the algebraic integer having coordinates x in the given basis. -/
noncomputable def normForm {K : Type*} [Field K] [NumberField K]
    (basis : Module.Basis (Fin 3) ℤ (𝓞 K)) (x : Fin 3 → ℤ) : ℚ :=
  Algebra.norm ℚ ((basis.equivFun.symm x : 𝓞 K) : K)

theorem main : ∀ (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K],
    Module.finrank ℚ K = 3 → ∀ basis : Module.Basis (Fin 3) ℤ (𝓞 K),
    basis 0 = 1 → ∃ a b : ℤ, ∃ T : (Fin 3 → ℤ) ≃ₗ[ℤ] (Fin 3 → ℤ),
      ∀ x, normForm basis x = (cubic a b (T x) : ℚ) := by
  sorry

end OMA.S_mo_496157
