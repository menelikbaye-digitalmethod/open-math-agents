import Mathlib

namespace OMA.S_mo_145331

open scoped InnerProductSpace

/-- The generator domain of a bilinear form `E` on a submodule `D` of a Hilbert space:
`u` belongs if there exists `f` in the Hilbert space representing the functional `E u ·`
on all of `D`. -/
def GeneratorDomain {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (D : Submodule ℝ H) (E : D →ₗ[ℝ] D →ₗ[ℝ] ℝ) : Set D :=
  {u | ∃ f : H, ∀ v : D, E u v = ⟪f, (v : H)⟫_ℝ}

/-- If a bilinear form `E u ·` is represented by an element `f` of the Hilbert space on a
positive cone `C` that spans the form domain `D` (every element of `D` is a difference of
two elements of `C`), then `u` lies in the generator domain and `f` represents `E u ·` on
all of `D`. -/
theorem main :
    ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      (D : Submodule ℝ H) (E : D →ₗ[ℝ] D →ₗ[ℝ] ℝ) (C : Set D),
      (∀ v : D, ∃ p q : D, p ∈ C ∧ q ∈ C ∧ v = p - q) →
      ∀ (u : D) (f : H),
        (∀ φ : D, φ ∈ C → E u φ = ⟪f, (φ : H)⟫_ℝ) →
        u ∈ GeneratorDomain D E ∧ ∀ v : D, E u v = ⟪f, (v : H)⟫_ℝ := by
  sorry

end OMA.S_mo_145331
