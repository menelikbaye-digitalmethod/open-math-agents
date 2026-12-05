import Mathlib

/-! # A sufficient condition for invariance of a state
Source: https://mathoverflow.net/questions/490105

For a unital complex C*-algebra, a tracial state that is the unique tracial
state is invariant under every star-algebra automorphism, hence under any
group of such automorphisms. No asymptotic abelianness assumption is needed.
We describe states as complex linear functionals positive on `star a * a`
and normalized at the unit. Positivity is expressed by a nonnegative real
part and a zero imaginary part.
-/
namespace OMA.S_mo_490105

def IsTracialState {A : Type*} [CStarAlgebra A] (ω : A →ₗ[ℂ] ℂ) : Prop :=
  ω 1 = 1 ∧
  (∀ a : A, 0 ≤ (ω (star a * a)).re ∧ (ω (star a * a)).im = 0) ∧
  (∀ a b : A, ω (a * b) = ω (b * a))

theorem main : ∀ (A : Type*) [CStarAlgebra A] (ω : A →ₗ[ℂ] ℂ),
    IsTracialState ω →
    (∀ τ : A →ₗ[ℂ] ℂ, IsTracialState τ → τ = ω) →
    ∀ (α : A ≃⋆ₐ[ℂ] A) (a : A), ω (α a) = ω a := by
  sorry
end OMA.S_mo_490105
