import Mathlib

/-!
# Simultaneous Lagrangians in a hyperkähler manifold

MathOverflow question 289913 asks whether the three Kähler forms can vanish
on both the tangent and normal spaces of a submanifold.
https://mathoverflow.net/questions/289913

At a point of the submanifold, the ambient metric is a real inner product,
the normal space is the orthogonal complement of the tangent space, and
the complex structures are orthogonal and satisfy the quaternion relations.
The simultaneous vanishing conditions force the ambient tangent space to
be zero, so no such submanifold exists in positive ambient dimension.
-/

namespace OMA.S_mo_289913

open InnerProductSpace

def IsotropicOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : E ≃ₗᵢ[ℝ] E) (W : Submodule ℝ E) : Prop :=
  ∀ x ∈ W, ∀ y ∈ W, ⟪A x, y⟫_ℝ = 0

theorem main :
    ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] (I J K : E ≃ₗᵢ[ℝ] E),
      (∀ x, I (I x) = -x) → (∀ x, J (J x) = -x) →
      (∀ x, K (K x) = -x) → (∀ x, I (J x) = K x) →
      ∀ T : Submodule ℝ E,
        (IsotropicOn I T ∧ IsotropicOn J T ∧ IsotropicOn K T) →
        (IsotropicOn I Tᗮ ∧ IsotropicOn J Tᗮ ∧ IsotropicOn K Tᗮ) →
        Subsingleton E := by
  sorry

end OMA.S_mo_289913
