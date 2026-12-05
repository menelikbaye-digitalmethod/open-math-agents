import Mathlib


open scoped InnerProductSpace
/-!
# Geodesics and parallel transport for a left-invariant metric

MathOverflow 286677, answers 286976 and 286683.
https://mathoverflow.net/questions/286677

In left trivialization, a left-invariant connection is a bilinear product
b on the Lie algebra. A constant left-trivialized velocity x is geodesic
exactly when b x x vanishes. Parallel transport is given by left translations
along every curve exactly when b vanishes. For the Levi-Civita connection,
the first condition is equivalent to skew adjointness of each adjoint
operator, and the second is equivalent to an abelian Lie algebra.
The proof uses only bilinearity, so the bracket is an explicit bilinear map.
-/

namespace OMA.S_mo_286677

abbrev Bilinear (L : Type*) [NormedAddCommGroup L] [InnerProductSpace ℝ L] :=
  L →ₗ[ℝ] L →ₗ[ℝ] L

theorem main :
    ∀ (L : Type*) [NormedAddCommGroup L] [InnerProductSpace ℝ L]
      (br b : Bilinear L),
      (∀ x y z, ⟪b x y, z⟫_ℝ + ⟪y, b x z⟫_ℝ = 0) →
      (∀ x y, b x y - b y x = br x y) →
      (((∀ x, b x x = 0) ↔
          ∀ x y z, ⟪br x y, z⟫_ℝ + ⟪y, br x z⟫_ℝ = 0) ∧
        ((∀ x y, b x y = 0) ↔ ∀ x y, br x y = 0)) := by
  sorry

end OMA.S_mo_286677
