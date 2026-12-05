import Mathlib

/-!
# A convex minorant from the Hessian at one point

Source: πr8, MathOverflow 438057, question 2,
https://mathoverflow.net/questions/438057 . In the source's normalization
`V 0 = 0`, the gradient at zero vanishes and the Hessian is 1-Lipschitz.
Write `A` for the positive square root of the positive definite Hessian at
zero, and choose `c` to be the cube of its smallest singular value. Then
`‖A y‖² = yᵀ H y`. We use only the basic cubic Taylor estimate explicitly
given in the question, so the guarantee also applies to nonsmooth convex
functions satisfying that estimate. Arbitrary dimensions are allowed.

The formula below uses the whole quadratic form, agrees with it to second
order at the origin (including the Taylor factor 1/2), and is globally convex.
This answers the request for an explicit convex minorant, not the separate
questions about a minimal extension or a pointwise optimal bound. Related:
Doikov and Nesterov, arXiv:2006.08518, Lemma 1 and (10); their optimized
second-order lower model is not globally convex in the evaluation point.
-/

namespace OMA.S_mo_438057

noncomputable def profile (c r : ℝ) : ℝ := c * r ^ 2 / (2 * (c + 2 * r))

theorem main : ∀ (n : ℕ) (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (c : ℝ) (V : EuclideanSpace ℝ (Fin n) → ℝ), 0 < c →
    (∀ y, c * ‖y‖ ^ 3 ≤ ‖A y‖ ^ 3) → V 0 = 0 → ConvexOn ℝ Set.univ V →
    (∀ y, ‖A y‖ ^ 2 / 2 - ‖y‖ ^ 3 / 6 ≤ V y) →
    ConvexOn ℝ Set.univ (fun y => profile c ‖A y‖) ∧
      ∀ y, profile c ‖A y‖ ≤ V y := by
  sorry

end OMA.S_mo_438057
