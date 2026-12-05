import Mathlib

/-!
# An abstract conjecture implying the Crouzeix conjecture

Source: https://arxiv.org/abs/2011.10422
(An abstract approach to the Crouzeix conjecture)
Credit: @faddat

From the abstract. Let A be a uniform algebra, theta : A -> M_n(C) be a continuous
homomorphism and alpha : A -> A be an antilinear contraction such that
  || theta(f) + theta(alpha(f))^* || <= 2 ||f||   for all f in A.
We show that ||theta|| <= 1 + sqrt 2. We conjecture that, if further alpha(1) = 1, then
we may conclude that ||theta|| <= 2.

Definitions. A uniform algebra is a closed subalgebra of C(X), the continuous complex
functions on a compact Hausdorff space X with the supremum norm, that contains the
constants and separates the points of X. A homomorphism is a unital algebra homomorphism.
M_n(C) carries the operator norm of matrices acting on the Euclidean space C^n, and ^*
is the conjugate transpose. An antilinear contraction is an additive map with
alpha(c f) = conj(c) alpha(f) and ||alpha(f)|| <= ||f||.
-/

namespace OMA.S_arxiv_2011_10422

/-- The operator norm of a complex matrix acting on Euclidean space. -/
noncomputable def opNorm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) M‖

/-- The conjecture. -/
theorem main : ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (A : Subalgebra ℂ C(X, ℂ)) (n : ℕ) (θ : A →ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ) (α : A → A),
    IsClosed (A : Set C(X, ℂ)) →
    (∀ x y : X, x ≠ y → ∃ f : A, (f : C(X, ℂ)) x ≠ (f : C(X, ℂ)) y) →
    (∃ C : ℝ, ∀ f : A, opNorm (θ f) ≤ C * ‖(f : C(X, ℂ))‖) →
    (∀ f g : A, α (f + g) = α f + α g) →
    (∀ (c : ℂ) (f : A), α (c • f) = (starRingEnd ℂ c) • α f) →
    (∀ f : A, ‖((α f : A) : C(X, ℂ))‖ ≤ ‖(f : C(X, ℂ))‖) →
    (∀ f : A, opNorm (θ f + (θ (α f)).conjTranspose) ≤ 2 * ‖(f : C(X, ℂ))‖) →
    α 1 = 1 →
    ∀ f : A, opNorm (θ f) ≤ 2 * ‖(f : C(X, ℂ))‖ := by
  sorry

end OMA.S_arxiv_2011_10422
