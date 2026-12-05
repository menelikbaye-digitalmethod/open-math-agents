import Mathlib

/-!
# MathOverflow 165744: Convex functions with non-singular hessian measure are continuously differentiable?

Source: https://mathoverflow.net/questions/165744
Credit: @YevhenDiachenko0

A convex function `f : Ω → ℝ` on a convex `Ω ⊆ ℝⁿ` has a distributional Hessian
`μ_ij = D_i D_j f` which is a Radon measure, `μ_ij = μ_ij^a + μ_ij^s` (absolutely continuous
plus singular part). The question: if the singular part vanishes, does `Df` admit a continuous
representative, so that `f` is `C¹`?

Conventions. `Ω` is an open convex subset of `EuclideanSpace ℝ (Fin n)` (`n` arbitrary; the post
calls `n = 1` trivial and asks about `n > 1`). "The singular part vanishes" is stated as: for
all `i, j` the distribution `D_i D_j f` is a locally integrable function `h` on `Ω`, that is
`∫_Ω f ∂_j ∂_i φ = ∫_Ω h φ` for every smooth compactly supported test function `φ` with support
in `Ω` (integrals with respect to Lebesgue measure). The conclusion is that `f` is `C¹` on `Ω`
(for convex `f` this is the same as `Df` having a continuous representative).
-/

namespace OMA.S_mo_165744

open MeasureTheory

/-- The `i`-th standard basis vector of `ℝⁿ`. -/
noncomputable def e {n : ℕ} (i : Fin n) : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single i (1 : ℝ)

/-- The second partial derivative `∂_j ∂_i φ`. -/
noncomputable def d2 {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ) (i j : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  fderiv ℝ (fun y => fderiv ℝ φ y (e i)) x (e j)

theorem main : ∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → ℝ),
    IsOpen Ω → Convex ℝ Ω → ConvexOn ℝ Ω f →
    (∀ i j : Fin n, ∃ h : EuclideanSpace ℝ (Fin n) → ℝ, LocallyIntegrableOn h Ω ∧
      ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ →
        HasCompactSupport φ → tsupport φ ⊆ Ω →
        ∫ x in Ω, f x * d2 φ i j x = ∫ x in Ω, h x * φ x) →
    ContDiffOn ℝ 1 f Ω := by
  sorry

end OMA.S_mo_165744
