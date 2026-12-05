import Mathlib

/-!
# A sufficient condition for being the boundary of one's convex hull?

Source: https://mathoverflow.net/questions/383820
Credit: @faddat

The question reads: Let `A ⊂ ℝ^n` be such that:
(1) every non-zero linear functional is maximized by a unique point of `A`;
(2) every point of `A` is a point where some linear functional achieves its maximum over `A`
(i.e., every point of `A` is an exposed point, though normally exposed points are only defined for
convex sets);
(3) the boundary of `A`'s convex hull is contained in the closure of `A`.
Does it follow that `A` is closed, and hence equal to the boundary of its convex hull?

Interpretation.  `ℝ^n` is modelled as `Fin n → ℝ` with its usual (product) topology and vector space
structure, and `n` is arbitrary, as in the question.  A linear functional is a linear map
`(Fin n → ℝ) →ₗ[ℝ] ℝ`.  Condition (1) says that for every non-zero functional `φ` there is exactly
one point `x ∈ A` with `φ y ≤ φ x` for all `y ∈ A`.  In condition (2) the functional is required to
be non-zero, as in (1) and as in the notion of an exposed point (the zero functional attains its
maximum at every point, which would make (2) empty).  Condition (3) is
`frontier (convexHull ℝ A) ⊆ closure A`.  The statement formalised is the first assertion asked
for, that `A` is closed (the clause after `hence` is presented by the asker as a consequence of it).
-/

namespace OMA.S_mo_383820

/-- If every non-zero functional has a unique maximiser on `A`, every point of `A` is such a
maximiser, and the boundary of the convex hull of `A` lies in the closure of `A`, then `A` is
closed. -/
theorem main : ∀ (n : ℕ) (A : Set (Fin n → ℝ)),
    (∀ φ : (Fin n → ℝ) →ₗ[ℝ] ℝ, φ ≠ 0 → ∃! x, x ∈ A ∧ ∀ y ∈ A, φ y ≤ φ x) →
    (∀ x ∈ A, ∃ φ : (Fin n → ℝ) →ₗ[ℝ] ℝ, φ ≠ 0 ∧ ∀ y ∈ A, φ y ≤ φ x) →
    frontier (convexHull ℝ A) ⊆ closure A →
    IsClosed A := by
  sorry

end OMA.S_mo_383820
