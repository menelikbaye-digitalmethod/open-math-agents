import Mathlib
namespace OMA.S_mo_220076
/-- Title: ricci flow on surfaces.
Source: https://mathoverflow.net/questions/220076.
The large-time step, uniformly in the spatial point: the curvature coefficient
is at most `r/2`, and hence the evolution equation implies the requested
inequality. Here `q`, `h`, `d`, and `l` stand for the squared gradient norm,
squared Hessian norm, time derivative, and Laplacian, respectively. -/
theorem main :
    ∀ (X : Type) (r C : ℝ) (R : ℝ → X → ℝ),
      r < 0 → 0 ≤ C →
      (∀ t : ℝ, 0 ≤ t → ∀ x, |R t x - r| ≤ C * Real.exp (r * t)) →
      ∃ T : ℝ, 0 ≤ T ∧ ∀ t : ℝ, T ≤ t → ∀ x,
        4 * R t x - 3 * r ≤ r / 2 ∧
        ∀ q h d l : ℝ, 0 ≤ q → 0 ≤ h →
          d = l - 2 * h + (4 * R t x - 3 * r) * q →
          d ≤ l + (r / 2) * q := by
  sorry
end OMA.S_mo_220076
