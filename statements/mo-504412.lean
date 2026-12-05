import Mathlib

open MeasureTheory

namespace OMA.S_mo_504412

/-- MathOverflow 504412. On `ℝⁿ` consider `-Δu + α u + β (x · ∇u) = 0` with `α, β > 0`.
The question asks whether there is a nonzero solution in `H¹(ℝⁿ)` (or in another function
space) for some `0 < α < β`.

Answer: no. For every `n` and all `α > 0`, `β > 0` (in particular for all `0 < α < β`), a
twice continuously differentiable solution `u` lying in `L²(ℝⁿ)` (so in particular any solution
in `H¹(ℝⁿ)`; weak `H¹` solutions are smooth by interior elliptic regularity) is identically zero.
Here `Laplacian.laplacian u` is Mathlib's Laplacian `Δu` on `EuclideanSpace ℝ (Fin n)` and
`x · ∇u(x)` is the directional derivative `fderiv ℝ u x x`. -/
theorem main :
    ∀ (n : ℕ) (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) (u : EuclideanSpace ℝ (Fin n) → ℝ) (hu : ContDiff ℝ 2 u) (hL2 : MemLp u 2) (hpde : ∀ x, -(Laplacian.laplacian u x) + α * u x + β * fderiv ℝ u x x = 0),
     
    u = 0 := by
  sorry

end OMA.S_mo_504412
