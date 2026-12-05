import Mathlib

/-!
# Bound of solution of PDE with a distance function

Source: https://mathoverflow.net/questions/231663
Credit: @pankajarm

What is stated:
Let `n >= 1`, `K > 0`, and let `Ω ⊆ ℝ^n` be a bounded open set satisfying a uniform interior and
exterior ball condition of radius `r > 0` at every boundary point `y ∈ ∂Ω`. If `u : ℝ^n → ℝ` is
continuous on `closure Ω`, `C^2` on `Ω`, vanishes on `∂Ω`, and satisfies `Δ u = -K` on `Ω`, then
there exists a constant `α > 0` such that `u(x) ≥ α * dist(x, ∂Ω)` for every `x ∈ Ω`.

Reading choices:
- `ℝ^n` is modeled as `EuclideanSpace ℝ (Fin n)` with `0 < n`, the Laplacian is Mathlib's
  `Laplacian.laplacian`, and the distance to the boundary `∂Ω = frontier Ω` is
  `Metric.infDist x (frontier Ω)`.
- Smoothness of `∂Ω` from the posted answers is formulated as the standard uniform interior and
  exterior ball condition of radius `r > 0` (equivalent to a `C^{1,1}` boundary, and satisfied by
  every bounded smooth domain).
- As both posted answers explain, the linear boundary lower bound holds up to a positive constant
  `α > 0` depending on `Ω, K, n` (the unscaled bound `u(x) ≥ dist(x, ∂Ω)` fails for small `K > 0`).

Asks left out:
- The soft sub-question asking whether this follows from a Schauder estimate.

How it is settled:
Proved via the interior-ball barrier comparison from Answer 1 together with the elliptic minimum
principle on bounded open sets.
-/

namespace OMA.S_mo_231663

theorem main :
    ∀ (n : ℕ) (_ : 0 < n) (Ω : Set (EuclideanSpace ℝ (Fin n))) (K r : ℝ),
      0 < K →
      0 < r →
      IsOpen Ω →
      Bornology.IsBounded Ω →
      (∀ y ∈ frontier Ω,
        (∃ z : EuclideanSpace ℝ (Fin n), dist z y = r ∧ Metric.ball z r ⊆ Ω) ∧
        (∃ z' : EuclideanSpace ℝ (Fin n), dist z' y = r ∧ Metric.ball z' r ⊆ Ωᶜ)) →
      ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ),
        ContinuousOn u (closure Ω) →
        ContDiffOn ℝ 2 u Ω →
        (∀ x ∈ frontier Ω, u x = 0) →
        (∀ x ∈ Ω, Laplacian.laplacian u x = -K) →
        ∃ α : ℝ, 0 < α ∧ ∀ x ∈ Ω, α * Metric.infDist x (frontier Ω) ≤ u x := by
  sorry

end OMA.S_mo_231663
