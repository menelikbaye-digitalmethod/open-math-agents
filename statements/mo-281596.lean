import Mathlib

/-!
# Gauge to a diagonal limit with g(t) → 1 (Kronheimer)

Source: https://mathoverflow.net/questions/281596
Credit: Sudharsan Rajendiran

MathOverflow 281596 extracts from Kronheimer (Instantons and the geometry of the nilpotent variety,
J. Differential Geom. 32 (1990), p. 183) the following claim, asserted there without proof, and asks
for a proof: let `α : ℝ → Mat(n×n, ℂ)` be smooth and suppose there are `C, a > 0` and a diagonal
matrix `H` with `‖α(t) - H‖ < C e^{-a t}` for all real `t`. Then the equation
`g(t) α(t) g(t)⁻¹ - ġ(t) g(t)⁻¹ = H` has a solution with `g(t) ∈ GL(n, ℂ)` and `g(t) → 1` as
`t → ∞`. We state the claim as asserted.

Conventions: matrices are `Matrix (Fin n) (Fin n) ℂ` with the product topology. Smoothness of `α`
and differentiability of `g` are entrywise (`ContDiff ℝ (⊤ : ℕ∞)` for each entry, and `g'` is the
entrywise derivative of `g`). The decay bound is imposed entrywise; since all norms on the
finite-dimensional matrix space are equivalent, this is the same hypothesis up to changing `C`.
`g(t) ∈ GL(n, ℂ)` is `IsUnit (g t).det`, and `(g t)⁻¹` is the matrix inverse.
-/

namespace OMA.S_mo_281596

open Filter Topology

theorem main : ∀ (n : ℕ) (α : ℝ → Matrix (Fin n) (Fin n) ℂ) (H : Matrix (Fin n) (Fin n) ℂ)
    (C a : ℝ),
    (∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun t => α t i j)) → H.IsDiag → 0 < C → 0 < a →
    (∀ t : ℝ, ∀ i j, ‖α t i j - H i j‖ < C * Real.exp (-a * t)) →
    ∃ g g' : ℝ → Matrix (Fin n) (Fin n) ℂ,
      (∀ t : ℝ, ∀ i j, HasDerivAt (fun s => g s i j) (g' t i j) t) ∧
      (∀ t : ℝ, IsUnit (g t).det) ∧
      (∀ t : ℝ, g t * α t * (g t)⁻¹ - g' t * (g t)⁻¹ = H) ∧
      Tendsto g atTop (𝓝 1) := by
  sorry

end OMA.S_mo_281596
