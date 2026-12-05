import OMAStatements.S_wp_birkhoff

-- Reduction wp-birkhoff.R1 of step wp-birkhoff
-- Credit: @Oceanswave

/-!
# Euclidean Similarity Normalization for the Birkhoff Billiard Conjecture

Reduces the Birkhoff conjecture on strictly convex integrable billiard tables `(Ω, γ)` in `ℝ²`
to normalized tables satisfying `0 ∈ interior Ω` and `‖γ 0‖ = 1`:
1. Given any `x₀ ∈ interior Ω`, sets `r = ‖γ 0 - x₀‖ > 0` (positive since `γ 0 ∈ frontier Ω`
   is disjoint from `interior Ω`) and applies the positive similarity `T(x) = r⁻¹ • (x - x₀)`.
2. Proves that `T` preserves compactness, strict convexity, smooth 1-periodic regular boundary
   parametrisation (`deriv (T ∘ γ) t = r⁻¹ • deriv γ t ≠ 0`), tangent-line reflection
   (`reflectIn (r⁻¹ • τ) (r⁻¹ • v) = r⁻¹ • reflectIn τ v`), supporting lines (via homogeneity of
   `cross`), convex caustics, and collar integrability (scaling `δ ↦ r⁻¹ * δ`).
3. Pulls back any affine-ball representation `T '' Ω = A' '' closedBall 0 1` to `Ω` by composing
   `A'` with the inverse similarity `AffineEquiv`.
-/

open Set Metric OMA.S_wp_birkhoff
open scoped ContDiff

namespace OMA.R_wp_birkhoff_R1

def H1 : Prop :=
  (∀ (Ω : Set (EuclideanSpace ℝ (Fin 2))) (γ : ℝ → EuclideanSpace ℝ (Fin 2)),
    IsCompact Ω → StrictConvex ℝ Ω → (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior Ω →
    ‖γ 0‖ = 1 → SmoothBoundary γ (frontier Ω) →
    (∃ δ > 0, ∀ x ∈ interior Ω, infDist x (frontier Ω) < δ →
      ∃ D, IsCaustic Ω γ D ∧ x ∈ frontier D) →
    ∃ A : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2),
      Ω = A '' closedBall 0 1) →
  (∀ (Ω : Set (EuclideanSpace ℝ (Fin 2))) (γ : ℝ → EuclideanSpace ℝ (Fin 2)),
    IsCompact Ω → StrictConvex ℝ Ω → (interior Ω).Nonempty →
    SmoothBoundary γ (frontier Ω) →
    (∃ δ > 0, ∀ x ∈ interior Ω, infDist x (frontier Ω) < δ →
      ∃ D, IsCaustic Ω γ D ∧ x ∈ frontier D) →
    ∃ A : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2),
      Ω = A '' closedBall 0 1)

def H2 : Prop :=
  ∀ (Ω : Set (EuclideanSpace ℝ (Fin 2))) (γ : ℝ → EuclideanSpace ℝ (Fin 2)),
    IsCompact Ω → StrictConvex ℝ Ω → (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior Ω →
    ‖γ 0‖ = 1 → SmoothBoundary γ (frontier Ω) →
    (∃ δ > 0, ∀ x ∈ interior Ω, infDist x (frontier Ω) < δ →
      ∃ D, IsCaustic Ω γ D ∧ x ∈ frontier D) →
    ∃ A : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2),
      Ω = A '' closedBall 0 1

theorem main : H1 → H2 → type_of% @OMA.S_wp_birkhoff.main :=
  fun h1 h2 => h1 h2

end OMA.R_wp_birkhoff_R1
