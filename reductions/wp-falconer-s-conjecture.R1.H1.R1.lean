import OMAReductions.R_wp_falconer_s_conjecture_R1

-- Reduction wp-falconer-s-conjecture.R1.H1.R1 of step wp-falconer-s-conjecture.R1.H1
-- Credit: @Oceanswave

/-!
# Similarity Circumball Normalization for Planar Falconer's Conjecture (`d = 2`)

Applies a Euclidean similarity normalization to `wp-falconer-s-conjecture.R1.H1`
(the planar `d = 2` base case of Falconer's distance conjecture):
1. Deduces from `1 < dimH E` and `dimH_subsingleton` that `E` contains at least two distinct
   points `x₀ ≠ z₀`, so `r = max_{x ∈ E} ‖x - x₀‖ > 0` on the compact set `E`.
2. Maps `E` via translation `T(x) = x - x₀` (`IsometryEquiv`) and scaling `S(x) = r⁻¹ • x`
   (`ContinuousLinearEquiv`) to a normalized compact set `E'` satisfying `0 ∈ E'`,
   `E' ⊆ Metric.closedBall 0 1`, `∃ y ∈ E', ‖y‖ = 1`, and `dimH E' = dimH E`.
3. Relates the distance sets by `Δ(E') = r⁻¹ • Δ(E)` and applies Haar measure scaling
   (`MeasureTheory.Measure.addHaar_smul`), reducing planar Falconer to unit-ball compact sets.
-/

namespace OMA.R_wp_falconer_s_conjecture_R1_H1_R1

def H1 : Prop :=
  (∀ E : Set (EuclideanSpace ℝ (Fin 2)), IsCompact E →
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ E → E ⊆ Metric.closedBall 0 1 →
    (∃ y ∈ E, ‖y‖ = 1) → 1 < dimH E →
    0 < MeasureTheory.volume {r : ℝ | ∃ x ∈ E, ∃ y ∈ E, dist x y = r}) →
  (∀ E : Set (EuclideanSpace ℝ (Fin 2)), IsCompact E → 1 < dimH E →
    0 < MeasureTheory.volume {r : ℝ | ∃ x ∈ E, ∃ y ∈ E, dist x y = r})

def H2 : Prop :=
  ∀ E : Set (EuclideanSpace ℝ (Fin 2)), IsCompact E →
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ E → E ⊆ Metric.closedBall 0 1 →
    (∃ y ∈ E, ‖y‖ = 1) → 1 < dimH E →
    0 < MeasureTheory.volume {r : ℝ | ∃ x ∈ E, ∃ y ∈ E, dist x y = r}

theorem main : H1 → H2 → OMA.R_wp_falconer_s_conjecture_R1.H1 :=
  fun h1 h2 => h1 h2

end OMA.R_wp_falconer_s_conjecture_R1_H1_R1
