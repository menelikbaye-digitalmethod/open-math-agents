import OMAReductions.R_wp_sphere_packing_R1

-- Reduction wp-sphere-packing.R1.H3.R1 of step wp-sphere-packing.R1.H3
-- Credit: @eskrishnaram-ai

namespace OMA.R_wp_sphere_packing_R1_H3_R1

open MeasureTheory OMA.S_wp_sphere_packing

/-- For each positive error, there is a cube side length for which the volume of
the unit balls of any finite packing with centers in that cube has the stated bound.
The balls are counted at their full volume, including the parts outside the cube. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ L : ℝ, 0 < L ∧
    ∀ F : Finset (EuclideanSpace ℝ (Fin 6)), IsSpherePacking 6 (↑F : Set _) →
      (∀ x ∈ F, ∀ i : Fin 6, x i ∈ Set.Icc (0 : ℝ) L) →
      (F.card : ℝ) * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 6)) 1)).toReal ≤
        (Real.pi ^ 3 / (48 * Real.sqrt 3) + ε) * L ^ 6

/-- A uniform count bound for a cube of one fixed side length gives an upper
density bound in expanding Euclidean balls. -/
def H2 : Prop :=
  ∀ L D : ℝ, 0 < L → 0 ≤ D →
    (∀ F : Finset (EuclideanSpace ℝ (Fin 6)), IsSpherePacking 6 (↑F : Set _) →
      (∀ x ∈ F, ∀ i : Fin 6, x i ∈ Set.Icc (0 : ℝ) L) →
      (F.card : ℝ) * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 6)) 1)).toReal ≤ D * L ^ 6) →
    ∀ C : Set (EuclideanSpace ℝ (Fin 6)), IsSpherePacking 6 C → upperDensity 6 C ≤ D

theorem main : H1 → H2 → OMA.R_wp_sphere_packing_R1.H3 := by
  intro hfinite htransfer C hC
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨L, hL, hcount⟩ := hfinite ε hε
  exact htransfer L _ hL (by positivity) hcount C hC

end OMA.R_wp_sphere_packing_R1_H3_R1
