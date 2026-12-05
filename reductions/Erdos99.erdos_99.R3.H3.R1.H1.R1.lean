import OMAReductions.R_Erdos99_erdos_99_R3_H3_R1

/-!
# Reduction Erdos99.erdos_99.R3.H3.R1.H1.R1: even vs odd configurations

The parent asks for a quantitative Fejes Tóth Voronoi lower bound at every
vertex of an arbitrary finite `1`-separated set. That family splits into
even-cardinality configurations (H1) and odd-cardinality configurations (H2).
-/

-- Credit: @josephabickel

open Set Metric EuclideanGeometry Filter MeasureTheory Real
open scoped InnerProductSpace Topology BigOperators ENNReal

namespace OMA.R_Erdos99_erdos_99_R3_H3_R1_H1_R1

def H1 : Prop :=
  ∀ A : Finset ℝ², Even A.card → (∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) →
    ∀ p ∈ A, Real.sqrt 3 / 2 +
      (1 / 12 : ℝ) * ∑ q ∈ (A.erase p).filter (fun q => dist p q < 2 / Real.sqrt 3),
        (dist p q - 1) ≤
      (volume (Metric.ball p (1 / Real.sqrt 3) ∩
        ⋂ q ∈ A.erase p, {x : ℝ² | dist x p < dist x q})).toReal


def H2 : Prop :=
  ∀ A : Finset ℝ², Odd A.card → (∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) →
    ∀ p ∈ A, Real.sqrt 3 / 2 +
      (1 / 12 : ℝ) * ∑ q ∈ (A.erase p).filter (fun q => dist p q < 2 / Real.sqrt 3),
        (dist p q - 1) ≤
      (volume (Metric.ball p (1 / Real.sqrt 3) ∩
        ⋂ q ∈ A.erase p, {x : ℝ² | dist x p < dist x q})).toReal


theorem main : H1 → H2 → OMA.R_Erdos99_erdos_99_R3_H3_R1.H1 := by
  intro heven hodd A
  rcases Nat.even_or_odd A.card with h | h
  · exact heven A h
  · exact hodd A h

end OMA.R_Erdos99_erdos_99_R3_H3_R1_H1_R1
