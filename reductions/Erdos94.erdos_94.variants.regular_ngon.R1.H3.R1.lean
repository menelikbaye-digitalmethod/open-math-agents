import OMAReductions.R_Erdos94_erdos_94_variants_regular_ngon_R1
import Mathlib

namespace OMA.R_Erdos94_erdos_94_variants_regular_ngon_R1_H3_R1

open Finset Filter EuclideanGeometry
open scoped Classical BigOperators EuclideanGeometry

/-- The regular benchmark holds if at least half of the vertices form
a sufficiently large regular polygon, up to an affine similarity. -/
def H1 : Prop :=
  ∀ (n : ℕ) (P : Finset ℝ²), P.card = n → ConvexIndep (P : Set ℝ²) →
    (∃ u ∈ distanceSet P, n < distanceMultiplicity P u) →
    (∃ (q : ℕ) (f : ℝ² →ᵃ[ℝ] ℝ²) (c : ℝ), 1048576 ≤ q ∧
      0 < c ∧ (∀ x y, dist (f x) (f y) = c*dist x y) ∧
      (Erdos94.regularNGon q).image f ⊆ P ∧ P.card ≤ 2*q) →
    ∑ u ∈ distanceSet P, (distanceMultiplicity P u : ℝ)^2 ≤
      (if n % 2 = 1 then (n : ℝ)^2*((n : ℝ)-1)/2
        else (n : ℝ)^3/2-3*(n : ℝ)^2/4)

/-- The complementary case has no regular core covering half of the vertices. -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ P : Finset ℝ², P.card = n → ConvexIndep (P : Set ℝ²) →
    (∃ u ∈ distanceSet P, n < distanceMultiplicity P u) →
    (¬ (∃ (q : ℕ) (f : ℝ² →ᵃ[ℝ] ℝ²) (c : ℝ), 1048576 ≤ q ∧
      0 < c ∧ (∀ x y, dist (f x) (f y) = c*dist x y) ∧
      (Erdos94.regularNGon q).image f ⊆ P ∧ P.card ≤ 2*q)) →
    ∑ u ∈ distanceSet P, (distanceMultiplicity P u : ℝ)^2 ≤
      (if n % 2 = 1 then (n : ℝ)^2*((n : ℝ)-1)/2
        else (n : ℝ)^3/2-3*(n : ℝ)^2/4)

theorem main : H1 → H2 → OMA.R_Erdos94_erdos_94_variants_regular_ngon_R1.H3 := by
  intro regular complementary
  refine complementary.mono ?_
  intro n hn P hP convex heavy
  by_cases core : ∃ (q : ℕ) (f : ℝ² →ᵃ[ℝ] ℝ²) (c : ℝ), 1048576 ≤ q ∧
      0 < c ∧ (∀ x y, dist (f x) (f y) = c*dist x y) ∧
      (Erdos94.regularNGon q).image f ⊆ P ∧ P.card ≤ 2*q
  · exact regular n P hP convex heavy core
  · exact hn P hP convex heavy core

end OMA.R_Erdos94_erdos_94_variants_regular_ngon_R1_H3_R1
