import Mathlib
/-!
# Countable requirements for the boundary of a convex set to be smooth
Source: https://mathoverflow.net/questions/500121
Credit: @Aryan-Poonacha
Is there a way to consider a countable set of directions $\theta$ such that this local smoothness extends to all exposed points or, better yet, to all of $\partial H$?
No, already for exposed points in dimension three. I read the question
and its displayed comments on 2026-11-29 UTC; there was no accepted
answer. Jorge I. González C. and Theleb discussed the planar case
(2025-09-10 to 2025-09-11). The three-dimensional counterexample and
proof are this submission's own. I state the countable-direction
implication formulated in the question. Its failure at an exposed point
also prevents the proposed implication for the entire boundary. The
later request for other possible regularity is omitted.

The countable directions are fixed so their probability-one events can be intersected.
The proposed implication is samplewise. Opposite unit normals at a point define the same plane.
-/
namespace OMA.S_mo_500121

open scoped BigOperators

variable {d : ℕ}

def directionalFace (K : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x ∈ K | ∀ y ∈ K, (∑ i, u i * y i) ≤ ∑ i, u i * x i}

def uniqueSupportingPlane (K : Set (EuclideanSpace ℝ (Fin d)))
    (x u : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 → x ∈ directionalFace K v →
    v = u ∨ v = -u

theorem main : ¬ (∀ d : ℕ, ∃ D : Set (EuclideanSpace ℝ (Fin d)),
    D.Countable ∧ (∀ u ∈ D, ‖u‖ = 1) ∧
    ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → Convex ℝ K →
      (∀ u ∈ D, ∃ x, directionalFace K u = {x} ∧ uniqueSupportingPlane K x u) →
      ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 →
        ∀ x, directionalFace K u = {x} → uniqueSupportingPlane K x u) := by
  sorry

end OMA.S_mo_500121
