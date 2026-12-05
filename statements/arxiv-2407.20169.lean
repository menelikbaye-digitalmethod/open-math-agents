import Mathlib

/-!
# Erdos problem on non-separable disks (Goodman-Goodman theorem)

Source: https://arxiv.org/abs/2407.20169
Authors: Karoly Bezdek, Zsolt Langi (survey "On separability in discrete geometry").
Result formalized: Theorem 2.1 of the survey (conjectured by Erdos, proved by A. W. Goodman and R. E. Goodman):
if no line of the Euclidean plane divides finitely many disks into two non-empty families without touching or
intersecting at least one disk, then the disks can be covered by a disk of radius equal to the sum of their radii.

Conventions: the plane is `EuclideanSpace ℝ (Fin 2)`; the disks are the closed balls `B[x i, τ i]` with `τ i > 0`;
a line is `{p | ⟪u, p⟫ = c}` with `u ≠ 0`. The hypothesis says there is no line missing every disk that has at
least one disk strictly on each side.
-/

namespace OMA.S_arxiv_2407_20169

open Metric

/-- Theorem 2.1: a non-separable finite family of disks in the plane is covered by one disk of radius
`τ = ∑ τ i`. -/
theorem main : ∀ (n : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin 2)) (τ : Fin n → ℝ), (∀ i, 0 < τ i) →
    (¬ ∃ (u : EuclideanSpace ℝ (Fin 2)) (c : ℝ), u ≠ 0 ∧
      (∀ i, (∀ p ∈ closedBall (x i) (τ i), inner ℝ u p < c) ∨
            (∀ p ∈ closedBall (x i) (τ i), c < inner ℝ u p)) ∧
      (∃ i, ∀ p ∈ closedBall (x i) (τ i), inner ℝ u p < c) ∧
      (∃ i, ∀ p ∈ closedBall (x i) (τ i), c < inner ℝ u p)) →
    ∃ z : EuclideanSpace ℝ (Fin 2), ∀ i, closedBall (x i) (τ i) ⊆ closedBall z (∑ j, τ j) := by
  sorry

end OMA.S_arxiv_2407_20169
