import Mathlib
/-! A Lemma on convex domain which is a Lipschitz domain
https://mathoverflow.net/questions/282048

The vertical coordinate t is in units of the radius vector x. The angle test
uses the squared distance from the origin to the ray (squared sine times
squared radius). The chart is valid for horizontal displacements < 1/2
and positive heights < 2, hence contains the ball of radius 1/4 at x.
-/
namespace OMA.S_mo_282048
open Set Metric
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
theorem main : ∀ (d : ℕ), 0 < d → ∀ (Ω : Set (E d)) (R : ℝ), IsOpen Ω → Convex ℝ Ω → 1 ≤ R → Ω ⊆ closedBall 0 R → ball 0 1 ⊆ Ω → ∀ x ∈ frontier Ω,
 convexHull ℝ ({x} ∪ ball 0 1) ⊆ closure Ω ∧
 (∀ u : E d, ‖u‖ = 1 → inner ℝ x u < 0 → ‖x‖ ^ 2 - (inner ℝ x u)^2 < ‖x‖^2 / R^2 → ∃ a : ℝ, 0 < a ∧ x + a • u ∈ convexHull ℝ ({x} ∪ ball 0 1)) ∧
 ∃ f : E d → ℝ, (∀ z, ‖z‖ < 1/2 → inner ℝ z x = 0 → ∀ t : ℝ, 0 ≤ t → t ≤ 2 → (z + t • x ∈ frontier Ω ↔ t = f z)) ∧
 (∀ z w, ‖z‖ < 1/2 → ‖w‖ < 1/2 → inner ℝ z x = 0 → inner ℝ w x = 0 → |f z - f w| * ‖x‖ ≤ (4*R)*‖z-w‖) := by sorry
end OMA.S_mo_282048
