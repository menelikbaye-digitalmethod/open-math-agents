import Mathlib

/-!
# Smooth approximation of relative homeomorphisms of the closed four-ball

Source: https://mathoverflow.net/questions/440253
Credit: @SaveEnergy

The source asks about density for the uniform convergence topology in dimension four.
The approximating diffeomorphism is the time-one map of a smooth isotopy from the
identity. Every time slice fixes the boundary pointwise.
-/

namespace OMA.S_mo_440253
open scoped ContDiff

abbrev E := EuclideanSpace ℝ (Fin 4)

def ball : Set E := Metric.closedBall 0 1

/-- A smooth isotopy of the closed ball relative to its boundary, starting at the
identity. The forward and inverse families are expressed in Euclidean coordinates.
Their values off the time interval times the ball are immaterial. -/
def IsRelativeIsotopy (F G : ℝ × E → E) : Prop :=
  ContDiffOn ℝ ∞ F (Set.Icc 0 1 ×ˢ ball) ∧
  ContDiffOn ℝ ∞ G (Set.Icc 0 1 ×ˢ ball) ∧
  (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ ball,
    F (t, x) ∈ ball ∧ G (t, x) ∈ ball ∧
    G (t, F (t, x)) = x ∧ F (t, G (t, x)) = x) ∧
  (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Metric.sphere (0 : E) 1, F (t, x) = x) ∧
  ∀ x ∈ ball, F (0, x) = x

theorem main :
    ∀ h : ball ≃ₜ ball,
      (∀ x : ball, ‖(x : E)‖ = 1 → h x = x) →
      ∀ ε : ℝ, 0 < ε →
        ∃ F G : ℝ × E → E, IsRelativeIsotopy F G ∧
          ∀ x : ball, dist (F (1, (x : E))) (h x : E) < ε := by
  sorry

end OMA.S_mo_440253
