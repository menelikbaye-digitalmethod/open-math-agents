import Mathlib

/-!
# Transverse Lyapunov exponents for disk diffeomorphisms

Source: https://mathoverflow.net/questions/295287

For a C¹ diffeomorphism of the closed unit disk, suppose each interior orbit has
an interior accumulation point. The question asks whether every ergodic
probability on the boundary has nonnegative transverse Lyapunov exponent.
On the sphere the radial unit vector represents the normal quotient. The
exponent is the integral of the log of the absolute normal multiplier.
-/

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

namespace OMA.S_mo_295287

open Filter MeasureTheory
open scoped InnerProductSpace

/-- Euclidean coordinates on the disk. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Logarithm of the absolute multiplier on the normal line to the sphere. -/
noncomputable def logNormalMultiplier {n : ℕ} (f : E n → E n) (x : E n) : ℝ :=
  Real.log |⟪f x, fderivWithin ℝ f (Metric.closedBall 0 1) x x⟫_ℝ|

theorem main : ∀ (n : ℕ), 0 < n → ∀ (f g : E n → E n),
    let D : Set (E n) := Metric.closedBall 0 1
    let B : Set (E n) := Metric.ball 0 1
    let S : Set (E n) := Metric.sphere 0 1
    Set.BijOn f D D →
    Set.LeftInvOn g f D →
    ContDiffOn ℝ 1 f D →
    ContDiffOn ℝ 1 g D →
    Set.MapsTo f S S →
    (∀ x ∈ B, ∃ y ∈ B, MapClusterPt y atTop (fun k : ℕ => f^[k] x)) →
    ∀ (μ : Measure (E n)) [IsProbabilityMeasure μ],
      (∀ᵐ x ∂μ, x ∈ S) →
      Ergodic f μ →
      0 ≤ ∫ x, logNormalMultiplier f x ∂μ := by
  sorry

end OMA.S_mo_295287
