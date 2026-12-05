import Mathlib

/-!
# On the infimium of a functional

Source: https://mathoverflow.net/questions/320541
Credit: @marcusbuffett

Take the closed Riemannian manifold given by the disjoint union of
two flat circles of circumference one, with `a = -1` and `b = 0`.
Smooth functions on each circle are represented by smooth
one-periodic lifts. Every strictly positive pair of total squared
mass one has a competitor of strictly lower energy, so the requested
strictly positive minimizer need not exist.
-/

open scoped ContDiff Interval

namespace OMA.S_mo_320541

def PositivePeriodic (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ Function.Periodic f 1 ∧ ∀ x, 0 < f x

noncomputable def mass (f : ℝ → ℝ) : ℝ := ∫ x in (0 : ℝ)..1, f x ^ 2

noncomputable def energy (f : ℝ → ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..1, (deriv f x) ^ 2) -
    ∫ x in (0 : ℝ)..1, f x ^ 2 * Real.log (f x)

theorem main : ∀ f g : ℝ → ℝ, PositivePeriodic f → PositivePeriodic g →
    mass f + mass g = 1 →
      ∃ u v : ℝ → ℝ, PositivePeriodic u ∧ PositivePeriodic v ∧
        mass u + mass v = 1 ∧ energy u + energy v < energy f + energy g := by
  sorry

end OMA.S_mo_320541
