import Mathlib

namespace OMA.S_mo_384689

/-- Stability in coefficients for the rescaled radiative transport equation.
Source: https://mathoverflow.net/questions/384689

The stated hypotheses permit failure even of convergence in essential
supremum. The domain is the smooth convex interval `(0,1)` in dimension
one, with its two unit velocities indexed by Bool. Angular integration
is counting measure on `S⁰`; the kernel is a nonnegative function of the
dot product. Positive constant coefficients and unit inflow are fixed.
Both solutions extend smoothly to the closed interval (and hence belong
to the stated space W). Their difference has no uniform essential bound
as ε tends to zero. Here u solves the displayed equation and w the equation
with the εσ_a term removed, exactly as printed in the source.
-/
theorem main :
    ∃ (a s : ℝ) (p : ℝ → ℝ) (u w : ℝ → Bool → ℝ → ℝ),
      0 < a ∧ 0 < s ∧ (∀ t, 0 ≤ p t) ∧ p 1 + p (-1) = 1 ∧
      (∀ ε : ℝ, 0 < ε → ∀ b : Bool,
        let speed : ℝ := if b then 1 else -1
        let inflow : ℝ := if b then 0 else 1
        ContDiff ℝ ⊤ (u ε b) ∧ ContDiff ℝ ⊤ (w ε b) ∧
        u ε b inflow = 1 ∧ w ε b inflow = 1 ∧
        ∀ x ∈ Set.Ioo (0 : ℝ) 1,
          speed * deriv (u ε b) x + (ε * a + s / ε) * u ε b x -
            (a / ε) * (p 1 * u ε b x + p (-1) * u ε (!b) x) = 0 ∧
          speed * deriv (w ε b) x + (s / ε) * w ε b x -
            (a / ε) * (p 1 * w ε b x + p (-1) * w ε (!b) x) = 0) ∧
      ∀ C δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ε < δ ∧
        ¬ (∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)),
          |u ε true x - w ε true x| ≤ C) := by
  sorry

end OMA.S_mo_384689
