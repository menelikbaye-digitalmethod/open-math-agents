import Mathlib

/-!
# Does this geometric PDE have a solution?

Source: https://mathoverflow.net/questions/391623
-/

namespace OMA.S_mo_391623

/-- A real lift of a circle diffeomorphism has a smooth inverse and
changes by one signed period when its argument increases by a period. -/
def IsCircleDiffeomorphismLift (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ ⊤ f ∧
    (∃ g : ℝ → ℝ, ContDiff ℝ ⊤ g ∧ Function.LeftInverse g f ∧ Function.RightInverse g f) ∧
    ∃ d : ℤ, (d = 1 ∨ d = -1) ∧ ∀ θ, f (θ + 2 * Real.pi) = f θ + d * (2 * Real.pi)

/-- The equations are written in real angular lifts of the circle of
period two pi. The lifts are defined on the real line in the radial
coordinate, and the conditions only concern radii strictly between zero and one. -/
theorem main :
    ∀ (s b : ℝ → ℝ),
      Function.Periodic s (2 * Real.pi) → Function.Periodic b (2 * Real.pi) →
      ContDiff ℝ ⊤ s → ContDiff ℝ ⊤ b →
      (∃ x y, s x ≠ s y) → (∃ x y, b x ≠ b y) → (∀ θ, s θ ≠ 0) →
      ∃ (h : ℝ → ℝ → ℝ) (K : ℝ),
        ∀ r ∈ Set.Ioo (0 : ℝ) 1,
          IsCircleDiffeomorphismLift (h r) ∧
          ∀ θ, DifferentiableAt ℝ (fun t => h t θ) r ∧
            deriv (h r) θ = s θ / s (h r θ) ∧
            (deriv (h r) θ) ^ 2 + 1 / (deriv (h r) θ) ^ 2 +
              (r * deriv (fun t => h t θ) r + b (h r θ) - b θ * deriv (h r) θ) ^ 2 /
                (s θ) ^ 2 = K := by
  sorry

end OMA.S_mo_391623
