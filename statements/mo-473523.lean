import Mathlib

/-!
# Must a mixing flow have an aperiodic orbit?

Source: https://mathoverflow.net/questions/473523
Credit: @petepp2

Let `X` be a compact connected metric space with more than one point. Let `H : X × [0, ∞) → X`
be a continuous semiflow: `h₀ = id` and `h_{t+s} = h_t ∘ h_s`.

Suppose `H` is mixing: for every nonempty open `U ⊆ X` and `ε > 0` there is `R` such that
`h_r(U)` is `ε`-dense for all `r ≥ R`.

Must `H` have an aperiodic orbit, i.e. a point `x` with `h_t(x) ≠ h_s(x)` for all `s ≠ t`?

Time is `NNReal = [0, ∞)`. We state the positive answer.
-/

namespace OMA.S_mo_473523

/-- MathOverflow 473523: every mixing semiflow on a nontrivial compact connected metric space has
an aperiodic orbit. -/
theorem main : ∀ (X : Type) [MetricSpace X] [CompactSpace X] [ConnectedSpace X] [Nontrivial X]
    (H : X × NNReal → X), Continuous H → (∀ x, H (x, 0) = x) →
    (∀ x s t, H (x, t + s) = H (H (x, s), t)) →
    (∀ U : Set X, IsOpen U → U.Nonempty → ∀ ε : ℝ, 0 < ε → ∃ R : NNReal, ∀ r : NNReal, R ≤ r →
      ∀ x : X, ∃ u ∈ U, dist x (H (u, r)) < ε) →
    ∃ x : X, ∀ s t : NNReal, s ≠ t → H (x, t) ≠ H (x, s) := by
  sorry

end OMA.S_mo_473523
