import Mathlib

/-!
# Exponential shifts preserve finite-time Koopman observability

Source: https://arxiv.org/abs/2609.36334

Wentao Tang, *Koopman Observability of Nonlinear Systems and Data-Driven
Koopman–Luenberger Observer*, Proposition 6 (v2). The finite-horizon
Gramian is expressed through the nonnegative output energy density
`q z t = ‖C (T t z)‖²`, and `r z` is the squared norm of the
state readout. The shift multiplies the density by `exp (-2 * lam * t)`.
-/

namespace OMA.S_arxiv_2609_36334

noncomputable def energy (τ : ℝ) (q : ℝ → ℝ) : ℝ :=
  ∫ t in 0..τ, q t

def ExactObs {Z : Type} (τ : ℝ) (q : Z → ℝ → ℝ) (r : Z → ℝ) : Prop :=
  ∃ c > 0, ∀ z, c * r z ≤ energy τ (q z)

def ApproxObs {Z : Type} (τ : ℝ) (q : Z → ℝ → ℝ) (r : Z → ℝ) : Prop :=
  ∀ z, energy τ (q z) = 0 → r z = 0

theorem main : ∀ (Z : Type) (τ lam : ℝ) (q : Z → ℝ → ℝ) (r : Z → ℝ),
    0 ≤ τ → (∀ z, Continuous (q z)) → (∀ z t, 0 ≤ q z t) →
    let q' : Z → ℝ → ℝ := fun z t => Real.exp (-2 * lam * t) * q z t
    (ExactObs τ q r ↔ ExactObs τ q' r) ∧
      (ApproxObs τ q r ↔ ApproxObs τ q' r) := by sorry

end OMA.S_arxiv_2609_36334
