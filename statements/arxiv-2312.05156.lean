import Mathlib

/-!
O. Kjellqvist, Minimax dual control with finite-dimensional information state,
arXiv:2312.05156. Section 1 conjectures that a finite-dimensional LTI controller
cannot stabilize the scalar integrator with observation given by absolute value.
We use the paper's finite-gain criterion (4), allowing a bias for the initial
plant state. The controller starts at rest.
-/

namespace OMA.S_arxiv_2312_05156

/-- Unit-step response of a causal, discrete-time state-space controller with
state update A z + B y and output C z + D y. Integrating the controller's
output gives a convolution of this response with its input. -/
def stepResponse {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (B C : Fin d → ℝ) (D : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun t => D + ∑ i ∈ Finset.range t, dotProduct C ((A ^ i).mulVec B)

def magnitude (x : ℕ → ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun t => |x t|

/-- Summing the disturbed integrator equation from time zero through t. -/
def trajectory (K : PowerSeries ℝ) (a : ℝ) (w x : ℕ → ℝ) : Prop :=
  x 0 = a ∧ ∀ t, x (t+1) = a + (∑ i ∈ Finset.range (t+1), w i) +
    PowerSeries.coeff t (K * magnitude x)

/-- Equation (4). The control input at time t is x(t+1) - x(t) - w(t). -/
def finiteGain (K : PowerSeries ℝ) : Prop :=
  ∃ γ : ℝ, 0 < γ ∧ ∃ β : ℝ → ℝ, ∀ (a : ℝ) (w : ℕ → ℝ),
    ∃ x : ℕ → ℝ, trajectory K a w x ∧ ∀ N : ℕ,
      (∑ t ∈ Finset.range (N+1), ((x t)^2 + (x (t+1) - x t - w t)^2)) ≤
      γ^2 * (∑ t ∈ Finset.range (N+1), (w t)^2) + β a

theorem main : ∀ (d : ℕ) (A : Matrix (Fin d) (Fin d) ℝ)
    (B C : Fin d → ℝ) (D : ℝ), ¬ finiteGain (stepResponse A B C D) := by sorry

end OMA.S_arxiv_2312_05156
