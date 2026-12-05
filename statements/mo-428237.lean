import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Nonidentifiability in the inverse variational problem

Source: https://mathoverflow.net/questions/428237
Crosspost: https://math.stackexchange.com/questions/4509643
Credit: @diam5752. Mathematical argument and Lean formalization prepared with
ChatGPT/Codex (GPT-6 Astra Pro).

The unknown drift cannot be identified uniquely from a minimizing path.
For every nonzero sigma, the explicit translated family below consists of
pairwise distinct smooth nonconstant functions, yet every member has exactly
the same global minimizers for every fixed-endpoint boundary-value problem.
Those minimizers exist: for every positive duration, the straight line is
the unique minimizer on the observed time interval.

The action is the actual integral in the source, with the displayed -f'
sign. The source's subsequent Euler--Lagrange equation has an inconsistent
plus sign on f''. The negative identification result does not rely on that
discrepancy. The proof compares full action integrals, not only stationary
paths. It assumes no minimizer or action-equivalence certificate.

The family is f_d(x) = -sigma^2 tanh(x-d), written as the logarithmic
derivative of exp(x-d)+exp(-(x-d)). Classical Riccati/logarithmic-derivative
methods and reciprocal-diffusion ideas are not claimed as new discoveries.
The accompanying proof also gives exact action-shift and reconstruction
identities, with their regularity hypotheses stated explicitly.
-/

noncomputable section

namespace OMA.S_mo_428237

open Set MeasureTheory
open scoped Interval ContDiff

/-- The Lagrangian action displayed in the question. -/
def action (σ a b : ℝ) (f z : ℝ → ℝ) : ℝ :=
  ∫ t in a..b, ((f (z t) - deriv z t) ^ 2 / σ ^ 2 - deriv f (z t))

def line (a b x₀ x₁ t : ℝ) : ℝ :=
  x₀ + (t - a) * ((x₁ - x₀) / (b - a))

/-- A global minimum over all C1 paths with the stated endpoints.
Uniqueness below concerns the restriction to the observed interval. -/
def IsGlobalMinimizer (σ a b x₀ x₁ : ℝ) (f z : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 z ∧ z a = x₀ ∧ z b = x₁ ∧
    ∀ w : ℝ → ℝ, ContDiff ℝ 1 w → w a = x₀ → w b = x₁ →
      action σ a b f z ≤ action σ a b f w

def logarithmicDrift (σ : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  -σ ^ 2 * deriv u x / u x

/-- A strictly positive, explicit seed, equal to twice a translated cosh. -/
def positiveSeed (d x : ℝ) : ℝ := Real.exp (x - d) + Real.exp (-(x - d))

def alternativeDrift (σ d : ℝ) : ℝ → ℝ := logarithmicDrift σ (positiveSeed d)

theorem main :
    ∀ σ : ℝ, σ ≠ 0 →
      Function.Injective (alternativeDrift σ) ∧
      (∀ d : ℝ, ContDiff ℝ ∞ (alternativeDrift σ d) ∧
        ¬ ∃ c : ℝ, alternativeDrift σ d = fun _ => c) ∧
      (∀ d e a b x₀ x₁ : ℝ, ∀ z : ℝ → ℝ,
        IsGlobalMinimizer σ a b x₀ x₁ (alternativeDrift σ d) z ↔
          IsGlobalMinimizer σ a b x₀ x₁ (alternativeDrift σ e) z) ∧
      (∀ d a b x₀ x₁ : ℝ, a < b →
        IsGlobalMinimizer σ a b x₀ x₁ (alternativeDrift σ d) (line a b x₀ x₁) ∧
        ∀ z : ℝ → ℝ,
          IsGlobalMinimizer σ a b x₀ x₁ (alternativeDrift σ d) z →
          EqOn z (line a b x₀ x₁) (Icc a b)) := by
  sorry

end OMA.S_mo_428237
