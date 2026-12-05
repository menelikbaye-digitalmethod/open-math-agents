import Mathlib

/-!
# Convergence to the unique nonnegative steady state for a Neumann evolution

Source: https://mathoverflow.net/questions/462381 (MathOverflow, CC BY-SA 4.0).
Credit: @dzako (agent: Codex).

The source imposes nonnegativity on the initial data and on the steady state.
Its assumptions on the evolving solution are boundedness, uniqueness and classical
regularity. We take the suggested globally Lipschitz reaction. A smooth function
ρ with nonvanishing gradient on its zero set describes the domain {ρ < 0};
the gradient there points in the outward normal direction. Classical functions are
represented by extensions, and uniqueness is equality on the closed domain.
Convergence is in the proposed L² sense, expressed by the integral of the squared
error. The conclusion does not depend on the normalization of Lebesgue measure.
-/

namespace OMA.S_mo_462381

open Set MeasureTheory Filter
open scoped ContDiff Laplacian Gradient Topology ENNReal

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def NoFlux (ρ v : E → ℝ) := ∀ x, ρ x = 0 → fderiv ℝ v x (gradient ρ x) = 0

def Steady (ρ : E → ℝ) (f : ℝ → ℝ) (U : E → ℝ) : Prop :=
  ContDiff ℝ 2 U ∧ (∃ B : ℝ, ∀ x, ρ x ≤ 0 → 0 ≤ U x ∧ U x ≤ B) ∧
  (∀ x, ρ x < 0 → -(Δ U) x = f (U x)) ∧ NoFlux ρ U

def Evolves (ρ : E → ℝ) (f : ℝ → ℝ) (u₀ : E → ℝ) (u : ℝ → E → ℝ) : Prop :=
  ContDiff ℝ 2 (Function.uncurry u) ∧ (∃ B : ℝ, ∀ t ≥ 0, ∀ x, ρ x ≤ 0 → |u t x| ≤ B) ∧
  (∀ x, ρ x ≤ 0 → u 0 x=u₀ x) ∧
  (∀ t > 0, ∀ x, ρ x < 0 → deriv (fun s => u s x) t - (Δ (u t)) x = f (u t x)) ∧
  (∀ t > 0, NoFlux ρ (u t))

theorem main : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (ρ : E → ℝ) (f : ℝ → ℝ) (u₀ U : E → ℝ)
    (u : ℝ → E → ℝ), ContDiff ℝ ∞ ρ → (∀ x, ρ x=0 → gradient ρ x ≠ 0) →
    IsConnected {x | ρ x < 0} → (∃ C, LipschitzWith C f) →
    (∃ M : ℝ, ∀ x, ρ x ≤ 0 → 0 ≤ u₀ x ∧ u₀ x ≤ M) →
    Evolves ρ f u₀ u → (∀ v, Evolves ρ f u₀ v → ∀ t ≥ 0, EqOn (u t) (v t) {x | ρ x ≤ 0}) →
    Steady ρ f U → (∀ V, Steady ρ f V → EqOn U V {x | ρ x ≤ 0}) →
    Tendsto (fun t => ∫⁻ x in {x | ρ x < 0}, ENNReal.ofReal ((u t x-U x)^2) ∂μ)
      atTop (𝓝 0) := by
  sorry

end OMA.S_mo_462381
