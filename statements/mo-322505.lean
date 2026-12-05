import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic error certificates for online logistic filtering

Source: https://mathoverflow.net/questions/322505

The hidden log-odds follow a random walk. Rounding it after each increment
gives a grid filter. The common-increment coupling accumulates at most one
rounding error per step. Bernoulli likelihood ratios are bounded by the
exponential of the log-odds error, and normalized posterior means have a
bound independent of the absolute probability of the observation word.
A separate certificate controls the error after discarding paths outside a
finite grid, using the retained evidence and an upper bound on lost mass.
-/

namespace OMA.S_mo_322505

open MeasureTheory Finset
open scoped BigOperators

noncomputable def likelihood (b : Bool) (z : ℝ) : ℝ :=
  if b then 1/(1+Real.exp (-z)) else 1/(1+Real.exp z)

noncomputable def pathWeight (obs : ℕ → Bool) (z : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∏ t ∈ range (n+1), likelihood (obs t) (z t)

noncomputable def accumulatedError (δ : ℝ) (n : ℕ) : ℝ :=
  δ*((n:ℝ)+1)*((n:ℝ)+2)/2

noncomputable def posteriorMean {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (w f : Ω → ℝ) : ℝ :=
  (∫ ω, w ω*f ω ∂μ)/(∫ ω, w ω ∂μ)

theorem main :
    (∀ b : Bool, ∀ x y d : ℝ, 0 ≤ d → |x-y| ≤ d →
      0 < likelihood b x ∧ likelihood b x ≤ 1 ∧
      likelihood b x ≤ Real.exp d*likelihood b y ∧
      likelihood b y ≤ Real.exp d*likelihood b x) ∧
    (∀ (u z z' : ℕ → ℝ) (obs : ℕ → Bool) (δ : ℝ), 0 ≤ δ → |z 0-z' 0| ≤ δ →
      (∀ t, z (t+1)=z t+u t) → (∀ t, |z' (t+1)-(z' t+u t)| ≤ δ) →
      (∀ n, |z n-z' n| ≤ δ*((n:ℝ)+1)) ∧
      (∀ n, pathWeight obs z n ≤ Real.exp (accumulatedError δ n)*pathWeight obs z' n ∧
        pathWeight obs z' n ≤ Real.exp (accumulatedError δ n)*pathWeight obs z n)) ∧
    (∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (a b f g : Ω → ℝ) (h ε : ℝ),
      1 ≤ h → Integrable a μ → Integrable b μ →
      Integrable (fun ω => a ω*f ω) μ → Integrable (fun ω => b ω*f ω) μ →
      Integrable (fun ω => b ω*g ω) μ →
      (∀ᵐ ω ∂μ, 0 ≤ a ω ∧ 0 ≤ b ω ∧ a ω ≤ h*b ω ∧ b ω ≤ h*a ω) →
      (∀ᵐ ω ∂μ, 0 ≤ f ω ∧ f ω ≤ 1 ∧ 0 ≤ g ω ∧ g ω ≤ 1 ∧ |f ω-g ω| ≤ ε) →
      0 < (∫ ω, a ω ∂μ) →
      0 < (∫ ω, b ω ∂μ) ∧
      |posteriorMean μ a f-posteriorMean μ b g| ≤ ε+(h-1)/(h+1)) ∧
    (∀ retained lost x y overflow : ℝ, 0 < retained → 0 ≤ lost → lost ≤ overflow →
      0 ≤ x → x ≤ retained → 0 ≤ y → y ≤ lost →
      |(x+y)/(retained+lost)-x/retained| ≤ overflow/(retained+overflow)) := by
  sorry

end OMA.S_mo_322505
