import Mathlib
/-! # how to graph the following function ?
Source: https://mathoverflow.net/questions/47559

The displayed formula is intended to define a real-valued graph for every real
alpha and every positive choice of the other parameters.  Here the three
integrals are Lebesgue integrals over exactly the intervals occurring in the
question; requiring the inner integrals and the outer integrand to be
integrable expresses that the displayed iterated integral is a finite
real-valued function rather than an extended or regularized one.
-/
namespace OMA.S_mo_47559
open MeasureTheory Set
noncomputable def tIntegrand (α κ b y t : ℝ) :=
  t ^ α * Real.exp (-t^2 / 2 + κ * (b-y) * t)
noncomputable def uIntegrand (β γ b x y u : ℝ) :=
  u ^ β / Real.sqrt (1-u^2) *
    Real.exp (-γ * ((x-b)*u + (b-y))^2 / (1-u^2))
theorem main : ∀ (α κ b β γ : ℝ), 0 < κ → 0 < b → 0 < β → 0 < γ →
    ∃ v : ℝ → ℝ, ∀ x,
      (∀ᵐ y : ℝ, IntegrableOn (tIntegrand α κ b y) (Ioi 0) ∧
        IntegrableOn (uIntegrand β γ b x y) (Ioo 0 1)) ∧
      Integrable (fun y =>
        (∫ t in Ioi 0, tIntegrand α κ b y t) *
        (∫ u in Ioo 0 1, uIntegrand β γ b x y u)) ∧
      v x = ∫ y,
        (∫ t in Ioi 0, tIntegrand α κ b y t) *
        (∫ u in Ioo 0 1, uIntegrand β γ b x y u) := by sorry
end OMA.S_mo_47559
