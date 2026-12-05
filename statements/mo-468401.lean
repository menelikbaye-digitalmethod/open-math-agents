import Mathlib

/-!
For the small noise problem https://mathoverflow.net/questions/468401,
take the allowed globally Lipschitz drift b(x)=x, the common initial value 0,
and ε=exp(-a), a>0. The deterministic solution is zero. The stochastic
solution is the Wiener integral of s ↦ exp(t-s) exp(-a*s) on [0,t].
A deterministic Wiener integral is centered Gaussian with variance equal
to the squared L² norm of its integrand. We encode this one-time law directly.
-/
namespace OMA.S_mo_468401
noncomputable section
open Real MeasureTheory ProbabilityTheory

def energy (a t : ℝ) : ℝ := ∫ s in (0:ℝ)..t, (exp (t-s) * exp (-a*s))^2

def errorLaw (a t : ℝ) : Measure ℝ := gaussianReal 0 (energy a t).toNNReal

def mse (a t : ℝ) : ℝ := ∫ x, x^2 ∂errorLaw a t

theorem main : (∀ a t : ℝ, 0 < a → 0 ≤ t →
    mse a t = (exp (2*t) - exp (-2*a*t)) / (2*(1+a))) ∧
    (∀ a : ℝ, 0 < a → ∀ M : ℝ, 0 ≤ M → ∃ t : ℝ, 0 ≤ t ∧ M < mse a t) ∧
    (∀ a : ℝ, 0 < a →
      (exp 2 - 1) / (2*(1+a)) ≤ mse a 1 ∧ mse a 1 ≤ exp 2 / (2*(1+a))) := by
  sorry

end
end OMA.S_mo_468401
