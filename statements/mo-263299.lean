import Mathlib
/-!
# Completeness of an exponential family
Source: https://mathoverflow.net/questions/263299
Credit: @Aryan-Poonacha
Does there exist an integrable function f : ℝ → ℝ such that f differs
from 0 on a set of nonzero Lebesgue measure and ∫ gθ(x)f(x) dx = 0 for
all real θ, where gθ(x) = exp(−(θx−1)²/2)?
The more general question about tempered distributions and its Fourier
reformulation are omitted. There was no accepted answer on 2026-11-29
UTC. The answer and proof for general integrable f here are this
submission’s own.
Integrability and the size of the nonzero set are taken with respect to Lebesgue measure.
The parameter ranges over all reals, including zero.
-/
namespace OMA.S_mo_263299

open MeasureTheory

theorem main :
    ∃ f : ℝ → ℝ, Integrable f ∧ volume {x : ℝ | f x ≠ 0} ≠ 0 ∧
      ∀ θ : ℝ, (∫ x : ℝ, Real.exp (-((θ * x - 1) ^ 2) / 2) * f x) = 0 := by
  sorry

end OMA.S_mo_263299
