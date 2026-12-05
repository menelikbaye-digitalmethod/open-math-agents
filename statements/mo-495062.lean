import Mathlib
/-!
# $L^p$-norms of Hermite polynomials with variance different from 1
Source: https://mathoverflow.net/questions/495062
I am wondering if the following inequality may hold true: for all $\sigma > 1$, there exists a constant $K$ such that for all $n$, $$\mathbb{E}\big[\{H_n(\sigma X)\}^{2/\sigma^2}\big] \leq K n!$$
The fractional power is read as an absolute moment, in line with the source title. No other asks are omitted.
No answer had been accepted on 2026-11-29 UTC. The answer and proof here are my own.
Credit: @Aryan-Poonacha
H_n is the probabilists' Hermite polynomial (Polynomial.hermite: monic, orthogonal for the standard Gaussian),
X is standard normal (gaussianReal 0 1), and the power 2/σ^2 is applied to |H_n(σX)|, as for an L^p norm.
-/
namespace OMA.S_mo_495062
theorem main : ∀ σ : ℝ, 1 < σ → ∃ K : ℝ, ∀ n : ℕ,
    MeasureTheory.Integrable (fun x : ℝ => |Polynomial.aeval (σ * x) (Polynomial.hermite n)| ^ (2 / σ ^ 2))
      (ProbabilityTheory.gaussianReal 0 1) ∧
    ∫ x, |Polynomial.aeval (σ * x) (Polynomial.hermite n)| ^ (2 / σ ^ 2)
      ∂(ProbabilityTheory.gaussianReal 0 1) ≤ K * (n.factorial : ℝ) := by
  sorry
end OMA.S_mo_495062
