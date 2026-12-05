import Mathlib

/-!
# Log-concavity of solutions of a second order linear ODE between consecutive zeros

Source: https://arxiv.org/abs/2609.31617, Lemma 3.1 (i) (Benjy Firester, Raphael Tsiamis and
Zihui Zhao, "Singularity models for the Bernoulli free boundary problem from isoparametric
hypersurfaces")

Let `H` be a `C¹` function on an open interval `I` with `H' > 0`, and let `λ > 0`. For `σ ∈ I`
let `φ` be the solution on `I` of

  `φ'' - H φ' + λ φ = 0`,  `φ(σ) = 0`,  `φ'(σ) = 1`,

and assume that `φ` has a next zero `τ > σ` in `I`, so that `φ > 0` on `(σ, τ)`. Then
`(φ')² - φ φ'' > 0` on `(σ, τ)`; in other words `φ` is strictly log-concave there, since
`(log φ)'' = (φ φ'' - (φ')²) / φ²`.

Modelling notes. The open interval `(a, b)` of the paper (possibly unbounded) is an open
order-connected set `I ⊆ ℝ`. The function `φ` is a real function that is `C²` on `I`; its
derivatives are `deriv φ` and `deriv (deriv φ)`, which are the classical derivatives at every
point of `I`. As in the paper, the existence of the zero `τ` is a hypothesis. Only part (i) of
Lemma 3.1 is stated here; part (ii) (monotonicity of `τ(σ)` and of `-φ'(τ(σ))` in `σ`) and the
main theorems of the paper on the free boundary problem are not part of this statement.
-/

namespace OMA.S_arxiv_2609_31617

/-- Lemma 3.1 (i): if `H' > 0` and `λ > 0`, a solution of `φ'' - H φ' + λ φ = 0` with
`φ(σ) = 0`, `φ'(σ) = 1` that is positive up to its next zero `τ` satisfies
`(φ')² - φ φ'' > 0` on `(σ, τ)`. -/
theorem main : ∀ (I : Set ℝ) (lam σ τ : ℝ) (H φ : ℝ → ℝ),
    IsOpen I → I.OrdConnected →
    ContDiffOn ℝ 1 H I → (∀ s ∈ I, 0 < deriv H s) → 0 < lam →
    σ ∈ I → τ ∈ I → σ < τ →
    ContDiffOn ℝ 2 φ I →
    (∀ s ∈ I, deriv (deriv φ) s - H s * deriv φ s + lam * φ s = 0) →
    φ σ = 0 → deriv φ σ = 1 → φ τ = 0 →
    (∀ s ∈ Set.Ioo σ τ, 0 < φ s) →
    ∀ s ∈ Set.Ioo σ τ, 0 < deriv φ s ^ 2 - φ s * deriv (deriv φ) s := by
  sorry

end OMA.S_arxiv_2609_31617
