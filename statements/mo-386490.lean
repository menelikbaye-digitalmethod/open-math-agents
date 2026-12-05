import Mathlib

/-!
# Wasserstein distance and Monge-Kantorovich-Rubinstein duality

Source: https://mathoverflow.net/questions/386490
Credit: @pankajarm

What is stated: the asker proposes, for the Wasserstein p-distance, the one-sided estimate
W_p(mu, nu)^p >= sup over f with Hoelder seminorm ||f||_{H_p} <= 1 of the integral of f
against mu - nu, where ||f||_{H_p} = sup |f(x) - f(y)| / d(x, y)^(1/p), and asks: is this
correct? The answer is no for every exponent p > 1. `main` says: for every real p > 1 there
are Borel probability measures mu, nu on the real line (a Polish space) and a function
f : R -> R with |f(x) - f(y)| <= d(x, y)^(1/p) for all x, y (so ||f||_{H_p} <= 1), integrable
for mu and for nu, such that W_p(mu, nu)^p < integral of f d(mu) - integral of f d(nu).
Hence the supremum on the right of the proposed estimate is strictly larger than W_p^p.

Reading choices: `WpPow p mu nu` is W_p(mu, nu)^p exactly as defined in the question: the
infimum, over all measures gamma on X x X whose two marginals (push-forwards under the two
coordinate projections) are mu and nu, of the integral of d(x, y)^p against gamma; it is
taken as a lower Lebesgue integral with values in [0, infinity]. The integral of f against
mu - nu is written as the difference of the two Bochner integrals, and the integrability of
f is part of the statement so that these are honest integrals. The Hoelder seminorm bound
<= 1 is written without division as |f x - f y| <= dist x y ^ (1 / p), with the real power
`Real.rpow`. The case p = 1 is excluded because there the estimate is the easy half of
Kantorovich-Rubinstein duality and is true.

Asks left out: none of the yes/no question; the page does not ask for a corrected estimate
(the correct admissible class for the cost d^p is f(x) - f(y) <= d(x, y)^p, which is not
implied by the Hoelder bound with exponent 1/p at distances below 1).

How it is settled: refuted, in the proof file, by mu = Dirac mass at 1/2, nu = Dirac mass at
0 and the bounded 1-Lipschitz function f(x) = min(|x|, 1): then W_p^p <= (1/2)^p < 1/2.
-/

namespace OMA.S_mo_386490

open MeasureTheory

/-- `W_p(mu, nu)^p`: the infimum of the transport cost `∫ d(x, y)^p dγ` over all couplings
`γ` of `mu` and `nu` (measures on the product with marginals `mu` and `nu`). -/
noncomputable def WpPow (p : ℝ) (μ ν : Measure ℝ) : ENNReal :=
  ⨅ γ : Measure (ℝ × ℝ), ⨅ _ : γ.map Prod.fst = μ ∧ γ.map Prod.snd = ν,
    ∫⁻ z, ENNReal.ofReal (dist z.1 z.2 ^ p) ∂γ

theorem main : ∀ p : ℝ, 1 < p →
    ∃ (μ ν : Measure ℝ) (f : ℝ → ℝ),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      (∀ x y : ℝ, |f x - f y| ≤ dist x y ^ (1 / p)) ∧
      Integrable f μ ∧ Integrable f ν ∧
      WpPow p μ ν < ENNReal.ofReal ((∫ x, f x ∂μ) - (∫ x, f x ∂ν)) := by sorry

end OMA.S_mo_386490
