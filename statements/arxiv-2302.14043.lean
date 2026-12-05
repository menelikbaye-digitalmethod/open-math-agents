import Mathlib

/-!
# Deterministic identities and step-size conditions for the stochastic past extragradient method

Source: https://arxiv.org/abs/2302.14043, Lemma E.1, Lemma E.3 and Proposition B.6 (Sayantan
Choudhury, Eduard Gorbunov and Nicolas Loizou, "Single-Call Stochastic Extragradient Methods for
Structured Non-monotone Variational Inequalities: Improved Analysis under Weaker Conditions")

The stochastic past extragradient method (SPEG, equation (7) of the paper) with constant
step-sizes ω (update) and γ (extrapolation) produces iterates x_k and x̂_k with
x_{k+1} = x_k - ω g_k(x̂_k) and x̂_{k+1} = x_{k+1} - γ g_k(x̂_k), where g_k is the stochastic
operator sampled at step k. Three pathwise facts used in the convergence analysis are stated:

* (Lemma E.1) for every point x*,
  ‖x_{k+1} - x*‖² = ‖x_{k+1} - x̂_k‖² + ‖x_k - x*‖² - ‖x̂_k - x_k‖² - 2ω ⟨g_k(x̂_k), x̂_k - x*⟩;
* (Proposition B.6, equivalence of SPEG and the stochastic optimistic gradient method)
  x̂_{k+1} = x̂_k - ω g_k(x̂_k) - γ (g_k(x̂_k) - g_{k-1}(x̂_{k-1})) for k ≥ 1;
* (Lemma E.3) for 0 ≤ ω ≤ 1/(4L): 2ω(μ - ωδ) + 8ω²L² - 1 ≤ 0 and
  8ω²(δ + L²) ≤ 1 - ωμ + 9ω²δ.

Modelling notes. The paper works in ℝ^d; here the ambient space is an arbitrary real inner product
space. The sampled operators F_{v_k} are modelled by an arbitrary sequence of maps `g k`, so the
statement holds along every sample path. Lemma E.1 is stated in the paper for ω = γ, but the
identity does not involve γ, so γ is left arbitrary. No condition is placed on the initial
extrapolated point x̂_0. In Lemma E.3 the paper's standing assumptions (L > 0 the Lipschitz constant,
μ ≤ L the quasi-strong monotonicity constant, δ ≥ 0 the expected residual constant) are made
explicit hypotheses; positivity of μ is not needed. The convergence theorems of the paper are not
what is stated here.
-/

namespace OMA.S_arxiv_2302_14043

open scoped RealInnerProductSpace

/-- `IsSPEG g ω γ x xh` says that `x` and `xh` are the iterates x_k and x̂_k of the stochastic past
extragradient method (7) with constant update step-size `ω` and extrapolation step-size `γ`, where
`g k` is the operator sampled at step `k`. -/
def IsSPEG {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g : ℕ → E → E) (ω γ : ℝ) (x xh : ℕ → E) : Prop :=
  ∀ k, x (k + 1) = x k - ω • g k (xh k) ∧ xh (k + 1) = x (k + 1) - γ • g k (xh k)

theorem main :
    (∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (g : ℕ → E → E) (ω γ : ℝ) (x xh : ℕ → E), IsSPEG g ω γ x xh →
      (∀ (k : ℕ) (xs : E),
        ‖x (k + 1) - xs‖ ^ 2 = ‖x (k + 1) - xh k‖ ^ 2 + ‖x k - xs‖ ^ 2 - ‖xh k - x k‖ ^ 2
          - 2 * ω * ⟪g k (xh k), xh k - xs⟫) ∧
      (∀ k : ℕ, xh (k + 2) = xh (k + 1) - ω • g (k + 1) (xh (k + 1))
          - γ • (g (k + 1) (xh (k + 1)) - g k (xh k)))) ∧
    (∀ L μ δ ω : ℝ, 0 < L → μ ≤ L → 0 ≤ δ → 0 ≤ ω → ω ≤ 1 / (4 * L) →
      2 * ω * (μ - ω * δ) + 8 * ω ^ 2 * L ^ 2 - 1 ≤ 0 ∧
      8 * ω ^ 2 * (δ + L ^ 2) ≤ 1 - ω * μ + 9 * ω ^ 2 * δ) := by
  sorry

end OMA.S_arxiv_2302_14043
