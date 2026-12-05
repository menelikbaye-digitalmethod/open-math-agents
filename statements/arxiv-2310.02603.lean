import Mathlib

/-!
# The limiting degree distribution of the preferential attachment model

Source: https://arxiv.org/abs/2310.02603 (G. Bet, K. Bogerd, R. M. Castro, R. van der Hofstad,
*Detecting a late changepoint in the preferential attachment model*, Section 3.1 (Powerful test for
known δ₀): the recursion for p_k, the initial value p_m(δ₀) and the closed formula for p_k(δ₀);
and the proof of Proposition (Analysis of differences of means), which uses that the p_k sum to 1)

> In particular, N_k(n) is well concentrated around n p_k(δ₀) where p_k = p_k(δ₀) satisfies the recursion
> p_k = (k − 1 + δ₀)/(2 + δ₀/m) p_{k−1} − (k + δ₀)/(2 + δ₀/m) p_k , for k > m with
> p_m(δ₀) = (2 + δ₀/m)/(m + δ₀ + 2 + δ₀/m) .
> This recursion is easily solved, giving rise to the following expression for p_k(δ₀):
> p_k(δ₀) := (2 + δ₀/m) Γ(k + δ₀) Γ(m + 2 + δ₀ + δ₀/m) / (Γ(m + δ₀) Γ(k + 3 + δ₀ + δ₀/m)) .
> Thus, p_k(δ₀) is the limiting degree distribution of the random graph G_n under the null model.
> [...] where in the last step we used the fact that ∑_{k ≥ m} p_k(δ₀) = 1.

What is stated: for every integer m ≥ 1 and every real δ > −m (the parameter range of the model,
Assumption (Containment of δ₀, δ₁): −m < δ_min < δ₀), the explicit Gamma-function formula p_k(δ)
(1) has the stated initial value p_m(δ) = (2 + δ/m)/(m + δ + 2 + δ/m), (2) satisfies the stated
recursion for every k > m, and (3) is a probability distribution on {m, m + 1, ...}: the series
∑_{k ≥ m} p_k(δ) converges to 1.

Conventions: m is a natural number with 1 ≤ m, δ, k are cast to ℝ, Γ is `Real.Gamma`; the formula
is only used for k ≥ m, where every Gamma argument is positive. The sum over k ≥ m is written as
`HasSum (fun j => p m δ (m + j)) 1`.
-/

namespace OMA.S_arxiv_2310_02603

/-- The paper's explicit formula (p_k) for the limiting degree distribution, with δ₀ = δ. -/
noncomputable def p (m : ℕ) (δ : ℝ) (k : ℕ) : ℝ :=
  (2 + δ / m) * (Real.Gamma (k + δ) * Real.Gamma (m + 2 + δ + δ / m)) /
    (Real.Gamma (m + δ) * Real.Gamma (k + 3 + δ + δ / m))

theorem main : ∀ m : ℕ, 1 ≤ m → ∀ δ : ℝ, -(m : ℝ) < δ →
    p m δ m = (2 + δ / m) / (m + δ + 2 + δ / m) ∧
    (∀ k : ℕ, m < k →
      p m δ k = ((k : ℝ) - 1 + δ) / (2 + δ / m) * p m δ (k - 1) -
        ((k : ℝ) + δ) / (2 + δ / m) * p m δ k) ∧
    HasSum (fun j : ℕ => p m δ (m + j)) 1 := by
  sorry

end OMA.S_arxiv_2310_02603
