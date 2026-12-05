import Mathlib

/-!
# The double sine sum in the integral of X² over a pair of SU(N) Gram intervals

Source: https://arxiv.org/abs/1911.03190 (Cătălin Hanga, Christopher Hughes, Probabilistic models
for Gram's Law, Section 3.3, Application to SU(N) Gram intervals and conclusions, the identity used
to rewrite the double sum in the integral of X²_{SU(N)} over 𝒥²)

> We remark that the double sum can be re-expressed as a single sum
> ∑_{k_1 = 1}^{N−1} ∑_{k_2 = 1}^{N−1} (k_1 + k_2 = N) (1/(k_1 k_2)) sin(k_1 π/N) sin(k_2 π/N)
>   = ∑_{k=1}^{N−1} (1/(k(N−k))) sin(kπ/N) sin(π − kπ/N)
>   = (2/N) ∑_{k=1}^{N} (1/k) (sin(kπ/N))².

What is stated: both equalities of this display, for every integer N ≥ 1 (in the paper N ≥ 2 is
the size of the random matrix; for N = 1 every sum is zero, the right one because sin π = 0).
The double sum runs over the pairs (k_1, k_2) with 1 ≤ k_1, k_2 ≤ N − 1 and k_1 + k_2 = N.
The Euler-Maclaurin asymptotics that the paper derives afterwards are not stated here.

Conventions: N, k, k_1, k_2 are natural numbers cast to ℝ; `Finset.Icc 1 (N - 1)` is
{1, …, N − 1} (natural subtraction, harmless since N ≥ 1); π is `Real.pi`, sin is `Real.sin`.
-/

namespace OMA.S_arxiv_1911_03190

open Real Finset

theorem main : ∀ N : ℕ, 1 ≤ N →
    (∑ p ∈ (Icc 1 (N - 1) ×ˢ Icc 1 (N - 1)).filter (fun p => p.1 + p.2 = N),
        1 / ((p.1 : ℝ) * p.2) * sin (p.1 * π / N) * sin (p.2 * π / N)) =
      ∑ k ∈ Icc 1 (N - 1), 1 / ((k : ℝ) * (N - k)) * sin (k * π / N) * sin (π - k * π / N) ∧
    ∑ k ∈ Icc 1 (N - 1), 1 / ((k : ℝ) * (N - k)) * sin (k * π / N) * sin (π - k * π / N) =
      2 / N * ∑ k ∈ Icc 1 N, 1 / (k : ℝ) * sin (k * π / N) ^ 2 := by
  sorry

end OMA.S_arxiv_1911_03190
