import Mathlib

/-!
# A Chernoff upper bound for the upper tail of the binomial distribution

Source: https://arxiv.org/abs/2306.01537, Lemma 2.1 (Carl Mueller and Eyal Neuman,
"The radius of a self-repelling star polymer")

Let 0 < p < 1, q = 1 - p, and let S_n be the sum of n independent Bernoulli random variables
with success probability p. For every α with p < α < 1 the paper proves (Appendix A) that

  P(S_n > α n) ≤ ((1 - α) p / (α q)) ^ (α n) * (q + p * (α q / ((1 - α) p))) ^ n.

Modelling notes. S_n has the binomial distribution with parameters n and p, so the probability
P(S_n > α n) is written out as the finite sum of the binomial weights C(n, k) p^k q^(n-k) over
those 0 ≤ k ≤ n with α n < k. The exponent α n is a real number, so the first power on the
right-hand side is a real power (of a positive base). This auxiliary lemma is the formalized
result; the main theorems of the paper on the radius of the star polymer are not stated here.
-/

namespace OMA.S_arxiv_2306_01537

theorem main : ∀ (n : ℕ) (p α : ℝ), 0 < p → p < 1 → p < α → α < 1 →
    ∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ => α * (n : ℝ) < (k : ℝ)),
        (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) ≤
      ((1 - α) * p / (α * (1 - p))) ^ (α * (n : ℝ)) *
        ((1 - p) + p * (α * (1 - p) / ((1 - α) * p))) ^ n := by
  sorry

end OMA.S_arxiv_2306_01537
