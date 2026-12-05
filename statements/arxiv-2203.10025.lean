import Mathlib

/-!
# A two-sided bound behind the consistency of the Graczyk–Sawyer conjecture with known estimates

Source: https://arxiv.org/abs/2203.10025 (Piotr Graczyk, Patrice Sawyer, Sharp estimates for the
hypergeometric functions related to root systems of type A and of rank 1, Lemma 4.1, label ab)

> Lemma 4.1. Assume u ≥ 0 and a > 0. Then
> 1/(1+a) ≤ (1+u)/(1+a u)^k · (1+(1+u) a)^(k−1) ≤ (1+a)^k / a.

What is stated: Lemma 4.1 exactly, for every real exponent k ≥ 0. In the paper k is a value of the
form k(α) + k(2α) of a multiplicity function k : Σ → [0, ∞) (Section 1), so k ≥ 0 is the paper's
standing assumption on k; the lemma is used (Proposition 4.2) with u = α(X) and a = α(λ).

Conventions: all quantities are real numbers; the powers are real powers (Real.rpow), applied to the
positive bases 1 + a u, 1 + (1 + u) a and 1 + a.
-/

namespace OMA.S_arxiv_2203_10025

theorem main : ∀ (k u a : ℝ), 0 ≤ k → 0 ≤ u → 0 < a →
    1 / (1 + a) ≤ (1 + u) / (1 + a * u) ^ k * (1 + (1 + u) * a) ^ (k - 1) ∧
    (1 + u) / (1 + a * u) ^ k * (1 + (1 + u) * a) ^ (k - 1) ≤ (1 + a) ^ k / a := by
  sorry

end OMA.S_arxiv_2203_10025
