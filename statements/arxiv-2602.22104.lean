import Mathlib

/-!
# A quadratic growth condition on sequences has a nonzero solution only in dimension at least three

Source: https://arxiv.org/abs/2602.22104, Lemma 5.7 (Jonas Köppl, "On the absence of
time-translation symmetry breaking in some non-reversible interacting particle systems")

Fix a constant C > 0 and a dimension d ≥ 1. Consider real sequences (δ_n), n ≥ 1, satisfying the
growth condition (5.10) of the paper,

  δ_n ≥ C · n^(-d+1) · (δ_1 + ... + δ_n)^2   for all n ≥ 1.

The lemma states that such a sequence which is not identically zero exists if and only if d ≥ 3.
In the paper this dichotomy is what restricts the main theorem to dimensions one and two.

Modelling notes. The sequence is a function ℕ → ℝ of which only the values at indices n ≥ 1 are
used: the condition is imposed for n ≥ 1, the partial sum runs over 1 ≤ k ≤ n, and not identically
zero means that δ_n ≠ 0 for some n ≥ 1. No sign condition is imposed on δ, as in the paper (the
condition itself forces δ_n ≥ 0). The power n^(-d+1) is an integer power of the real number n. The
paper's index set written as the reals in the statement is read as the positive integers, as in its
proof. This is a lemma proved in the paper, not an open question.
-/

namespace OMA.S_arxiv_2602_22104

theorem main : ∀ (C : ℝ) (d : ℕ), 0 < C → 1 ≤ d →
    ((∃ δ : ℕ → ℝ,
        (∀ n : ℕ, 1 ≤ n →
          C * (n : ℝ) ^ (1 - (d : ℤ)) * (∑ k ∈ Finset.Icc 1 n, δ k) ^ 2 ≤ δ n) ∧
        ∃ n : ℕ, 1 ≤ n ∧ δ n ≠ 0) ↔ 3 ≤ d) := by
  sorry

end OMA.S_arxiv_2602_22104
