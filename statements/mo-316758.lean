import Mathlib

/-!
# Positive coefficients of a product of nonnegative polynomials

Let A and B be real polynomials of degree at most n with all coefficients
nonnegative, and C = A * B. The question asks for the fastest way to decide
which coefficients c_i of C are nonzero. This statement formalizes only the
basic combinatorial criterion behind any such algorithm: c_i is positive if
and only if some pair of indices j + k = i has a_j > 0 and b_k > 0 (and every
c_i is nonnegative). It does not address algorithmic complexity.

Source: https://mathoverflow.net/questions/316758

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_316758

theorem main : ∀ (n : ℕ) (A B : Polynomial ℝ), A.natDegree ≤ n → B.natDegree ≤ n →
    (∀ i, 0 ≤ A.coeff i) → (∀ i, 0 ≤ B.coeff i) →
    ∀ i, 0 ≤ (A * B).coeff i ∧
      (0 < (A * B).coeff i ↔
        ∃ j k, j + k = i ∧ 0 < A.coeff j ∧ 0 < B.coeff k) := by sorry

end OMA.S_mo_316758
