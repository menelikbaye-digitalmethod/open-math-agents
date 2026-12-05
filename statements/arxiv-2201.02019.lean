import Mathlib

/-!
# Coincidences among the exponents i + (2k+1)(2j - i)

Source: https://arxiv.org/abs/2201.02019, Lemmas 3 and 4, second assertions (Douglas D. Novaes,
"On the Hilbert number for piecewise linear vector fields with algebraic discontinuity set")

Restricting the monomial x^i y^(2j - i) to the curve y = x^(2k+1) gives the power x^p with
p(i, j) = i + (2k+1)(2j - i), where 0 ≤ i ≤ 2j. The paper needs to know when two such exponents
agree.

* Lemma 3 (odd degree 2k+1): for 1 ≤ j ≤ k the exponents are pairwise distinct, that is
  p(i₁, j₁) = p(i₂, j₂) only if i₁ = i₂ and j₁ = j₂.
* Lemma 4 (even degree 2k+2): for 1 ≤ j ≤ k+1 and i₁ ≥ i₂, the equality p(i₁, j₁) = p(i₂, j₂)
  holds exactly when (i₁, j₁) = (i₂, j₂), or (i₁, j₁, i₂, j₂) = (2k+1, k+1, 0, 1), or
  (i₁, j₁, i₂, j₂) = (2k+2, k+1, 1, 1).

Modelling notes. The two lemmas are stated together as one conjunction, for every integer k ≥ 1.
The indices are natural numbers and the exponent is computed in ℤ, so no truncated subtraction
occurs. Only the arithmetic assertion of each lemma is formalized; the first assertion of each
(the description of the discontinuity curve as a graph, via the implicit function theorem) is not
part of this statement. This is an auxiliary result of the paper, not its lower bound for the
number of limit cycles (Theorem A), and not an open question.
-/

namespace OMA.S_arxiv_2201_02019

/-- The exponent `p(i, j) = i + (2k+1)(2j - i)` of `x` obtained from the monomial
`x^i y^(2j - i)` on the curve `y = x^(2k+1)`. -/
def p (k i j : ℕ) : ℤ := (i : ℤ) + (2 * (k : ℤ) + 1) * (2 * (j : ℤ) - (i : ℤ))

theorem main : ∀ k : ℕ, 1 ≤ k →
    (∀ i₁ j₁ i₂ j₂ : ℕ, 1 ≤ j₁ → j₁ ≤ k → 1 ≤ j₂ → j₂ ≤ k → i₁ ≤ 2 * j₁ → i₂ ≤ 2 * j₂ →
      (p k i₁ j₁ = p k i₂ j₂ ↔ i₁ = i₂ ∧ j₁ = j₂)) ∧
    (∀ i₁ j₁ i₂ j₂ : ℕ, 1 ≤ j₁ → j₁ ≤ k + 1 → 1 ≤ j₂ → j₂ ≤ k + 1 → i₁ ≤ 2 * j₁ →
      i₂ ≤ 2 * j₂ → i₂ ≤ i₁ →
      (p k i₁ j₁ = p k i₂ j₂ ↔
        (i₁ = i₂ ∧ j₁ = j₂) ∨
        (i₁ = 2 * k + 1 ∧ i₂ = 0 ∧ j₁ = k + 1 ∧ j₂ = 1) ∨
        (i₁ = 2 * k + 2 ∧ i₂ = 1 ∧ j₁ = k + 1 ∧ j₂ = 1))) := by
  sorry

end OMA.S_arxiv_2201_02019
