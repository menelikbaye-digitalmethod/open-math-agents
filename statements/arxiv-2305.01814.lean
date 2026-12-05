import Mathlib

/-!
# Poisson-bracket reduction of even monomials

Nikolay Martynchuk and San Vũ Ngoc, *On the symplectic geometry of Aₖ singularities*,
Proposition 3.3, Step 2, equation (16).
https://arxiv.org/abs/2305.01814

For the Hamiltonian ξ² ± xᵏ, each even monomial in ξ is a Poisson bracket
modulo a pure x-monomial. The coefficient of the remainder is the product
of the reduction coefficients at each iteration. The polynomial in the
bracket is the paper’s finite sum, written recursively.
-/

namespace OMA.S_arxiv_2305_01814

open MvPolynomial
open scoped BigOperators

abbrev P := MvPolynomial Bool ℝ

noncomputable def x : P := X false
noncomputable def ξ : P := X true

noncomputable def poisson (H u : P) : P :=
  pderiv true H * pderiv false u - pderiv false H * pderiv true u

noncomputable def reductionFactor (s : ℝ) (k i j : ℕ) : ℝ :=
  s * (2 * (j : ℝ) + 1) * k / (2 * ((i : ℝ) + 1))

noncomputable def reductionPolynomial (s : ℝ) (k : ℕ) : ℕ → ℕ → P
  | 0, _ => 0
  | j + 1, i =>
      C ((2 * ((i : ℝ) + 1))⁻¹) * (x ^ (i + 1) * ξ ^ (2 * j + 1)) +
        C (reductionFactor s k i j) * reductionPolynomial s k j (i + k)

theorem main : ∀ (s : ℝ) (k i j : ℕ), (s = 1 ∨ s = -1) → 2 ≤ k → 1 ≤ j →
    poisson (ξ ^ 2 + C s * x ^ k) (reductionPolynomial s k j i) =
      x ^ i * ξ ^ (2 * j) -
        C (∏ p ∈ Finset.range j, reductionFactor s k (i + p * k) (j - 1 - p)) *
          x ^ (i + k * j) := by
  sorry

end OMA.S_arxiv_2305_01814
