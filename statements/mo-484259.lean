import Mathlib

/-!
# Closed form of a multidimensional Cauchy-type lattice sum

Source: https://mathoverflow.net/questions/484259

Let $M \in M_n(\mathbb{Z})$ be an integer $n \times n$ matrix with $\det(M) \neq 0$, and let
$m_1, \dots, m_n \in \mathbb{Z}^n$ be its rows. Then the lattice sum
$$\frac{1}{\pi^n} \sum_{k \in \mathbb{Z}^n} \prod_{j=1}^n \frac{1}{1 + (m_j^T k)^2}$$
admits an explicit closed-form evaluation as a finite sum over $(\mathbb{Z} / |\det M|\mathbb{Z})^n$
of products of $\cosh(\pi (1 - 2 \{r_j\})) / \sinh(\pi)$.
-/

namespace OMA.S_mo_484259

/-- Closed-form finite-sum evaluation of the multidimensional lattice sum
`(1 / π ^ n) * ∑' k : Fin n → ℤ, ∏ j : Fin n, 1 / (1 + (m_j^T k) ^ 2)` for an invertible
integer matrix `M : Matrix (Fin n) (Fin n) ℤ`. -/
theorem main :
    ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℤ), M.det ≠ 0 →
      (1 / Real.pi ^ n) *
        (∑' k : Fin n → ℤ,
          ∏ j : Fin n, 1 / (1 + (∑ i : Fin n, (M j i : ℝ) * (k i : ℝ)) ^ 2)) =
      (1 / (M.det.natAbs : ℝ) ^ n) *
        (∑ q : Fin n → Fin M.det.natAbs,
          ∏ j : Fin n,
            Real.cosh
              (Real.pi * (1 - 2 * Int.fract
                ((∑ i : Fin n, (M.adjugate i j : ℝ) * ((q i : ℕ) : ℝ)) / (M.det : ℝ)))) /
              Real.sinh Real.pi) := by
  sorry

end OMA.S_mo_484259
