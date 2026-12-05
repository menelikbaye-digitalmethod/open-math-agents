import Mathlib

/-!
# Matrices with almost constant coefficient have a simple eigenvalue

Source: https://mathoverflow.net/questions/253198 (Benoît Kloeckner, 27 October 2016).
Credit: @Andyi955

Let `L = (l_{ij})` be an `n × n` real matrix (`n ≥ 1`) with almost constant coefficients, in the
sense that for some `c ≠ 0`, every row `i` satisfies
`(1 / n) * ∑ k, |L i k - c| ≤ |c| / 6`.

The question notes that such a matrix must have a simple eigenvalue, and asks for a direct
explanation (and whether under a slightly stronger bound the eigenvalue and its eigenvector are
positive, in connection with a perturbation proof of the Perron-Frobenius theorem).

## Encoding

* We work with an `n × n` real matrix `L : Matrix (Fin n) (Fin n) ℝ` with `0 < n` (for `n = 0`,
  the characteristic polynomial is `1` and has no roots) and `c : ℝ` with `c ≠ 0` (for `c = 0`,
  the row bound forces `L = 0`, which has no simple eigenvalue when `n ≥ 2`).
* A real eigenvalue `μ` is simple iff `L.charpoly.IsRoot μ` and `L.charpoly.rootMultiplicity μ = 1`.
* We also record that when `0 < c`, the simple eigenvalue `μ` is strictly positive (`0 < μ`), and
  in all cases (`c ≠ 0`) it admits a strictly positive eigenvector `v : Fin n → ℝ` with
  `∀ i, 0 < v i` and `L.mulVec v = μ • v` (already under the exact bound `|c| / 6`).
-/

namespace OMA.S_mo_253198

/-- **MathOverflow #253198**: Every `n × n` real matrix `L` (`n ≥ 1`) whose rows satisfy
`(1 / n) * ∑ k, |L i k - c| ≤ |c| / 6` for some `c ≠ 0` has a simple real eigenvalue `μ`,
which is positive when `0 < c` and admits a strictly positive eigenvector. -/
theorem main :
    ∀ (n : ℕ) (_ : 0 < n) (L : Matrix (Fin n) (Fin n) ℝ) (c : ℝ),
      c ≠ 0 →
      (∀ i : Fin n, (1 / (n : ℝ)) * ∑ k : Fin n, |L i k - c| ≤ |c| / 6) →
      ∃ μ : ℝ,
        L.charpoly.IsRoot μ ∧
        L.charpoly.rootMultiplicity μ = 1 ∧
        (0 < c → 0 < μ) ∧
        ∃ v : Fin n → ℝ, (∀ i : Fin n, 0 < v i) ∧ L.mulVec v = μ • v := by
  sorry

end OMA.S_mo_253198
