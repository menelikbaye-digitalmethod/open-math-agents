import Mathlib

/-!
# Hölder inequality inside trace

Source: https://mathoverflow.net/questions/418748
Credit: @Andyi955

MathOverflow question 418748 (March 2022) asks: given positive semidefinite matrices
`A_1, ..., A_n` and `B_1, ..., B_n` of the same dimension and conjugate exponents
`1 / p + 1 / q = 1`, does the trace Hölder inequality

  tr(∑ j, A_j * B_j) ≤ tr((∑ j, A_j ^ p) ^ (1 / p) * (∑ j, B_j ^ q) ^ (1 / q))

hold? (The question also specifically highlights the case `p = q = 2`, which is included.)

## Encoding

* Positive semidefinite matrices are complex Hermitian positive semidefinite matrices
  `Matrix (Fin d) (Fin d) ℂ` satisfying `Matrix.PosSemidef`, which strictly generalizes real
  symmetric positive semidefinite matrices.
* Matrix real powers `M ^ r` are Mathlib's canonical continuous functional calculus powers
  `CFC.rpow M r` (with `open scoped MatrixOrder`), which agree with spectral powers
  `U * diagonal (λ_i ^ r) * Uᴴ` for positive semidefinite matrices.
* The inequality on traces uses Mathlib's `ComplexOrder` (`z ≤ w ↔ z.re ≤ w.re ∧ z.im = w.im`);
  since the trace of a product of positive semidefinite matrices is real and nonnegative, both
  sides have zero imaginary part and the inequality compares their real values.
* Conjugate exponents satisfy `1 < p`, `1 < q`, and `1 / p + 1 / q = 1`.
-/

namespace OMA.S_mo_418748

open scoped ComplexOrder MatrixOrder

/-- **MathOverflow 418748 (Hölder inequality inside trace).** For positive semidefinite matrices
`A_1, ..., A_n` and `B_1, ..., B_n` of dimension `d` and conjugate exponents `p, q > 1` with
`1 / p + 1 / q = 1`,
`tr(∑ j, A_j B_j) ≤ tr((∑ j, A_j^p)^(1/p) (∑ j, B_j^q)^(1/q))`. -/
theorem main :
    ∀ (d n : ℕ) (p q : ℝ), 1 < p → 1 < q → 1 / p + 1 / q = 1 →
      ∀ (A B : Fin n → Matrix (Fin d) (Fin d) ℂ),
        (∀ j, (A j).PosSemidef) → (∀ j, (B j).PosSemidef) →
        Matrix.trace (∑ j, A j * B j) ≤
          Matrix.trace (CFC.rpow (∑ j, CFC.rpow (A j) p) (1 / p) *
                        CFC.rpow (∑ j, CFC.rpow (B j) q) (1 / q)) := by
  sorry

end OMA.S_mo_418748
