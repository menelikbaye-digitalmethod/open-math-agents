import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Real.Basic

/-!
Source: https://mathoverflow.net/questions/343338

For independent Bernoulli variables, the coefficient of X^k in the product
of the factors (1 - p_i) + p_i X is the probability of exactly k successes.
-/
namespace OMA.S_mo_343338

open Polynomial
open scoped Polynomial

noncomputable def bernoulliFactor (q : ℝ) : ℝ[X] := C (1 - q) + C q * X

noncomputable def distribution {n : ℕ} (ps : Fin n → ℝ) : ℝ[X] :=
  ∏ i, bernoulliFactor (ps i)

theorem main : ∀ (n k : ℕ) (ps : Fin n → ℝ) (p c : ℝ),
    0 < k → 0 < p → p < 1 → 1 < c →
    (∀ i, 0 ≤ ps i ∧ ps i < p) →
    (k : ℝ) = c * p * n / (1 - p) →
    (distribution ps).coeff k /
      (∑ j ∈ Finset.range k, (distribution ps).coeff j) ≤ 1 / c := by sorry

end OMA.S_mo_343338
