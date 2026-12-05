import Mathlib

/-!
# Recovering the parameter of a reciprocal Eulerian polynomial factorization

Source: https://mathoverflow.net/questions/217725

Recover x from the reciprocal pairs of factors of
(1 − q)^(2n+2) − x² q P_(2n+1)(q).

Formalization notes

* The polynomials called Euler polynomials in the question are the Eulerian
  polynomials. Applying q d/dq to the defining rational function gives the
  recurrence P_(r+1) = (1 + r q) P_r + q (1 − q) P'_r, with P₀ = 1.
* The factorization in the question is given as a hypothesis with n+1 pairs
  and nonzero ζⱼ, so all reciprocals exist.
* The polynomial determines x up to sign. The theorem recovers x² from the
  sum and the product of ζⱼ + ζⱼ⁻¹ − 2 and gives a formula using any single
  ζⱼ. The denominator in the single-root formula is nonzero.
-/

open Polynomial

namespace OMA.S_mo_217725

/-- Eulerian polynomials in the normalization of the question. -/
noncomputable def eulerian : ℕ → Polynomial ℂ
  | 0 => 1
  | r + 1 =>
    (1 + C (r : ℂ) * X) * eulerian r +
      X * (1 - X) * (eulerian r).derivative

theorem main : ∀ (n : ℕ) (x : ℂ) (ζ : Fin (n + 1) → ℂ),
    (∀ j, ζ j ≠ 0) →
    (1 - X) ^ (2 * n + 2) - C (x ^ 2) * X * eulerian (2 * n + 1) =
      (∏ j, (1 - C (ζ j) * X) * (1 - C (ζ j)⁻¹ * X)) →
    x ^ 2 = ∑ j, (ζ j + (ζ j)⁻¹ - 2) ∧
    x ^ 2 = (-1 : ℂ) ^ n * (∏ j, (ζ j + (ζ j)⁻¹ - 2)) / ((2 * n + 1).factorial : ℂ) ∧
    ∀ j, ζ j * (eulerian (2 * n + 1)).eval (ζ j) ≠ 0 ∧
      x ^ 2 = (1 - ζ j) ^ (2 * n + 2) / (ζ j * (eulerian (2 * n + 1)).eval (ζ j)) := by
  sorry

end OMA.S_mo_217725
