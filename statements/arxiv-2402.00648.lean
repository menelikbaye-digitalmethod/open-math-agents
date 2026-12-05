import Mathlib

/-!
# Euclidean distance degree for Möbius alignment

Source: https://arxiv.org/html/2402.00648, Conjecture 7.6(1).

For generic real input and target coordinates, count the complex critical
Möbius transformations of the sum of squared residuals. Matrices are
normalized by scaling their first nonzero coefficient to one. The critical
equations differentiate the rational evaluation in every matrix direction;
the scaling direction already has derivative zero.
-/

namespace OMA.S_arxiv_2402_00648

open scoped BigOperators

def IsCritical {n : ℕ} (X y : Fin n → ℝ) (m : Fin 4 → ℂ) : Prop :=
  let numerator := fun i => m 0 * (X i : ℂ) + m 1
  let denominator := fun i => m 2 * (X i : ℂ) + m 3
  (∃ j, m j = 1 ∧ ∀ k < j, m k = 0) ∧
    m 0 * m 3 ≠ m 1 * m 2 ∧
    (∀ i, denominator i ≠ 0) ∧
    ∀ v : Fin 4 → ℂ,
      ∑ i : Fin n, (numerator i / denominator i - (y i : ℂ)) *
        (((v 0 * (X i : ℂ) + v 1) * denominator i -
          numerator i * (v 2 * (X i : ℂ) + v 3)) / denominator i ^ 2) = 0

theorem main :
    ∀ n : ℕ, 4 ≤ n →
      ∃ p : MvPolynomial (Fin n ⊕ Fin n) ℝ, p ≠ 0 ∧
        ∀ X y : Fin n → ℝ, p.eval (Sum.elim X y) ≠ 0 → Function.Injective X →
          Nonempty ({m : Fin 4 → ℂ // IsCritical X y m} ≃ Fin (3 * n - 8)) := by
  sorry

end OMA.S_arxiv_2402_00648
