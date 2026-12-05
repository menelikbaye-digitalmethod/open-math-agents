import Mathlib

/-! Source: https://mathoverflow.net/questions/165165 -/

namespace OMA.S_mo_165165

open MvPolynomial
open scoped BigOperators

/-- The canonical harmonic components include their scalar coefficients.
Already in two dimensions and degree two, prescribed nonnegative values
of these components at the first coordinate vector need not come from a
sum of squares. -/
theorem main :
    ¬ (∀ (d k : ℕ) (hd : 0 < d) (a : Fin (k + 1) → ℝ), (∀ i, 0 ≤ a i) →
      ∃ (h : Fin (k + 1) → MvPolynomial (Fin d) ℝ) (q : List (MvPolynomial (Fin d) ℝ)),
        (∀ i, (h i).IsHomogeneous (2 * i.val)) ∧
        (∀ i, (∑ j, pderiv j (pderiv j (h i))) = 0) ∧
        (∀ i, eval (Pi.single ⟨0, hd⟩ 1) (h i) = a i) ∧
        (∑ i, (∑ j : Fin d, X j ^ 2) ^ (k - i.val) * h i) =
          (q.map fun p => p ^ 2).sum) := by sorry

end OMA.S_mo_165165
