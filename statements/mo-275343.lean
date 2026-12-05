import Mathlib

/-!
# Even line sizes obstruct a unimodular incidence matrix

For a nonempty square incidence matrix as in the question, if every line
contains an even number of points, its determinant is neither 1 nor -1.
The theorem proves the stronger statement for any integer matrix whose
column sums are all even, without requiring its entries to be 0 or 1.

Source: https://mathoverflow.net/questions/275343
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_275343

theorem main : ∀ n : ℕ, 0 < n → ∀ A : Matrix (Fin n) (Fin n) ℤ,
    (∀ j, Even (∑ i : Fin n, A i j)) → A.det ≠ 1 ∧ A.det ≠ -1 := by sorry

end OMA.S_mo_275343