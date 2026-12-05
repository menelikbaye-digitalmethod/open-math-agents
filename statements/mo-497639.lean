import Mathlib

/-! # Interpretation for the "adjugate quartic ring"
https://mathoverflow.net/questions/497639 -/
namespace OMA.S_mo_497639

/-- Symmetric rational matrices representing integral ternary quadratic forms. -/
def IntegralForm (A : Matrix (Fin 3) (Fin 3) ℚ) : Prop :=
  A.IsSymm ∧ (∀ i, ∃ z : ℤ, A i i = z) ∧
    ∀ i j, i ≠ j → ∃ z : ℤ, 2 * A i j = z

/-- A necessary condition for the proposed map on quartic rings with cubic
resolvent: for every pair in the Bhargava lattice the prescribed pair of
adjugates belongs to the same lattice. -/
theorem main : ∀ A B : Matrix (Fin 3) (Fin 3) ℚ,
    IntegralForm A → IntegralForm B → IntegralForm A.adjugate ∧ IntegralForm B.adjugate := by
  sorry

end OMA.S_mo_497639
