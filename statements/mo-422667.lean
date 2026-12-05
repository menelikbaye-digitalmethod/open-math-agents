import Mathlib

namespace OMA.S_mo_422667

/-- Diophantine equations — https://mathoverflow.net/questions/422667
Chemical reaction balancing gives simultaneous linear Diophantine equations:
`a e i` and `b e j` count atoms of element `e` in each reactant and product.
Positive whole-number stoichiometric coefficients exist exactly when positive
rational coefficients satisfy the same atom balances. The second conjunct
exhibits the equations for roasting pyrite, FeS₂ + O₂ → Fe₂O₃ + SO₂, and
classifies all its positive whole-number balances. -/
theorem main :
    (∀ {E L R : Type} [Fintype L] [Fintype R]
      (a : E → L → ℕ) (b : E → R → ℕ),
      (∃ x : L → ℚ, ∃ y : R → ℚ,
        (∀ i, 0 < x i) ∧ (∀ j, 0 < y j) ∧
        (∀ e, (∑ i, (a e i : ℚ) * x i) = ∑ j, (b e j : ℚ) * y j)) ↔
      (∃ x : L → ℕ, ∃ y : R → ℕ,
        (∀ i, 0 < x i) ∧ (∀ j, 0 < y j) ∧
        (∀ e, (∑ i, a e i * x i) = ∑ j, b e j * y j))) ∧
    (∀ p q r s : ℕ,
      (0 < p ∧ 0 < q ∧ 0 < r ∧ 0 < s ∧
        p = 2 * r ∧ 2 * p = s ∧ 2 * q = 3 * r + 2 * s) ↔
      ∃ k : ℕ, 0 < k ∧ p = 4 * k ∧ q = 11 * k ∧ r = 2 * k ∧ s = 8 * k) := by sorry

end OMA.S_mo_422667
