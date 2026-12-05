import Mathlib

/-! Source: https://mathoverflow.net/questions/286922 -/

namespace OMA.S_mo_286922

open MvPolynomial

/-- Without identifying scalar multiples, three colors of irreducible polynomials of degree at most two admit unbounded transcendence degree. -/
theorem main : ∀ n : ℕ, ∃ F : Fin 3 → Finset (MvPolynomial (Fin n) ℂ),
    (∀ i P, P ∈ F i → Irreducible P ∧ P.totalDegree ≤ 2) ∧
    (∀ P, ¬ (P ∈ F 0 ∧ P ∈ F 1 ∧ P ∈ F 2)) ∧
    (∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
      ∀ P ∈ F i, ∀ Q ∈ F j, ∃ R ∈ F k,
        ∀ x : Fin n → ℂ, eval x P = 0 → eval x Q = 0 → eval x R = 0) ∧
    ∃ x : Fin n → MvPolynomial (Fin n) ℂ,
      AlgebraicIndependent ℂ x ∧ ∀ i, ∃ j, x i ∈ F j := by sorry

end OMA.S_mo_286922
