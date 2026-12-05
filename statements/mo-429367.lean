import Mathlib

/-! Source: https://mathoverflow.net/questions/429367 -/

namespace OMA.S_mo_429367

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

/-- A polynomial form of Jacobi's formula including the determinant of the
matrix derivative. All three quantities are coefficients of the determinant
along the affine tangent to the matrix curve. -/
theorem main : ∀ (n : ℕ) (A : ℝ → Mat n) (B : Mat n) (t : ℝ),
    (∀ i j, HasDerivAt (fun s => A s i j) (B i j) t) →
    ∃ P : Polynomial ℝ,
      (∀ u : ℝ, P.eval u = (A t + u • B).det) ∧
      P.coeff 0 = (A t).det ∧
      P.coeff 1 = deriv (fun s => (A s).det) t ∧ P.coeff n = B.det := by sorry

end OMA.S_mo_429367
