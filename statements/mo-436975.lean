import Mathlib

/-! Source: https://mathoverflow.net/questions/436975 -/

namespace OMA.S_mo_436975

open Polynomial

/-- A Hermitian determinantal locus can be cut out by the low coefficients of the characteristic polynomial. Rank at most r means the coefficients below degree n minus r all vanish. -/
theorem main : ∀ (n r : ℕ) (A : Matrix (Fin n) (Fin n) ℂ), A.IsHermitian →
  (A.rank ≤ r ↔ ∀ j < n - r, A.charpoly.coeff j = 0) := by sorry

end OMA.S_mo_436975
