import Mathlib

/-! Source: https://mathoverflow.net/questions/454235 -/

open Matrix
open scoped ComplexOrder

namespace OMA.S_mo_454235

/-- Let A i be the matrix slice imposing the homogeneous constraints on
row i. A unitary solution exists exactly when the identity can be written
as a sum of rank-at-most-one positive semidefinite matrices annihilating
the corresponding slices on the right. -/
theorem main : ∀ (n : ℕ) (A : Fin n → Matrix (Fin n) (Fin n) ℂ),
    (∃ U : Matrix (Fin n) (Fin n) ℂ, Uᴴ * U = 1 ∧ ∀ i, U i ᵥ* A i = 0) ↔
    (∃ P : Fin n → Matrix (Fin n) (Fin n) ℂ,
      (∀ i, (P i).PosSemidef ∧ (P i).rank ≤ 1 ∧ P i * A i = 0) ∧
      ∑ i, P i = 1) := by sorry

end OMA.S_mo_454235
