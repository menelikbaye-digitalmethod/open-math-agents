import Mathlib

/-! Source: https://mathoverflow.net/questions/259813 -/

open Matrix Unitary

namespace OMA.S_mo_259813

/-- The normalized trace of a product has canonical eigenbasis weights.
Also, deleting the off-diagonal entries of B in an orthonormal eigenbasis
of A gives a positive definite matrix commuting with A and preserves
the trace of the product exactly. These identities do not require
entrywise nonnegativity. -/
theorem main : ∀ (n : Type) [Fintype n] [DecidableEq n] [Nonempty n]
    (A B : Matrix n n ℝ) (hA : A.PosDef) (hB : B.PosDef),
    let U := hB.isHermitian.eigenvectorUnitary
    let w := fun i => (conjStarAlgAut ℝ _ (star U) A) i i / A.trace
    (∀ i, 0 < w i) ∧ (∑ i, w i) = 1 ∧
      (A * B).trace / A.trace = ∑ i, w i * hB.isHermitian.eigenvalues i ∧
      (∃ B' : Matrix n n ℝ, B'.PosDef ∧ A * B' = B' * A ∧
        (A * B').trace = (A * B).trace) := by sorry

end OMA.S_mo_259813
