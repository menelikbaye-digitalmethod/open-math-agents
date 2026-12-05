import Mathlib

open Matrix
open scoped Kronecker

namespace OMA.S_mo_436713

/-- Simultaneous triangularization with nonnegative diagonals is sufficient
for nonnegative traces of all real matrix words. Another sufficient
construction is to take Kronecker products of arbitrary complex matrices
with their entrywise conjugates. -/
theorem main :
    (∀ (m n : ℕ) (A : Fin m → Matrix (Fin n) (Fin n) ℝ)
      (P : (Matrix (Fin n) (Fin n) ℝ)ˣ),
      (∀ i, BlockTriangular ((P : Matrix _ _ ℝ) * A i * (↑(P⁻¹) : Matrix (Fin n) (Fin n) ℝ)) id ∧
        ∀ j, 0 ≤ (((P : Matrix (Fin n) (Fin n) ℝ) * A i * (↑(P⁻¹) : Matrix (Fin n) (Fin n) ℝ)) : Matrix (Fin n) (Fin n) ℝ) j j) →
      ∀ w : List (Fin m), 0 ≤ ((w.map A).prod).trace) ∧
    (∀ (m n : ℕ) (A : Fin m → Matrix (Fin n) (Fin n) ℂ) (w : List (Fin m)),
      let z := ((w.map fun i => A i ⊗ₖ (A i).map star).prod).trace
      z.im = 0 ∧ 0 ≤ z.re) := by
  sorry

end OMA.S_mo_436713
