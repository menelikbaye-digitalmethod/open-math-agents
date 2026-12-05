import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

namespace OMA.S_arxiv_1809_04186

open Matrix

def seifertMatrix (n m k : ℚ) : Matrix (Fin 2) (Fin 2) ℚ :=
  !![n, m; m - 1, k]

/-- The genus-one calculation in Section 5.2.1 of Hedden and Pinzón-Caicedo.
In the Alexander-trivial case the inverse of the symmetrized Seifert
matrix gives the framed lift linking form, using the convention of (7).
When the diagonal entries are nonzero, its zero set is the union of
the two stated rational lines. Integral linking vectors embed in these lines. -/
theorem main : ∀ (n m k : ℚ), n * k = m * (m - 1) →
    let V := seifertMatrix n m k
    let A := V + V.transpose
    A⁻¹ = -!![2 * k, 1 - 2 * m; 1 - 2 * m, 2 * n] ∧
      ∀ x y : ℚ, let v : Fin 2 → ℚ := ![x, y]
        let linking := -(v ⬝ᵥ (A⁻¹ *ᵥ v))
        linking = 2 * (k * x ^ 2 + (1 - 2 * m) * x * y + n * y ^ 2) ∧
          (n ≠ 0 → k ≠ 0 →
            (linking = 0 ↔ k * x = m * y ∨ k * x = (m - 1) * y)) := by
  sorry

end OMA.S_arxiv_1809_04186
