import Mathlib.Data.Matrix.Block
import Mathlib.Data.Real.Basic

/-!
# Pre-Symplectic Mapping

Source: https://mathoverflow.net/questions/462624 (2024).
Credit: @yhay81

The question takes the pre-symplectic form
`Ω = [[0, 0, 0], [0, 0, -I], [0, I, 0]]` (blocks of sizes `1, n, n`) and asks, for example,
whether the matrix `M = [[1, 0, 0], [a, I, B], [0, 0, I]]` (with `a` an `n × 1` column and `B`
an `n × n` matrix) preserves pre-symplecticity, i.e. satisfies `Mᵀ Ω M = Ω`.

Stated here: the answer to that example, for real entries: `Mᵀ Ω M = Ω` holds if and only if
`a = 0` and `B` is symmetric. The block of size `1` is indexed by `Unit` and the two blocks of
size `n` by `Fin n ⊕ Fin n`.

Not stated here: the conceptual question of what the right definition of a pre-symplectic
matrix is (for instance, preserving only the lower-right symplectic block).
-/

namespace OMA.S_mo_462624

/-- `Ω = [[0, 0, 0], [0, 0, -I], [0, I, 0]]`. -/
def Ω (n : ℕ) : Matrix (Unit ⊕ (Fin n ⊕ Fin n)) (Unit ⊕ (Fin n ⊕ Fin n)) ℝ :=
  Matrix.fromBlocks 0 0 0 (Matrix.fromBlocks 0 (-1) 1 0)

/-- `M = [[1, 0, 0], [a, I, B], [0, 0, I]]`. -/
def M (n : ℕ) (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Unit ⊕ (Fin n ⊕ Fin n)) (Unit ⊕ (Fin n ⊕ Fin n)) ℝ :=
  Matrix.fromBlocks 1 0 (Matrix.of fun i _ => Sum.elim a 0 i) (Matrix.fromBlocks 1 B 0 1)

/-- `Mᵀ Ω M = Ω` exactly when `a = 0` and `B` is symmetric. -/
theorem main :
    ∀ (n : ℕ) (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ),
      (M n a B).transpose * Ω n * M n a B = Ω n ↔ a = 0 ∧ B.transpose = B := by
  sorry

end OMA.S_mo_462624
