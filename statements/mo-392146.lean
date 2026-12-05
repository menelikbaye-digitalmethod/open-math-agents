import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Real.Basic

/-!
# A bounded search for a singular binary row choice

Source: https://mathoverflow.net/questions/392146 (Tippisum).
Credit: @davidNbreslauer

Interpret the question's random coefficient model as independent uniform entries of
the two input matrices over a prime field. An input consists of the complete pair
(A,B). For a binary assignment, row i is A_i or A_i + B_i as in the question.
In dimension n+1, fix any p distinct assignments before seeing the input, and
return the first one whose matrix has determinant zero. At least a third of inputs
give a successful return. This is an average-case guarantee over inputs, with
at most p determinant tests. Such a family of assignments exists whenever
p ≤ 2^(n+1). In the regime n+1 of order (log p)^2 this uses exp(O(sqrt(n+1)))
tests, each taking polynomially many field operations.
-/

namespace OMA.S_mo_392146

open scoped BigOperators Classical

abbrev Assignment (n : ℕ) := Fin (n+1) → Bool
abbrev Input (p n : ℕ) := Matrix (Fin (n+1)) (Fin (n+1)) (ZMod p) ×
  Matrix (Fin (n+1)) (Fin (n+1)) (ZMod p)

/-- The rowwise matrix A + diag(x) B. -/
def selected {p n : ℕ} (D : Input p n) (x : Assignment n) :
    Matrix (Fin (n+1)) (Fin (n+1)) (ZMod p) :=
  fun i j => D.1 i j + if x i then D.2 i j else 0

/-- Uniform input probability of finding a singular matrix in the specified search. -/
noncomputable def success {p n : ℕ} [Fact p.Prime] (S : Finset (Assignment n)) : ℝ :=
  (∑ D : Input p n, if ∃ x ∈ S, (selected D x).det = 0 then (1:ℝ) else 0) /
    (Fintype.card (Input p n) : ℝ)

theorem main :
    ∀ (p n : ℕ) [Fact p.Prime], p ≤ 2^(n+1) →
      (∃ S : Finset (Assignment n), S.card = p) ∧
      ∀ S : Finset (Assignment n), S.card = p → (1/3 : ℝ) ≤ success (p := p) S := by
  sorry

end OMA.S_mo_392146
