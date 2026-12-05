import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace OMA.S_arxiv_2307_06069

/-- The matrix identity in the proof of Lemma 7.4, for the two matrices
in the indicated basis of each even tensor factor. -/
theorem main :
    ∀ m : ℕ,
    (!![1, 2; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) ^ m *
      !![0, 2; -1 / 2, 0] = !![-(m : ℂ), 2; -1 / 2, 0] := by
  sorry

end OMA.S_arxiv_2307_06069
