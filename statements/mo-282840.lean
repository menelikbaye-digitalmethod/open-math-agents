import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# Matrix logarithms constrained to a real span of Hermitian matrices

Source: https://mathoverflow.net/questions/282840
Credit: @thatoneguy006

The one-generator problem is the singleton case. An orthonormal eigenbasis
may vary inside each repeated eigenspace, and each diagonal phase may use
an independent integral branch of the logarithm.
-/

namespace OMA.S_mo_282840

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

theorem main :
    ∀ (n m : ℕ) (U : Mat n) (g : Fin m → Mat n),
      U.conjTranspose * U = 1 → (∀ j, (g j).IsHermitian) →
      ((∃ c : Fin m → ℝ, NormedSpace.exp (Complex.I • (∑ j, (c j : ℂ) • g j)) = U) ↔
        ∃ (Q : Mat n) (z : Fin n → ℂ) (k : Fin n → ℤ) (c : Fin m → ℝ),
          Q.conjTranspose * Q = 1 ∧ U = Q * Matrix.diagonal z * Q.conjTranspose ∧
          (∑ j, (c j : ℂ) • g j) = Q * Matrix.diagonal
            (fun j => ((Complex.arg (z j) + 2 * Real.pi * (k j : ℝ) : ℝ) : ℂ)) *
            Q.conjTranspose) := by
  sorry

end OMA.S_mo_282840
