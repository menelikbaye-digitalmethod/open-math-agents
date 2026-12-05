import Mathlib

/-!
# Logarithmic bound for the triangular solution of L M + M U = I

Source: https://mathoverflow.net/questions/387302
Credit: Sudharsan Rajendiran

Let M = I + A with A a real skew-symmetric n × n matrix of spectral norm < 1. The asker solves
L M + M U = I with L strictly lower triangular and U upper triangular, and asks whether numerical
tests suggesting a bound ‖L‖ + ‖U‖ ≤ C log n (spectral norms) are correct. We state the
suggested bound: there is an absolute constant C such that this holds for every n ≥ 2.

Formalisation conventions.
* The spectral norm of a matrix is the operator norm of the associated continuous linear map on
  Euclidean space (`Matrix.toEuclideanCLM`).
* The asker speaks of the solution (the associated linear system is square, n² unknowns and n²
  equations, and is nonsingular in numerical tests); we require the bound for every solution.
* We take n ≥ 2, since log 1 = 0 while for n = 1 the solution U = 1/2 is nonzero.
-/

namespace OMA.S_mo_387302

/-- Spectral (operator 2-) norm of a real square matrix. -/
noncomputable def specNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) A‖

theorem main :
    ∃ C : ℝ, ∀ (n : ℕ), 2 ≤ n →
      ∀ (A L U : Matrix (Fin n) (Fin n) ℝ),
        A.transpose = -A → specNorm A < 1 →
        (∀ i j, i ≤ j → L i j = 0) → (∀ i j, j < i → U i j = 0) →
        L * (1 + A) + (1 + A) * U = 1 →
        specNorm L + specNorm U ≤ C * Real.log n := by
  sorry

end OMA.S_mo_387302
