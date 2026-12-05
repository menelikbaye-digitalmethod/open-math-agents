import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# An elementary proof of Davies' inequality

Source: https://mathoverflow.net/questions/361164

The Schatten (p)-norm of a complex matrix is the (ell^p)-norm of its singular
values, which are the nonnegative square roots of the eigenvalues of (A^*A),
counted with multiplicity. The theorem asks for one absolute constant for all
positive matrix sizes, all positive diagonal data and all real (p>1).
The matrix-analytic requirement of the question is addressed by the proof
through operators on finite-dimensional matrix spaces.
-/

namespace OMA.S_mo_361164

open Matrix
open scoped BigOperators

/-- The finite-dimensional Schatten norm, evaluated at the exponent in the question. -/
noncomputable def schatten {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (A : Matrix ι ι ℂ) : ℝ :=
  (∑ i, (Real.sqrt ((isHermitian_conjTranspose_mul_self A).eigenvalues i)) ^ p) ^ (1 / p)

/-- Davies' Schur multiplier with the positive row and column parameters (a,b). -/
noncomputable def davies {n : ℕ} (a b : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => ((a i - b j) / (a i + b j) : ℝ) * A i j

theorem main :
    ∃ c : ℝ, 1 ≤ c ∧
      ∀ (n : ℕ) (_ : 0 < n) (a b : Fin n → ℝ)
        (_ : ∀ i, 0 < a i) (_ : ∀ j, 0 < b j)
        (A : Matrix (Fin n) (Fin n) ℂ) (p : ℝ), 1 < p →
        schatten p (davies a b A) ≤ (if 2 ≤ p then c * p else c * p / (p - 1)) * schatten p A := by
  sorry

end OMA.S_mo_361164
