import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Subadditive
import Mathlib.Analysis.SpecificLimits.Basic

open scoped BigOperators ComplexOrder Topology
open Filter

namespace OMA.S_mo_383725

/-- The logarithm of the finite partition function of a Hermitian exponent matrix. -/
noncomputable def logPartition {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (hA : A.IsHermitian) : ℝ :=
  Real.log (∑ i, Real.exp (hA.eigenvalues i))

/--
The finite log partition function changes by at most the size of a two-sided scalar
perturbation in Hermitian order. A sequence of log partition functions with uniformly
bounded defect under concatenation has a pressure limit, with error at most the defect
divided by chain length. These bounds apply to the nearest-neighbor quantum chains of
MathOverflow 383725 by cutting one interaction.
-/
theorem main :
    (∀ (n : ℕ) (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
      (hA : A.IsHermitian) (hB : B.IsHermitian) (C : ℝ),
      ((C : ℂ) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) + B - A).PosSemidef →
      ((C : ℂ) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) + A - B).PosSemidef →
      |logPartition hA - logPartition hB| ≤ C) ∧
    (∀ (a : ℕ → ℝ) (C : ℝ), a 0 = 0 → 0 ≤ C →
      (∀ m n, |a (m + n) - a m - a n| ≤ C) →
      ∃ p : ℝ, Tendsto (fun n : ℕ => a n / (n : ℝ)) atTop (𝓝 p) ∧
        ∀ n : ℕ, 0 < n → |a n / (n : ℝ) - p| ≤ C / (n : ℝ)) := by
  sorry

end OMA.S_mo_383725
