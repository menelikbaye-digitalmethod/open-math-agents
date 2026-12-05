import Mathlib.Algebra.Star.Unitary
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Order.LiminfLimsup

/-!
# Probability distribution function for singular value sum of Gaussian random matrix

Source: https://mathoverflow.net/questions/146193

The matrix entries are independent real Gaussians of common mean and variance. The matrix
size is arbitrary. The singular-value sum is the trace norm, represented by its orthogonal
variational formula `sup_Q trace(Qᵀ X)`. For an SVD `X = U diag(s) Vᵀ`, each diagonal entry
of `Vᵀ Qᵀ U` is at most one. Hence the pairing is at most `sum s`, and `Q = U Vᵀ` attains it.

At grid level `k`, put `d = k+1`. In each entry, use the half-open cells
`[z/d,(z+1)/d)` for integers `-d² ≤ z ≤ d²`. Keep a cell if its lower corner has
trace norm at most the threshold plus `n²/d`. The summand for a kept cell is the product
of the one-dimensional Gaussian masses of its entry intervals, given by the Gaussian
density integrals when the variance is positive. The finite sums converge to the CDF at
every real threshold.
-/

namespace OMA.S_mo_146193

open MeasureTheory Filter
open scoped BigOperators ENNReal NNReal

abbrev Entry (n : ℕ) := Fin n × Fin n

abbrev Orthogonal (n : ℕ) := unitary (Matrix (Fin n) (Fin n) ℝ)

def asMatrix {n : ℕ} (x : Entry n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => x (i, j)

def tracePairing {n : ℕ} (q : Orthogonal n) (x : Entry n → ℝ) : ℝ :=
  (star q.val * asMatrix x).trace

noncomputable def singularSum {n : ℕ} (x : Entry n → ℝ) : ℝ :=
  ⨆ q : Orthogonal n, tracePairing q x

noncomputable def gaussianDensity (μ : ℝ) (v : ℝ≥0) (x : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(x - μ) ^ 2 / (2 * v))

noncomputable def gaussianLaw (μ : ℝ) (v : ℝ≥0) : Measure ℝ :=
  if v = 0 then Measure.dirac μ
  else volume.withDensity fun x => ENNReal.ofReal (gaussianDensity μ v x)

noncomputable def entryLaw (n : ℕ) (μ : ℝ) (v : ℝ≥0) : Measure (Entry n → ℝ) :=
  Measure.pi fun _ => gaussianLaw μ v

noncomputable def grid (n k : ℕ) : Finset (Entry n → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-((k : ℤ) + 1) ^ 2) (((k : ℤ) + 1) ^ 2)

noncomputable def corner {n : ℕ} (k : ℕ) (z : Entry n → ℤ) : Entry n → ℝ :=
  fun i => (z i : ℝ) / ((k : ℝ) + 1)

noncomputable def interval (k : ℕ) (a : ℤ) : Set ℝ :=
  Set.Ico ((a : ℝ) / ((k : ℝ) + 1)) (((a : ℝ) + 1) / ((k : ℝ) + 1))

noncomputable def slack (n k : ℕ) : ℝ := (n : ℝ) ^ 2 / ((k : ℝ) + 1)

noncomputable def gridWeight {n : ℕ} (t : ℝ) (k : ℕ) (z : Entry n → ℤ) : ℝ≥0∞ :=
  if singularSum (corner k z) ≤ t + slack n k then 1 else 0

noncomputable def gridSum (n : ℕ) (μ : ℝ) (v : ℝ≥0) (t : ℝ) (k : ℕ) : ℝ≥0∞ :=
  ∑ z ∈ grid n k, gridWeight t k z * ∏ i, gaussianLaw μ v (interval k (z i))

theorem main :
    ∀ (n : ℕ) (μ : ℝ) (v : ℝ≥0) (t : ℝ),
      ((entryLaw n μ v).map singularSum).real (Set.Iic t) =
        (liminf (gridSum n μ v t) atTop).toReal := by sorry

end OMA.S_mo_146193
