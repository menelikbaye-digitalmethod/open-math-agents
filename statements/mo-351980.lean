import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Minimizing the largest eigenvalue of random matrices

Source: https://mathoverflow.net/questions/351980

In dimension `n + 2`, the sample contains one independent standard normal variable per
upper-triangular entry. The first diagonal entry is sampled separately, and reflection
across the diagonal fills in the lower-triangular entries. The Rayleigh maximum over the
real Euclidean unit sphere gives the largest eigenvalue of each symmetric matrix.

The question asks for a choice of trace-zero diagonal correction depending on the sampled
matrix. The probability of a strict decrease from the uncorrected largest eigenvalue must
tend to one as the dimension grows. The index `n` ranges over all dimensions at least two.
-/

namespace OMA.S_mo_351980

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Matrix Topology

noncomputable section

abbrev Entry (n : ℕ) :=
  {p : Fin (n + 2) × Fin (n + 2) // p.1 ≤ p.2 ∧ p.2 ≠ 0}

abbrev Sample (n : ℕ) := (Entry n → ℝ) × ℝ

def sampleLaw (n : ℕ) : Measure (Sample n) :=
  (Measure.pi (fun _ : Entry n => gaussianReal 0 1)).prod (gaussianReal 0 1)

def otherEntries (n : ℕ) (b : Entry n → ℝ) : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
  fun i j => if h : max i j ≠ 0 then b ⟨(min i j, max i j), min_le_max, h⟩ else 0

def firstCoordinate (n : ℕ) (i : Fin (n + 2)) : ℝ :=
  if i = 0 then 1 else 0

def sampleMatrix (n : ℕ) (a : Sample n) : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
  otherEntries n a.1 + a.2 • Matrix.diagonal (firstCoordinate n)

def quadraticForm {n : ℕ} (A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ)
    (v : EuclideanSpace ℝ (Fin (n + 2))) : ℝ :=
  WithLp.ofLp v ⬝ᵥ (A *ᵥ WithLp.ofLp v)

def largestEigenvalue {n : ℕ} (A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) : ℝ :=
  sSup (quadraticForm A '' Metric.sphere 0 1)

theorem main :
    ∃ u : (n : ℕ) → Sample n → Fin (n + 2) → ℝ,
      (∀ n, Measurable (u n)) ∧
      (∀ n a, ∑ i, u n a i = 0) ∧
      Tendsto (fun n => sampleLaw n {a |
        largestEigenvalue (sampleMatrix n a - Matrix.diagonal (u n a)) <
          largestEigenvalue (sampleMatrix n a)}) atTop (𝓝 (1 : ℝ≥0∞)) := by sorry

end
end OMA.S_mo_351980
