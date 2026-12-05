import Mathlib

/-!
# Positive orthant probability for a product of two independent Gaussian matrices

Source: https://mathoverflow.net/questions/249969 (Daniel Soudry, 2016, CC BY-SA).
Credit: @mariebks

The requested quantity is the greatest exponent giving a strictly negative limit. We use
the extended real line so that a limit of minus infinity is strictly negative. The dimensions
are positive integers and satisfy the exact proportionality in the question. We only ask for
the maximum when arbitrarily large triples with those proportions exist.
-/

namespace OMA.S_mo_249969

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

/-- Joint law of all the entries of one standard Gaussian matrix, indexed by pairs. -/
noncomputable def matrixLaw (m n : ℕ) : Measure ((Fin m × Fin n) → ℝ) :=
  Measure.pi (fun _ => gaussianReal 0 1)

/-- Probability that all entries of the matrix product are strictly positive. -/
noncomputable def orthantProbability (m n k : ℕ) : ℝ :=
  ((matrixLaw m n).prod (matrixLaw n k)).real
    {Z | ∀ (i : Fin m) (j : Fin k), 0 < ∑ t : Fin n, Z.1 (i,t) * Z.2 (t,j)}

/-- Triples (m,n,k) in the specified proportions with the middle dimension tending to infinity. -/
def dimensionFilter (α β : ℝ) : Filter (ℕ × ℕ × ℕ) :=
  comap (fun d => d.2.1) atTop ⊓
    𝓟 {d | 0 < d.1 ∧ 0 < d.2.1 ∧ 0 < d.2.2 ∧
      α * (d.1 : ℝ) = (d.2.1 : ℝ) ∧ β * (d.2.2 : ℝ) = (d.2.1 : ℝ)}

/-- Admissible exponents for the normalized base-two logarithm of the orthant probability. -/
noncomputable def exponents (α β : ℝ) : Set ℝ :=
  {r | 1 < r ∧ ∃ L : EReal, L < 0 ∧
    Tendsto (fun d : ℕ × ℕ × ℕ =>
      ((Real.logb 2 (orthantProbability d.1 d.2.1 d.2.2) / (d.2.1 : ℝ) ^ r : ℝ) : EReal))
      (dimensionFilter α β) (𝓝 L)}

/-- Find the largest exponent requested in the question for each feasible pair of aspect ratios. -/
theorem main : ∀ α β : ℝ, 0 < α → 0 < β → (dimensionFilter α β).NeBot →
    ∃ r : ℝ, IsGreatest (exponents α β) r := by
  sorry

end OMA.S_mo_249969
