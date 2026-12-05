import Mathlib

/-!
# Ratio of the two largest chi-square observations

Source: https://mathoverflow.net/questions/253068

The final question asks for two-sided comparison with 1/log n with high
probability. We state that comparison with fixed positive constants and
probability tending to one. The observations are squares of independent
standard Gaussians. The second largest is the maximum, over pairs of
distinct indices, of the smaller observation in the pair. This counts
multiplicity when the largest values tie.
-/

namespace OMA.S_mo_253068

open MeasureTheory ProbabilityTheory

noncomputable def largest {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  Finset.univ.fold max 0 (fun i => (x i) ^ 2)

noncomputable def secondLargest {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter (fun ij => ij.1 < ij.2)).fold
    max 0 (fun ij => min ((x ij.1) ^ 2) ((x ij.2) ^ 2))

noncomputable def comparisonProbability (a b : ℝ) (n : ℕ) : ℝ :=
  (Measure.pi (fun _ : Fin n => gaussianReal 0 1)).real
    {x | a ≤ Real.log (n : ℝ) * (largest x / secondLargest x - 1) ∧
      Real.log (n : ℝ) * (largest x / secondLargest x - 1) ≤ b}

theorem main : ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧
    Filter.Tendsto (comparisonProbability a b) Filter.atTop (nhds 1) := by
  sorry

end OMA.S_mo_253068
