import Mathlib

/-!
In dimension d≥3 write p=d-2. At first contact with a ball of radius r the distance to the other center lies in [L-r,L+r]. Conditional on that first contact the one-ball hitting kernel is (r/distance)^p. The strong Markov property gives the following order-of-hits contribution, with ν the conditional harmonic measure of this distance. Its spatial radial mass diverges.
Source: https://mathoverflow.net/questions/191445
-/
namespace OMA.S_mo_191445
noncomputable section
open MeasureTheory
def ordered (p : ℕ) (r R : ℝ) (ν : Measure ℝ) :=
  (r/R)^p * ∫ s, (r/s)^p ∂ν

theorem main : ∀ (p : ℕ) (r L R : ℝ) (ν : Measure ℝ) [IsProbabilityMeasure ν],
    0 < r → 2*r < L → r ≤ R → (∀ᵐ s ∂ν, s ∈ Set.Icc (L-r) (L+r)) →
    (r/R)^p*(r/(L+r))^p ≤ ordered p r R ν ∧
    ordered p r R ν ≤ (r/R)^p*(r/(L-r))^p ∧
    ¬ IntegrableOn (fun s : ℝ => s^(p+1)*(r/s)^p*(r/(L+r))^p) (Set.Ioi 1) := by
  sorry

end
end OMA.S_mo_191445
