import Mathlib
/-! # Exponential map for the tangent space of Wasserstein space
https://mathoverflow.net/questions/462277

At the point mass on the line even allowing *all* displacement fields (hence in particular the L²-closure of smooth gradients), the displacement exponential misses measures in every W₂ ball. Ball membership is witnessed by a coupling of cost less than the squared radius.
-/
namespace OMA.S_mo_462277
open MeasureTheory
open scoped ENNReal

theorem main : ∀ r : ℝ, 0 < r → ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧
    (∫⁻ y, ENNReal.ofReal (y^2) ∂ν) < ⊤ ∧
    (∃ π : Measure (ℝ × ℝ), π.map Prod.fst = Measure.dirac 0 ∧ π.map Prod.snd = ν ∧
      (∫⁻ p, ENNReal.ofReal ((p.1-p.2)^2) ∂π) < ENNReal.ofReal (r^2)) ∧
    ∀ v : ℝ → ℝ, (Measure.dirac (0:ℝ)).map (fun x => x + v x) ≠ ν := by sorry
end OMA.S_mo_462277
