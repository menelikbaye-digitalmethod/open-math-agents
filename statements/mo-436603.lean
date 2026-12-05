import Mathlib

/-!
# Training an energy-based model (EBM) using MCMC
Source: https://mathoverflow.net/questions/436603

The derivative is in the parameter variable only. We represent the Euclidean
parameter gradient as its Fréchet derivative (a covector). The density-weighted
integral is the exact expectation that the model sample is used to estimate.
-/

open MeasureTheory Filter Set
open scoped Topology

namespace OMA.S_mo_436603

theorem main :
    ∀ (n : ℕ),
    let V := EuclideanSpace ℝ (Fin n)
    ∀ (E : V → V → ℝ) (D : V → V → (V →L[ℝ] ℝ))
      (θ x : V) (s : Set V) (bound : V → ℝ),
    let w := fun t y => Real.exp (-E t y)
    let Z := fun t => ∫ y, w t y ∂volume
    let p := fun t y => w t y / Z t
    s ∈ 𝓝 θ →
    (∀ᶠ t in 𝓝 θ, AEStronglyMeasurable (w t) volume) →
    Integrable (w θ) volume → 0 < Z θ →
    AEStronglyMeasurable (fun y => w θ y • D θ y) volume →
    (∀ᵐ y ∂volume, ∀ t ∈ s, ‖w t y • D t y‖ ≤ bound y) →
    Integrable bound volume →
    (∀ᵐ y ∂volume, ∀ t ∈ s, HasFDerivAt (fun u => E u y) (D t y) t) →
    HasFDerivAt (fun t => E t x) (D θ x) θ →
    HasFDerivAt (fun t => Real.log (Z t))
        (-(∫ y, p θ y • D θ y ∂volume)) θ ∧
    HasFDerivAt (fun t => Real.log (p t x))
        (-D θ x + ∫ y, p θ y • D θ y ∂volume) θ := by
  sorry

end OMA.S_mo_436603
