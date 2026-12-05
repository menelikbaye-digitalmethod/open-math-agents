import Mathlib

namespace OMA.S_mo_91365

open MeasureTheory

/-- Disproof of the weighted Young convolution inequality in `ℝ² ≃ ℂ` for `g(z) = 1 / z`:
`g` is locally integrable on `ℂ`, and for every nonempty bounded open set `U ⊆ ℂ` and every
`p ≥ 2`, there exists a strictly positive locally integrable weight `w : ℂ → ℝ` such that no
constant `C` satisfies `∫ z in U, ‖(f ⋆ g) z‖ ^ p * w z ≤ C * ∫ z in U, ‖f z‖ ^ p * w z`
for all `f ∈ C_c^∞(U)`. In particular, no weight-independent constant `C(p, U, g)` exists. -/
theorem main :
    LocallyIntegrable (fun z : ℂ => z⁻¹) volume ∧
      ∀ (U : Set ℂ), IsOpen U → Bornology.IsBounded U → U.Nonempty →
        ∀ (p : ℝ), 2 ≤ p →
          ∃ (w : ℂ → ℝ), (∀ z, 0 < w z) ∧ LocallyIntegrable w volume ∧
            ∀ (C : ℝ), ∃ (f : ℂ → ℂ),
              ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧ tsupport f ⊆ U ∧
                C * (∫ z in U, ‖f z‖ ^ p * w z) <
                  ∫ z in U,
                    ‖MeasureTheory.convolution f (fun z : ℂ => z⁻¹)
                      (ContinuousLinearMap.mul ℂ ℂ) volume z‖ ^ p * w z := by
  sorry

end OMA.S_mo_91365
