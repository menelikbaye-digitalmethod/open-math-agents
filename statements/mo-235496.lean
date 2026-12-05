import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Log-concavity of a difference of Jacobi theta functions

Source: KostasT, https://mathoverflow.net/questions/235496
Credit: @ijohanne

The source uses the angle `z` and the real nome `q`. In Mathlib's
`jacobiTheta₂`, the corresponding arguments are `z / π` and
`-I * log q / π`. For real `z` and `0 < q < 1`, the terms indexed by
`n` and `-n` are conjugates, so the real part gives the source's cosine series.
-/

namespace OMA.S_mo_235496

/-- Jacobi's third theta function in the real angle and nome convention. -/
noncomputable def thetaThree (z q : ℝ) : ℝ :=
  (jacobiTheta₂ (↑(z / Real.pi)) (-Complex.I * ↑(Real.log q / Real.pi))).re

/-- The difference evaluated at the original argument and its translate by twice `h`. -/
noncomputable def thetaDifference (l h q x : ℝ) : ℝ :=
  let δ := h - l
  thetaThree (x * Real.pi / (2 * δ)) q -
    thetaThree ((x - 2 * h) * Real.pi / (2 * δ)) q

/-- The differential inequality on the interior of the given interval. -/
theorem main :
    ∀ q l h : ℝ, 0 < q → q < 1 → l < h →
      ∀ x ∈ Set.Ioo l h,
        let f := thetaDifference l h q
        deriv (deriv f) x * f x ≤ (deriv f x) ^ 2 := by
  sorry

end OMA.S_mo_235496
