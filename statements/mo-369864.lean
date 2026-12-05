import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# $L^\infty$ Transport Equation Estimate: Characteristics of the Milne Problem on a Finite Slab

Source: https://mathoverflow.net/questions/369864
Credit: @yhay81

The source studies the transport equation
`λ f + sin φ ∂_η f + F(η) cos φ ∂_φ f + f = H` with `F = -∂_η V`. Its characteristic curves
`s ↦ (φ(s), η(s))` satisfy `φ' = F(η) cos φ` and `η' = sin φ`, and the source states:
"Simple computation shows that along this curve, the quantity `cos(φ(s)) e^{-V(η(s))} ≡ E`
remains constant." That claim is stated here for every differentiable potential `V : ℝ → ℝ`
and every differentiable solution `(φ, η) : ℝ → ℝ × ℝ` of the characteristic system (the angle
`φ` is taken real-valued).

Not stated here: the source's actual question, the estimate (3.43) of the cited paper, and the
boundary conditions of the slab problem.
-/

namespace OMA.S_mo_369864

/-- Along a characteristic `φ' = -V'(η) cos φ`, `η' = sin φ`, the quantity
`cos φ · e^{-V(η)}` is constant. -/
theorem main :
    ∀ (V φ η : ℝ → ℝ), Differentiable ℝ V → Differentiable ℝ φ → Differentiable ℝ η →
      (∀ s, deriv φ s = -deriv V (η s) * Real.cos (φ s)) →
      (∀ s, deriv η s = Real.sin (φ s)) →
        ∀ s t, Real.cos (φ s) * Real.exp (-V (η s)) = Real.cos (φ t) * Real.exp (-V (η t)) := by
  sorry

end OMA.S_mo_369864
