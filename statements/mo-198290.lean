import Mathlib

/-!
# Compactness of Weyl pseudodifferential operators with integrable symbols

Source: https://mathoverflow.net/questions/198290

For `s ∈ L¹(ℝ^d × ℝ^d, ℂ)`, the Weyl pseudodifferential operator `Op^w(s)` initially defined on
Schwartz functions `u ∈ 𝓢(ℝ^d, ℂ)` by
`(Op^w(s) u)(x) = (2π)^{-d} ∫∫ s((x + x') / 2, ξ) exp(i ⟪x - x', ξ⟫) u(x') dx' dξ`
extends to a compact linear operator on `L²(ℝ^d, ℂ)`.
-/

namespace OMA.S_mo_198290

noncomputable def weylOp (d : ℕ)
    (s : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℂ)
    (u : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ)
    (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  (2 * Real.pi) ^ (-(d : ℝ)) •
    ∫ ξ : EuclideanSpace ℝ (Fin d),
      ∫ x' : EuclideanSpace ℝ (Fin d),
        s ((2 : ℝ)⁻¹ • (x + x'), ξ) *
          Complex.exp (Complex.I * ((@inner ℝ (EuclideanSpace ℝ (Fin d)) _ (x - x') ξ : ℝ) : ℂ)) *
          u x'

/-- If `s : ℝ^d × ℝ^d → ℂ` is integrable, then the Weyl pseudodifferential operator with symbol
`s` extends from Schwartz space `𝓢(ℝ^d, ℂ)` to a compact operator on `L²(ℝ^d, ℂ)`. -/
theorem main :
    ∀ (d : ℕ) (s : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℂ),
      MeasureTheory.Integrable s →
      ∃ T : MeasureTheory.Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 MeasureTheory.volume →L[ℂ]
          MeasureTheory.Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 MeasureTheory.volume,
        IsCompactOperator T ∧
        ∀ u : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ,
          ∀ᵐ x ∂MeasureTheory.volume,
            (T (u.toLp 2)) x = weylOp d s u x := by
  sorry

end OMA.S_mo_198290
