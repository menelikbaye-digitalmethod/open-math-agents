import Mathlib

/-!
# MathOverflow 173099: What transformations preserve the von Mises distribution?

Source: https://mathoverflow.net/questions/173099
Credit: @YevhenDiachenko0

The post asks which transformations of a von Mises variable stay in the family, and singles out
one precise question: is there a bijective function `T` on the circle and a `κ > 0` (the case
`κ = 1` being easy, the asker wants `κ ≠ 1`) with
`I_0(1)⁻¹ |T'(x)| exp (cos (T x)) = I_0(κ)⁻¹ exp (κ cos x)` for all `x`.
We state the stronger form: such a `T` exists for EVERY `κ > 0` (so in particular for some
`κ ≠ 1`). Conventions: the circle is `AddCircle (2π) = ℝ / 2πℤ`; `T : ℝ → ℝ` is a differentiable
lift of a bijection `S` of the circle (`S (x mod 2π) = T x mod 2π`), `T'` is `deriv T`, and `I_0`
is the modified Bessel function given by its integral representation
`I_0(κ) = (1 / 2π) ∫_0^{2π} exp (κ cos t) dt`, the normalising constant of the density.
-/

namespace OMA.S_mo_173099

/-- The modified Bessel function of the first kind of order zero, through its integral
representation `I_0(κ) = (1 / 2π) ∫_0^{2π} exp (κ cos t) dt` (this is exactly the constant that
normalises the von Mises density). -/
noncomputable def besselI0 (κ : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), Real.exp (κ * Real.cos t)

theorem main : ∀ κ : ℝ, 0 < κ → ∃ T : ℝ → ℝ, Differentiable ℝ T ∧
    (∃ S : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi), Function.Bijective S ∧
      ∀ x : ℝ, S (x : AddCircle (2 * Real.pi)) = ((T x : ℝ) : AddCircle (2 * Real.pi))) ∧
    ∀ x : ℝ, (besselI0 1)⁻¹ * |deriv T x| * Real.exp (Real.cos (T x)) =
      (besselI0 κ)⁻¹ * Real.exp (κ * Real.cos x) := by
  sorry

end OMA.S_mo_173099
