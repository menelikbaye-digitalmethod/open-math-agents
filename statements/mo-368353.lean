import Mathlib
/-! # The 2π factor in the Fourier transform and dimensional analysis
https://mathoverflow.net/questions/368353

Use additive notation for physical dimensions (multiplication of quantities
adds their dimensions). A radian measures arc length divided by radius,
so its dimension is `L - L`. For time dimension `T`, angular frequency has
dimension `rad - T`. Both Fourier kernels are dimensionless. Thus the
forward integral adds `T` to the signal dimension `F`, and the proposed
inverse integral adds `rad - T`. The units agree, yet inversion fails.
-/
namespace OMA.S_mo_368353
open MeasureTheory Complex
noncomputable def hat (f : ℝ → ℂ) (ξ : ℝ) : ℂ := ∫ x, f x * exp (-I * x * ξ)
theorem main :
    (∀ (D : Type) [AddCommGroup D] (L T F rad freq : D),
      rad = L - L → freq = rad - T → T + freq = 0 ∧ (F + T) + freq = F) ∧
    ¬ (∀ f : ℝ → ℂ, Continuous f → Integrable f → Integrable (hat f) →
      ∀ x : ℝ, f x = ∫ ξ, hat f ξ * exp (I * x * ξ)) := by sorry
end OMA.S_mo_368353
