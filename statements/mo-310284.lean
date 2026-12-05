import Mathlib

/-!
# Uniqueness for a Fredholm equation with a positive kernel

Source: https://mathoverflow.net/questions/310284
Credit: @marcusbuffett

A sufficient condition on a real kernel is a finite positive Gram
representation: (K(x,y)=sum_i w_i u_i(x)u_i(y)) with (w_igeq 0).
Under this condition the homogeneous equation (f+Kf=0) has only
the zero continuous solution, with no restriction on the size of
the weights or on the operator norm.
-/

open MeasureTheory

namespace OMA.S_mo_310284

theorem main :
    ∀ (D ι : Type) [TopologicalSpace D] [CompactSpace D]
      [MeasurableSpace D] [BorelSpace D] [Fintype ι]
      (μ : Measure D) [IsFiniteMeasure μ]
      (w : ι → ℝ), (∀ i, 0 ≤ w i) →
      ∀ (u : ι → C(D, ℝ)) (f : C(D, ℝ)),
        (∀ x : D, f x + (∫ y, (∑ i, w i * u i x * u i y) * f y ∂μ) = 0) →
        f = 0 := by
  sorry

end OMA.S_mo_310284
