import Mathlib

/-!
# A fractional resolvent family without a classical integral kernel

Source: https://mathoverflow.net/questions/511969
Credit: @harryxo

The final question asks whether the inverse Laplace transform of
$(\lambda^\alpha I-A)^{-1}$ can fail to have an ordinary integral kernel.
The zero generator on the Lebesgue unit interval gives such an example
for every fractional order $0<\alpha<1$.

Formalization notes

* Lebesgue measure restricted to the unit interval is the spatial measure.
  Bounded measurable real functions are square integrable for this measure.
* For the zero generator, the inverse Laplace transform acts by scalar
  multiplication. Its Laplace-transform identity is stated for positive real
  frequencies. It then holds on every spatial input by multiplication.
* A kernel is a real-valued function of the two spatial variables. The kernel
  formula is required almost everywhere for every measurable input bounded by
  one. The exceptional set may depend on the input. A classical kernel acting
  on all square-integrable inputs would satisfy this test.
-/

namespace OMA.S_mo_511969

open MeasureTheory Set

noncomputable def unitMeasure : Measure ℝ := volume.restrict (Icc 0 1)

def hasKernel (c : ℝ) : Prop :=
  ∃ G : ℝ → ℝ → ℝ, ∀ f : ℝ → ℝ, Measurable f → (∀ x, |f x| ≤ 1) →
    ∀ᵐ x ∂unitMeasure, (∫ y, G x y * f y ∂unitMeasure) = c * f x

theorem main :
    ∀ α : ℝ, 0 < α → α < 1 →
      ∃ s : ℝ → ℝ,
        (∀ freq > 0, (∫ t in Ioi 0, Real.exp (-(freq * t)) * s t) = (freq ^ α)⁻¹) ∧
        ∀ t > 0, ¬ hasKernel (s t) := by
  sorry

end OMA.S_mo_511969
