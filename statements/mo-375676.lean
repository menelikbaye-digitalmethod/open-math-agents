import Mathlib

/-!
# For measurable `Ω ⊆ ℝⁿ`, is `L¹(Ω; C₀(ℝⁿ))` separable?

Source: https://mathoverflow.net/questions/375676
Credit: @thomasfredrickson

The post asks to show that for a Lebesgue measurable set `Ω ⊆ ℝⁿ` the space `L¹(Ω; C₀(ℝⁿ))` of
Banach-valued (Bochner) integrable functions `u : Ω → C₀(ℝⁿ)`, normed by `∫_Ω ‖u(x)‖_∞ dx`, is
separable (a step used without proof in J. M. Ball's paper on Young measures). In the comments
Mikael de la Salle sketches the argument (`L¹(Ω) ⊗ X` is dense and `L¹(Ω)`, `X = C₀(ℝⁿ)` are separable).

Formalization notes.
* `ℝⁿ` is `EuclideanSpace ℝ (Fin n)`; `C₀(ℝⁿ, ℝ)` is Mathlib's Banach space of real continuous
  functions vanishing at infinity with the sup norm (the post: `lim_{‖x‖→∞} |f(x)| = 0`).
* `L¹(Ω; C₀(ℝⁿ))` is the Bochner space `MeasureTheory.Lp C₀(ℝⁿ, ℝ) 1 (volume.restrict Ω)`:
  a.e.-classes of a.e.-strongly measurable `u` with `∫_Ω ‖u‖ < ∞`, Lebesgue measure restricted to `Ω`.
* `Ω` is Lebesgue measurable: `NullMeasurableSet Ω volume` (measurable for the completion of
  Lebesgue measure). `Lp` is taken over the Borel σ-algebra; a.e.-strong measurability is the same
  for the completed measure, so this is the same space.
-/

namespace OMA.S_mo_375676

open MeasureTheory ZeroAtInfty

theorem main : ∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))), NullMeasurableSet Ω volume →
    TopologicalSpace.SeparableSpace
      (Lp (C₀(EuclideanSpace ℝ (Fin n), ℝ)) 1 (volume.restrict Ω)) := by
  sorry

end OMA.S_mo_375676
