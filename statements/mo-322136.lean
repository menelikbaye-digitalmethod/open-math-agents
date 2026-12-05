import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Does the pushforward of the Haar measure of a semisimple compact Lie group along a character determine the character?

Source: https://mathoverflow.net/questions/322136
Credit: @yhay81

The question asks whether, for a connected compact semisimple Lie group `G` and the character `χ`
of a faithful representation, the pushforward `χ_* μ_G` of the normalized Haar measure determines
`χ`. Its first remark explains why semisimplicity is needed: for `G = S^1` and the characters
`χ_n(z) = z^n`, `n ≠ 0`, the measure `χ_{n,*} μ_{S^1}` equals `χ_{1,*} μ_{S^1}`, so all nontrivial
characters give the same measure. That remark is stated here.

The circle group `S^1` is parametrized by `AddCircle 1 = ℝ / ℤ` through `AddCircle.toCircle`
(`x ↦ exp(2π i x)`), a continuous isomorphism onto the unit circle `Circle ⊆ ℂ`. The measure
`volume` on `AddCircle 1` is its Haar measure of total mass `1`, so its image under `toCircle` is
the normalized Haar measure of `S^1`. Pushing it forward along `χ_n ∘ toCircle` is therefore the
same as pushing `μ_{S^1}` forward along `χ_n`.

Not stated here: the main question for semisimple groups, and the remarks on finite groups.
-/

namespace OMA.S_mo_322136

open MeasureTheory

/-- For every nonzero integer `n`, the pushforward of the normalized Haar measure of the circle
along the character `z ↦ z ^ n` (a measure on `ℂ`) is the same as along `z ↦ z`. -/
theorem main :
    ∀ n : ℤ, n ≠ 0 →
      Measure.map (fun x : AddCircle (1 : ℝ) => ((AddCircle.toCircle x ^ n : Circle) : ℂ)) volume =
        Measure.map (fun x : AddCircle (1 : ℝ) => ((AddCircle.toCircle x : Circle) : ℂ)) volume := by
  sorry

end OMA.S_mo_322136
