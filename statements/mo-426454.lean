import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Show those PSH functions belongs to Sobolev space

Source: https://mathoverflow.net/questions/426454.
Credit: @yhay81

The question asks why the weak partial derivatives of a plurisubharmonic function `u ≥ 1` on the
unit ball of `ℂᵏ` are in `L²_loc`. A comment confirms the asker's argument for bounded `u`, and
adds that for unbounded `u` this is not true anymore: take `u = log |z|²` on `ℂ`, so that
`∂u/∂z = 1/z` is not in `L²_loc` near `0`.

Stated here: that example, in two parts.

* `∂u/∂z = 1/z` away from `0`: for `z ≠ 0` the partial derivatives `a = ∂u/∂x` and `b = ∂u/∂y` of
  `u(z) = log |z|²` at `z` exist, and the Wirtinger derivative `∂u/∂z = (a - i b)/2` equals `1/z`;
* `1/z` is not in `L²_loc` near `0`: on no ball `B(0, r)`, `r > 0`, is `z ↦ 1/z` square integrable
  for Lebesgue measure on `ℂ`. (The value `0⁻¹ = 0` of `Mathlib` at the single point `0` does not
  matter.)

Not stated here: the questions about bounded plurisubharmonic functions and decreasing
sequences, and the claim that `log |z|²` is plurisubharmonic.
-/

namespace OMA.S_mo_426454

/-- `u(z) = log |z|²`. -/
noncomputable def u (z : ℂ) : ℝ := Real.log (‖z‖ ^ 2)

/-- `∂u/∂z = 1/z` for `z ≠ 0`, and `1/z` is not square integrable on any ball around `0`. -/
theorem main :
    (∀ z : ℂ, z ≠ 0 → ∃ a b : ℝ,
        HasDerivAt (fun t : ℝ => u (z + t)) a 0 ∧
        HasDerivAt (fun t : ℝ => u (z + t * Complex.I)) b 0 ∧
        ((a : ℂ) - b * Complex.I) / 2 = z⁻¹) ∧
    ∀ r : ℝ, 0 < r →
      ¬ MeasureTheory.MemLp (fun z : ℂ => z⁻¹) 2
          (MeasureTheory.volume.restrict (Metric.ball (0 : ℂ) r)) := by
  sorry

end OMA.S_mo_426454
