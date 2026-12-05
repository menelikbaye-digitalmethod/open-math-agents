import Mathlib

/-!
# An extremal type problem on segments

Source: https://mathoverflow.net/questions/221443 (21 October 2015).

For `x > 0`, define
`Psi x = sSup {|∫ t in 0..x, ∫ s in 0..x, f t * f s * Real.log |t - s|| | f ∈ L^2[0, x], ‖f‖ = 1}`.
We ask whether `Psi` is strictly increasing (hence injective) on `(0, ∞)` and whether the
supremum is attained as a maximum for every `x > 0`. Both answers are yes.
-/

namespace OMA.S_mo_221443

open MeasureTheory

noncomputable def K (x : ℝ) (f : Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) x))) : ℝ :=
  ∫ t in (0 : ℝ)..x, ∫ s in (0 : ℝ)..x, f t * f s * Real.log |t - s|

noncomputable def Psi (x : ℝ) : ℝ :=
  sSup {y : ℝ | ∃ f : Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) x)), ‖f‖ = 1 ∧ y = |K x f|}

theorem main :
    (∀ x : ℝ, 0 < x →
      ∃ f : Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) x)), ‖f‖ = 1 ∧ |K x f| = Psi x) ∧
    StrictMonoOn Psi (Set.Ioi (0 : ℝ)) ∧
    Set.InjOn Psi (Set.Ioi (0 : ℝ)) := by
  sorry

end OMA.S_mo_221443
