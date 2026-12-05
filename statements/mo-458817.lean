import Mathlib

open MeasureTheory

namespace OMA.S_mo_458817

/-- https://mathoverflow.net/questions/458817
On Ω=(0,1), let g=1 and take the constant function uₜ(x)=t. The
zero-level-set integral is discontinuous at t=0: it is 1 at zero and 0
at every nonzero t. Consequently the functional is not continuous at
the zero function in any usual function space in which constants t tend
to zero as t→0. -/
theorem main :
    let F : ℝ → ℝ := fun t => ∫ x in Set.Ioo (0:ℝ) 1, if t = 0 then (1:ℝ) else 0
    F 0 = 1 ∧ ¬ ContinuousAt F 0 := by
  sorry

end OMA.S_mo_458817