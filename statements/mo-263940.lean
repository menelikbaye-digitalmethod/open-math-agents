import Mathlib

/-!
The question asks what is known about continued fractions whose partial quotients form a
quasiperiodic sequence. This file states the classical fact every such expansion relies on: the
convergents of the continued fraction expansion of a real number v converge to v.

Source: https://mathoverflow.net/questions/263940
-/

namespace OMA.S_mo_263940

/-- The convergents of the continued fraction of v converge to v. -/
theorem main : ∀ v : ℝ, Filter.Tendsto (GenContFract.of v).convs Filter.atTop (nhds v) := by
  sorry

end OMA.S_mo_263940
