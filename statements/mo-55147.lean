import Mathlib

/-! A further explicit density in the question at
https://mathoverflow.net/questions/55147/on-random-dirichlet-distributions.
The dimension is two, the outer shapes are (2,1), and the child shapes are (u,1-u).
The integral is the unconditional density of the first coordinate of the mixture. -/

namespace OMA.S_mo_55147
open Real ProbabilityTheory Set
open scoped Real

theorem main : ∀ x : ℝ, x ∈ Ioo 0 1 →
    let L := Real.log (x/(1-x))
    let D := L^2 + Real.pi^2
    (∫ u in (0:ℝ)..1, betaPDFReal u (1-u) x * betaPDFReal 2 1 u) =
      2/(x*D^2) * (Real.exp L*(D-2*L)-2*L) := by
  sorry

end OMA.S_mo_55147
