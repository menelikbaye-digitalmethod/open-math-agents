import Mathlib

/-!
# Invariant measures with uniform projection in hyperbolic toral automorphisms

Source: https://mathoverflow.net/questions/486349
Credit: @Aryan-Poonacha

Then must $\mu$ be the Lebesgue measure on $\Bbb T^2$?
No. I read the MathOverflow question on 2026-11-29 UTC. It had no answers or displayed comments. The counterexample and argument are this submission's own.
The circle is the quotient of the reals by the integers. Its normalized Haar measure is Lebesgue probability. In dimension two the trace conditions below say that an invertible integer matrix has no eigenvalue on the unit circle.
-/

namespace OMA.S_mo_486349

open MeasureTheory

theorem main :
    ¬ (∀ (a b c d : ℤ),
      ((a*d-b*c = 1 ∧ 2 < |a+d|) ∨ (a*d-b*c = -1 ∧ a+d ≠ 0)) →
      ∀ μ : Measure (UnitAddCircle × UnitAddCircle), IsProbabilityMeasure μ →
        Measure.map (fun x : UnitAddCircle × UnitAddCircle =>
          (a • x.1 + b • x.2, c • x.1 + d • x.2)) μ = μ →
        Measure.map Prod.fst μ = AddCircle.haarAddCircle →
        μ = AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) := by
  sorry

end OMA.S_mo_486349
