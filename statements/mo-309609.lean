import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Cohen structure theorem with explicit equations

Source: https://mathoverflow.net/questions/309609
Credit: @yhay81

The question asks for an explicit isomorphism `k[[t]][α] ≅ k[[u]]` when `α^2 + aα + b = 0`.
The comments reduce, in characteristic not `2`, to `α^2 + b = 0` with `b = t^m u`, `u` a unit,
and then say: any unit `u = u(0) v^2` for some unit `v` with `v(0) = 1` by Hensel's lemma.

That last claim is stated here, for a field `k` with `2 ≠ 0` in `k`: every power series
`u ∈ k[[t]]` with `u(0) ≠ 0` (i.e. every unit) can be written `u = u(0) · v^2` with `v(0) = 1`
(so `v` is a unit).

Not stated here: the reduction of the quadratic equation, the explicit Cohen isomorphism asked
for, and the Cohen structure theorem.
-/

namespace OMA.S_mo_309609

/-- In characteristic not `2`, every unit of `k[[t]]` is `u(0)` times a square `v^2`, `v(0) = 1`. -/
theorem main :
    ∀ (k : Type) [Field k], (2 : k) ≠ 0 → ∀ u : PowerSeries k,
      PowerSeries.constantCoeff u ≠ 0 →
        ∃ v : PowerSeries k, PowerSeries.constantCoeff v = 1 ∧
          u = PowerSeries.C (PowerSeries.constantCoeff u) * v ^ 2 := by
  sorry

end OMA.S_mo_309609
