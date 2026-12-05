import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# Artin approximation vs implicit function theorem in the class of analytic functions

Source: https://mathoverflow.net/questions/232048
Credit: @yhay81

The question discusses Artin's approximation theorem for an equation `f(x, y) = 0`: if a
formal power series `y(x)` solves it, there are convergent solutions agreeing with `y(x)` to
any given order. After the example `f = x^2 - y^2` (with the formal solution `y = x`), a comment
says: compare this with `f(x, y) = x^2 - y^3`, which has only one solution that branches at
`0`, in which case no formal power series can be a solution.

That claim is stated here: there is no formal power series `y ∈ ℂ[[x]]` with
`x^2 - y(x)^3 = 0`.

Not stated here: Artin's approximation theorem itself, and the other remarks in the thread
(finiteness of the set of formal solutions in one variable, the example `y₁^2 - y₂^3`).
-/

namespace OMA.S_mo_232048

/-- `x^2 - y^3 = 0` has no solution `y(x)` in `ℂ[[x]]`. -/
theorem main : ¬ ∃ y : PowerSeries ℂ, PowerSeries.X ^ 2 - y ^ 3 = 0 := by
  sorry

end OMA.S_mo_232048
