import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Fin

/-!
# Computation of the Euler characteristic of a specific real variety

Source: https://mathoverflow.net/questions/84076.
Credit: @yhay81

The question asks for practical ways to compute the Euler characteristic of specific real
hypersurfaces, for example `X_1^3 - X_1 + ⋯ + X_n^3 - X_n = 0` for odd `n`. In its update it
explains that the known upper bounds on `χ(V)` and on the sum of the Betti numbers of a real
algebraic set are exponential in `n`, and says that this is unavoidable: the equation
`(X_1^2 - X_1)^2 + ⋯ + (X_n^2 - X_n)^2 = 0`, of degree `4`, defines exactly `2^n` isolated
points in `ℝ^n`.

That claim is stated here: for every `n`, the set of real solutions of this equation in
`ℝ^n` (written `Fin n → ℝ`) has exactly `2^n` elements. (A finite subset of `ℝ^n` consists of
isolated points, so the count is the whole content of the claim.)

Not stated here: the computation of the Euler characteristic of `X_1^3 - X_1 + ⋯ + X_n^3 - X_n = 0`
or of other specific hypersurfaces, and the request for computational methods.
-/

namespace OMA.S_mo_84076

/-- The real zero set of `(X_1^2 - X_1)^2 + ⋯ + (X_n^2 - X_n)^2` in `ℝ^n` has exactly `2^n`
points. -/
theorem main : ∀ n : ℕ, {x : Fin n → ℝ | ∑ i, (x i ^ 2 - x i) ^ 2 = 0}.ncard = 2 ^ n := by
  sorry

end OMA.S_mo_84076
