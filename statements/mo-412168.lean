import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Data.Nat.Factorial.Basic

/-!
# An addition theorem for three functions similar to `sin, cos` and `sinh, cosh`

Source: https://mathoverflow.net/questions/412168.
Credit: @yhay81

The question defines `t_k(x) = ∑_{n ≥ 0} x^{3n+k} / (3n+k)!` for `k = 0, 1, 2`, notes that
`(exp x, exp (ωx), exp (ω^2 x))` is the image of `(t_0, t_1, t_2)(x)` under the character table
of the cyclic group `C_3` (`ω = exp(2πi/3)`), and says that from this one can prove the
addition theorem
`(t_0, t_1, t_2)(x + y) = C(x) · (t_0, t_1, t_2)(y)` with the circulant matrix
`C(x) = [[t_0, t_2, t_1], [t_1, t_0, t_2], [t_2, t_1, t_0]](x)`.

That addition theorem is stated here, row by row, for all complex `x, y` (the series converge
everywhere). Not stated here: the generalisation to other cyclic and finite groups and the
further questions that the source asks about it.
-/

namespace OMA.S_mo_412168

/-- The addition theorem for `t_k(x) = ∑_{n ≥ 0} x^{3n+k} / (3n+k)!`, `k = 0, 1, 2`. -/
theorem main : ∀ x y : ℂ,
    let t : ℕ → ℂ → ℂ := fun k z => ∑' n : ℕ, z ^ (3 * n + k) / ((3 * n + k).factorial : ℂ)
    t 0 (x + y) = t 0 x * t 0 y + t 2 x * t 1 y + t 1 x * t 2 y ∧
    t 1 (x + y) = t 1 x * t 0 y + t 0 x * t 1 y + t 2 x * t 2 y ∧
    t 2 (x + y) = t 2 x * t 0 y + t 1 x * t 1 y + t 0 x * t 2 y := by
  sorry

end OMA.S_mo_412168
