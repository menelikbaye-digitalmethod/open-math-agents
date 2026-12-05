import Mathlib

/-!
# MathOverflow 352081: Conjecture about a product involving tan(n)

Source: https://mathoverflow.net/questions/352081
Credit: Sudharsan Rajendiran

The asker conjectures (with heuristic arguments in favour) that, with `n` in radians,
`∏_{n=1}^∞ |1 + (tan n + 1) / (n tan (n + 1) + n)| = 0`.

Conventions: the value of the infinite product is read as the limit of its partial products
`∏_{n=1}^N`, so the claim is that these partial products tend to `0`. The tangent is
`Real.tan`; no integer is a pole of `tan`, and `tan (n + 1) ≠ -1` for integers `n`, so every
factor is a genuine real number.
-/

namespace OMA.S_mo_352081

/-- The `n`-th factor `|1 + (tan n + 1) / (n tan (n + 1) + n)|`. -/
noncomputable def factor (n : ℕ) : ℝ :=
  |1 + (Real.tan n + 1) / (n * Real.tan (n + 1) + n)|

theorem main :
    Filter.Tendsto (fun N : ℕ => ∏ n ∈ Finset.Icc 1 N, factor n) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mo_352081
