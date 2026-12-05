import Mathlib

/-!
# OEIS A399521: least eventual periods of the rows of the square-free mex array

Source: https://oeis.org/A399521
Credit: Sudharsan Rajendiran

`T(x,y) = mex{c : T(x-d,y) = T(x,y-d) = T(x-d,y-d) = c for some 1 <= d <= min(x,y)}` for `x, y >= 0`,
i.e. `T(x,y)` is the least nonnegative color such that no axis-parallel square with corners
`(x,y), (x-d,y), (x,y-d), (x-d,y-d)` has all four corners of that color. Row `n` is `x ↦ T(x,n)`, and
A399521(n) is the least `p >= 1` such that `T(x+p,n) = T(x,n)` for all sufficiently large `x`
(the entry proves every row is eventually periodic). Computation gives `a(n) ∣ a(n+1)` for all
`0 <= n <= 210` except `n = 63`; the entry conjectures that `a(n) ∣ a(n+1)` for every `n >= 64`.

Conventions: the side `d` ranges over `1..min(x,y)`, encoded as `d + 1` with `d : Fin (min x y)`;
`T` is defined by well-founded recursion on `x + y`, and the mex is `sInf` of the set of colors
not excluded.
-/

namespace OMA.S_oeis_a399521

/-- The array `T(x,y)`: the least color `c` such that no square of side `1 <= d <= min(x,y)`
with corner `(x,y)` has its other three corners all colored `c`. -/
noncomputable def T : ℕ → ℕ → ℕ
  | x, y => sInf {c : ℕ | ¬ ∃ d : Fin (min x y),
      T (x - (d.val + 1)) y = c ∧ T x (y - (d.val + 1)) = c ∧
        T (x - (d.val + 1)) (y - (d.val + 1)) = c}
termination_by x y => x + y
decreasing_by all_goals (have := d.isLt; omega)

/-- A399521(n): the least eventual period of row `n`, `x ↦ T(x,n)`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {p : ℕ | 1 ≤ p ∧ ∃ N : ℕ, ∀ x : ℕ, N ≤ x → T (x + p) n = T x n}

theorem main : ∀ n : ℕ, 64 ≤ n → a n ∣ a (n + 1) := by
  sorry

end OMA.S_oeis_a399521
