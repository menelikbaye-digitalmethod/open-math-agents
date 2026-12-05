import Mathlib

/-!
# A332201: the sum of three cubes problem

Source: https://oeis.org/A332201
Credit: @jarrettbranch

A332201 is the sum of three cubes problem: `a(n)` is the integer `x` with the least possible
absolute value such that `n = x^3 + y^3 + z^3` with `|x| >= |y| >= |z|`, or `0` if no such `x`
exists. The entry records: *It is known that there is no solution for n congruent to +-4 (mod 9),
but it is now conjectured that there is a solution (and probably infinitely many such) for all
other numbers.*

Conventions:
* `main` states the conjecture: every integer `n` with `n ≢ ±4 (mod 9)` is a sum of three integer
  cubes. (The "probably infinitely many" part is offered as a heuristic, not as the conjecture.)
* `n % 9` is the residue in `{0, ..., 8}`, so `n ≢ ±4 (mod 9)` is `n % 9 ≠ 4 ∧ n % 9 ≠ 5`. The
  sequence is indexed by `n ≥ 0`, and the statement for all integers is equivalent, since
  `-n = (-x)^3 + (-y)^3 + (-z)^3`.
-/

namespace OMA.S_oeis_a332201

/-- The sum of three cubes conjecture (OEIS A332201): every integer `n ≢ ±4 (mod 9)` is
`x^3 + y^3 + z^3` for some integers `x, y, z`. -/
theorem main : ∀ n : ℤ, n % 9 ≠ 4 → n % 9 ≠ 5 → ∃ x y z : ℤ, x ^ 3 + y ^ 3 + z ^ 3 = n := by
  sorry

end OMA.S_oeis_a332201
