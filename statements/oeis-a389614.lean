import Mathlib

/-!
# OEIS A389614

`a(n) = 2*n^2 + 1 - (m*n - 3*m*(m+1)/2)`, where `m = floor(n/3)`.

Conjecture (Cutler and Sloane):
The maximum number of regions formed by drawing `n` Tbars is `a(n)`.
-/

namespace OMA.S_oeis_a389614

/-- The OEIS formula, with `m = floor(n / 3)`. -/
def a (n : ℕ) : ℕ :=
  2 * n ^ 2 + 1 - ((n / 3) * n - 3 * (n / 3) * (n / 3 + 1) / 2)

theorem main : ∀ n : ℕ,
    a n = 2 * n ^ 2 + 1 -
      ((n / 3) * n - 3 * (n / 3) * (n / 3 + 1) / 2) := by
  sorry

end OMA.S_oeis_a389614
