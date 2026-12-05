import Mathlib

/-!
# OEIS A223087: trajectory of 80 under the map n -> A006368(n)

Source: https://oeis.org/A223087
Credit: Sudharsan Rajendiran

A223087(n), for `n >= 1`, is the `(n-1)`-th iterate of the amusical permutation A006368 applied to `80`.
The OEIS entry states the conjecture that this trajectory does not close on itself, i.e. it never
returns to `80`. We state: `a(n) ≠ a(1) = 80` for every `n >= 2`. (Since the map is a
permutation of the nonnegative integers, this is equivalent to all terms being distinct.)

Conventions: the map is A006368(n) = 3n/2 if n is even, otherwise round(3n/4); that is, `(3n+1)/4` if `n % 4 = 1` and `(3n-1)/4` if `n % 4 = 3`, with natural-number (floor) division,
which is exact in each case. The OEIS offset is 1, so `a n = f^[n - 1] 80`.
-/

namespace OMA.S_oeis_a223087

/-- The map A006368: A006368(n) = 3n/2 if n is even, otherwise round(3n/4); that is, `(3n+1)/4` if `n % 4 = 1` and `(3n-1)/4` if `n % 4 = 3`. -/
def f (n : ℕ) : ℕ :=
  if n % 2 = 0 then 3 * n / 2 else if n % 4 = 1 then (3 * n + 1) / 4 else (3 * n - 1) / 4

/-- A223087(n): the trajectory of `80` under `f` (offset 1, `a 1 = 80`). -/
def a (n : ℕ) : ℕ :=
  f^[n - 1] 80

/-- Conjecture: the trajectory of `80` under A006368 never returns to `80`. -/
theorem main : ∀ n : ℕ, 2 ≤ n → a n ≠ a 1 := by
  sorry

end OMA.S_oeis_a223087
