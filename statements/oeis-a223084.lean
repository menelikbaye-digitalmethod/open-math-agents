import Mathlib

/-!
# OEIS A223084: trajectory of 80 under the map n -> A006369(n)

Source: https://oeis.org/A223084
Credit: Sudharsan Rajendiran

A223084(n), for `n >= 1`, is the `(n-1)`-th iterate of the Conway-type permutation A006369 applied to `80`.
The OEIS entry states the conjecture that this trajectory does not close on itself, i.e. it never
returns to `80`. We state: `a(n) ≠ a(1) = 80` for every `n >= 2`. (Since the map is a
permutation of the nonnegative integers, this is equivalent to all terms being distinct.)

Conventions: the map is A006369(n) = 2n/3 if 3 divides n, otherwise round(4n/3); that is, `(4n-1)/3` if `n % 3 = 1` and `(4n+1)/3` if `n % 3 = 2`, with natural-number (floor) division,
which is exact in each case. The OEIS offset is 1, so `a n = f^[n - 1] 80`.
-/

namespace OMA.S_oeis_a223084

/-- The map A006369: A006369(n) = 2n/3 if 3 divides n, otherwise round(4n/3); that is, `(4n-1)/3` if `n % 3 = 1` and `(4n+1)/3` if `n % 3 = 2`. -/
def f (n : ℕ) : ℕ :=
  if n % 3 = 0 then 2 * n / 3 else if n % 3 = 1 then (4 * n - 1) / 3 else (4 * n + 1) / 3

/-- A223084(n): the trajectory of `80` under `f` (offset 1, `a 1 = 80`). -/
def a (n : ℕ) : ℕ :=
  f^[n - 1] 80

/-- Conjecture: the trajectory of `80` under A006369 never returns to `80`. -/
theorem main : ∀ n : ℕ, 2 ≤ n → a n ≠ a 1 := by
  sorry

end OMA.S_oeis_a223084
