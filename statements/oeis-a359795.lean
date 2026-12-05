import Mathlib

/-!
# OEIS A359795: Dirichlet inverse of 1 + A048675

Source: https://oeis.org/A359795
Credit: Sudharsan Rajendiran

A359795 is the Dirichlet inverse of `f(n) = 1 + A048675(n)`, where A048675 is the fully additive
function with `A048675(p^e) = e * 2^(PrimePi(p) - 1)`. Equivalently `a(1) = 1` and, for `n > 1`,
`a(n) = -Sum_{d | n, d < n} f(n/d) * a(d)`. The entry conjectures that the only odd term that occurs
more than once is `1 = a(1) = a(4)`. We state: whenever two distinct indices `i, j ≥ 1` carry the same
odd value, that value is `1`.

Conventions: the offset is 1; the recursion is over `Nat.properDivisors`, and the value at `0` is an
irrelevant junk value. `PrimePi` is `Nat.primeCounting` (so `PrimePi 2 = 1`).
-/

namespace OMA.S_oeis_a359795

/-- A048675(n): the fully additive function with value `e * 2^(PrimePi(p) - 1)` at `p^e`. -/
def A048675 (n : ℕ) : ℕ :=
  n.factorization.sum fun p e => e * 2 ^ (Nat.primeCounting p - 1)

/-- The function `f(n) = 1 + A048675(n)`. -/
def f (n : ℕ) : ℕ := 1 + A048675 n

/-- A359795(n): the Dirichlet inverse of `f`, via `a(1) = 1` and
`a(n) = -Sum_{d | n, d < n} f(n/d) * a(d)` for `n > 1`. -/
def a (n : ℕ) : ℤ :=
  if n ≤ 1 then 1 else
    -∑ d ∈ n.properDivisors.attach, (f (n / d.1) : ℤ) * a d.1
termination_by n
decreasing_by exact (Nat.mem_properDivisors.mp d.2).2

theorem main : ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → i ≠ j → a i = a j → Odd (a i) → a i = 1 := by
  sorry

end OMA.S_oeis_a359795
