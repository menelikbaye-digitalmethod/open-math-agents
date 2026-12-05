import Mathlib

/-!
# OEIS A356716

`a(n)` is the integer `w` such that `(c(n)^2, -d(n)^2, -w)` is a primitive solution
to the Diophantine equation `2*x^3 + 2*y^3 + z^3 = 11^3`.

OEIS conjecture (i) (XU Pingya):
> Conjecture:
> (i) For all k > 2, 2*x^3 + 2*y^3 + z^3 = A089270(k)^3 have primitive solutions form
> (c(n)^2, -d(n)^2, -w(n)) with d(n) = 3*d(n-2) - d(n-4), c(n) = d(n+2) - d(n) and
> w(n) = 8*w(n-2) - 8*w(n-4) + w(n-6).

Here OEIS A089270 is the increasing sequence of positive integers represented by the
binary quadratic form `x^2 + x*y - y^2` with `gcd(x, y) = 1` (`1, 5, 11, 19, 29, 31, ...`),
so `A089270(k)` for `k > 2` consists precisely of the elements `m > 5` in A089270.
-/

namespace OMA.S_oeis_a356716

/-- Membership in OEIS A089270: positive integers represented by `x^2 + x * y - y^2`
with relatively prime integers `x, y`. -/
def IsA089270 (m : ℤ) : Prop :=
  0 < m ∧ ∃ x y : ℤ, Int.gcd x y = 1 ∧ x ^ 2 + x * y - y ^ 2 = m

/-- OEIS A356716 conjecture (i): for every `m > 5` in A089270, there exist integer sequences
`d, c, w` satisfying `d(n) = 3 * d(n - 2) - d(n - 4)`, `c(n) = d(n + 2) - d(n)`,
`w(n) = 8 * w(n - 2) - 8 * w(n - 4) + w(n - 6)` such that `(c(n)^2, -d(n)^2, -w(n))`
is a primitive solution to `2 * x^3 + 2 * y^3 + z^3 = m^3` for all `n >= 1`. -/
theorem main :
    ∀ m : ℤ, IsA089270 m → 5 < m →
      ∃ d c w : ℕ → ℤ,
        (∀ n ≥ 1,
          2 * (c n ^ 2) ^ 3 + 2 * (-(d n ^ 2)) ^ 3 + (-w n) ^ 3 = m ^ 3 ∧
          Int.gcd (c n ^ 2) (Int.gcd (-(d n ^ 2)) (-w n)) = 1) ∧
        (∀ n ≥ 5, d n = 3 * d (n - 2) - d (n - 4)) ∧
        (∀ n ≥ 1, c n = d (n + 2) - d n) ∧
        (∀ n ≥ 7, w n = 8 * w (n - 2) - 8 * w (n - 4) + w (n - 6)) := by
  sorry

end OMA.S_oeis_a356716
