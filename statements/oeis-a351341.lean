import Mathlib

/-!
# OEIS A351341: least m with n = x^4 + y^4 - (z^3 + m^3), z ≤ m

Source: https://oeis.org/A351341
Credit: Sudharsan Rajendiran

A351341(n) (offset 0) is the least nonnegative integer `m` such that `n = x^4 + y^4 - (z^3 + m^3)`
for some nonnegative integers `x, y, z` with `z ≤ m`. Zhi-Wei Sun (Feb 2022) made three
conjectures:
1. Let `k` be 4 or 5. Then each integer can be written as `x^k + y^k - (z^3 + w^3)` with
   `x, y, z, w` nonnegative integers (for `k = 4` this says that `a(n)` exists for all `n`).
2. Let `k` be among 4, 5, 6 and 7. Then any integer can be written as `x^k + y^k - (z^2 + w^2)` with
   `x, y, z, w` nonnegative integers.
3. For any integer `k > 3`, there are no nonnegative integers `x, y, z, w` such that
   `x^k + y^k - (z^k + w^k) = 3`.
We state all three, as a conjunction.

Conventions: each integer means each `n : ℤ` (negative ones included, as the examples of the entry
show, e.g. `-4` for `k = 5`); the variables are natural numbers cast to `ℤ`. Conjecture 3 is written
without subtraction as `x^k + y^k ≠ z^k + w^k + 3` in `ℕ`.
-/

namespace OMA.S_oeis_a351341

theorem main :
    (∀ k ∈ ({4, 5} : Finset ℕ), ∀ n : ℤ, ∃ x y z w : ℕ,
      n = (x : ℤ) ^ k + (y : ℤ) ^ k - ((z : ℤ) ^ 3 + (w : ℤ) ^ 3)) ∧
    (∀ k ∈ ({4, 5, 6, 7} : Finset ℕ), ∀ n : ℤ, ∃ x y z w : ℕ,
      n = (x : ℤ) ^ k + (y : ℤ) ^ k - ((z : ℤ) ^ 2 + (w : ℤ) ^ 2)) ∧
    (∀ k : ℕ, 3 < k → ∀ x y z w : ℕ, x ^ k + y ^ k ≠ z ^ k + w ^ k + 3) := by
  sorry

end OMA.S_oeis_a351341
