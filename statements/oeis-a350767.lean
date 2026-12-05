import Mathlib

/-!
# OEIS A350767: least unused k whose divisor count properly divides or is properly divided

Source: https://oeis.org/A350767
Credit: Sudharsan Rajendiran

A350767: `a(1) = 1`. Thereafter, `a(n+1)` is the least unused number `k` such that either `d(j(n))`
properly divides `d(k)` or `d(k)` properly divides `d(j(n))`, where `j(n) = a(n) + 1` and `d` is the
divisor counting function A000005. Here `x` properly divides `y` means `x ∣ y` and `x ≠ y`.

The OEIS entry conjectures that this is a permutation of the
positive integers, and that numbers with the same number of divisors appear in their natural order.
We state both as a conjunction: `Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}`, and for `1 ≤ m < n` with
`d(a m) = d(a n)` we have `a m < a n`.

Conventions: `terms k` is the list `[a(k+1), ..., a(1)]` (newest first); `terms 0 = [1]`.
`next l` is the least `k ≥ 1` not in `l` satisfying the divisor condition with `j = head l + 1`
(such `k` always exist, e.g. numbers with `2 * d(j)` divisors). `a n = (terms n).reverse.getD (n - 1) 0`
for `n ≥ 1` (offset 1).
-/

namespace OMA.S_oeis_a350767

/-- The divisor counting function `d(n)` (A000005). -/
def d (n : ℕ) : ℕ := n.divisors.card

/-- The next term after the terms `l` (newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ k ∉ l ∧ d k ≠ d (l.headD 0 + 1) ∧
    (d (l.headD 0 + 1) ∣ d k ∨ d k ∣ d (l.headD 0 + 1))}

/-- `terms k = [a(k+1), ..., a(1)]`, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => next (terms k) :: terms k

/-- A350767(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms n).reverse.getD (n - 1) 0

theorem main :
    Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} ∧
      ∀ m n : ℕ, 1 ≤ m → m < n → d (a m) = d (a n) → a m < a n := by
  sorry

end OMA.S_oeis_a350767
