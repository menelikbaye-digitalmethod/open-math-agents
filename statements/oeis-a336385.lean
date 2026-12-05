import Mathlib

/-!
# OEIS A336385: conjecture a(n) > 2 for composite n

Source: https://oeis.org/A336385
Credit: @max-otc

a(n) is the number of k = x*y (x, y positive integers) with phi(k) = n*(phi(x) + phi(y)), offset 1.
Here a(n) counts distinct values k for which some such pair (x, y) exists.
Claim: a(n) > 2 whenever n is composite (n > 1 and not prime).
-/

namespace OMA.S_oeis_a336385

/-- The set of k = x*y with positive x, y such that phi(k) = n*(phi(x)+phi(y)). -/
def S (n : ℕ) : Set ℕ :=
  {k | ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x * y = k ∧
    Nat.totient k = n * (Nat.totient x + Nat.totient y)}

/-- a(n): the number of such k. -/
noncomputable def a (n : ℕ) : ℕ := (S n).ncard

theorem main : ∀ n : ℕ, 1 < n → ¬ n.Prime → 2 < a n := by
  sorry

end OMA.S_oeis_a336385
