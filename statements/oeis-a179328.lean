import Mathlib

/-!
# OEIS A179328: smallest prime q with prime denominator of (q-p)/(r-q)

Source: https://oeis.org/A179328
Credit: @max-otc

a(n) is the smallest prime q > a(n-1) such that, for the previous prime p and the next prime r,
the fraction (q-p)/(r-q) in lowest terms has denominator prime(n), or 0 if no such prime exists.
Conjecture: a(n) > 0 for all n ≥ 1.
Conventions: offset 1, with a 0 = 0 as a starting value (so a(1) is the least prime q > 0 that works).
Here prime(n) is `Nat.nth Nat.Prime (n-1)`. The previous and next primes of a prime q are
`Nat.nth Nat.Prime (Nat.count Nat.Prime q ∓ 1)`. The empty case gives 0 via `sInf ∅ = 0`.
-/

namespace OMA.S_oeis_a179328

/-- The sequence: `a 0 = 0` (starting value), and `a (n+1)` is the least prime `q > a n`
whose fraction `(q-p)/(r-q)` has denominator `prime (n+1) = Nat.nth Nat.Prime n`
(0 if no such prime exists). -/
noncomputable def a : ℕ → ℕ
  | 0 => 0
  | (n + 1) =>
    sInf {q : ℕ | q.Prime ∧ a n < q ∧
      ((((q - Nat.nth Nat.Prime (Nat.count Nat.Prime q - 1) : ℕ) : ℚ) /
        ((Nat.nth Nat.Prime (Nat.count Nat.Prime q + 1) - q : ℕ) : ℚ)).den
        = Nat.nth Nat.Prime n)}

theorem main : ∀ n : ℕ, 1 ≤ n → 0 < a n := by
  sorry

end OMA.S_oeis_a179328
