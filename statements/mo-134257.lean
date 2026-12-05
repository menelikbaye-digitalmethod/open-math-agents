import Mathlib

/-!
# On the primitive prime divisors of q^n-1

Source: https://mathoverflow.net/questions/134257
Credit: @JeremyDevs

Question (MathOverflow 134257, 2013). Let `q = p^α` be a prime power. Call `r` a primitive prime
divisor of `q^n - 1` if `r ∣ q^n - 1` but `r ∤ q^i - 1` for each `1 ≤ i ≤ n - 1`; the set of all
primitive prime divisors of `q^n - 1` is denoted `π_n(q)`. Let `q = p^α` and `q' = r^β` where
`r` and `p` are odd prime numbers and `α, β` are natural numbers, and let `p ∣ q' - 1` and
`r ∣ q - 1`. Is it possible that `π_m(q) = π_m(q')` for each `3 ≤ m ≤ 10`? The asker suspects it
is impossible.

`main` states that it is impossible.

Conventions:
* `α, β ≥ 1` (so that `q, q'` are prime powers); `ppd q n` is the set `π_n(q)`, with truncated
  subtraction in `ℕ` (harmless since `q^i ≥ 1`).
-/

namespace OMA.S_mo_134257

/-- The set `π_n(q)` of primitive prime divisors of `q^n - 1`. -/
def ppd (q n : ℕ) : Set ℕ :=
  {r | r.Prime ∧ r ∣ q ^ n - 1 ∧ ∀ i, 1 ≤ i → i < n → ¬ r ∣ q ^ i - 1}

/-- For odd primes `p, r` with `p ∣ r^β - 1` and `r ∣ p^α - 1`, the sets of primitive prime
divisors `π_m(p^α)` and `π_m(r^β)` cannot agree for all `3 ≤ m ≤ 10`. -/
theorem main : ∀ p r α β : ℕ, p.Prime → r.Prime → Odd p → Odd r → 0 < α → 0 < β →
    p ∣ r ^ β - 1 → r ∣ p ^ α - 1 →
    ¬ ∀ m, 3 ≤ m → m ≤ 10 → ppd (p ^ α) m = ppd (r ^ β) m := by
  sorry

end OMA.S_mo_134257
