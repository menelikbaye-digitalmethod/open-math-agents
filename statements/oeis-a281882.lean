import Mathlib

/-!
# Primes `p` for which `τ(σ(p))` is prime (OEIS A281882)

Source: https://oeis.org/A281882 (CC BY-SA 4.0).
Credit: @timehub-uk

`A281882` lists the numbers `n` such that `τ(σ(n))` is prime, where `σ(n)` is the sum of the
divisors of `n` and `τ(m)` the number of divisors of `m`. The entry records the conjecture that
`2` and `3` are the only primes in the sequence, together with a proof by C. R. Greathouse IV:
for an odd prime `p`, `σ(p) = p + 1` is even, so `τ(p + 1)` is composite unless `p + 1 = 2^k`,
and then `p = 2^k - 1` is divisible by `2^(k/2) - 1`, which exceeds `1` once `p > 3`. `main`
states that a prime `p` is in the sequence exactly when `p = 2` or `p = 3`.

Formalization notes:
* `σ(n)` is `ArithmeticFunction.sigma 1 n` and `τ(m)` is `m.divisors.card`.
* Both directions are stated: `τ(σ(2)) = τ(3) = 2` and `τ(σ(3)) = τ(4) = 3` are prime.
-/

namespace OMA.S_oeis_a281882

/-- `n` is in OEIS A281882: the number of divisors of `σ(n)` is prime. -/
def IsTerm (n : ℕ) : Prop :=
  (ArithmeticFunction.sigma 1 n).divisors.card.Prime

/-- The only primes in OEIS A281882 are `2` and `3`. -/
theorem main : ∀ p : ℕ, p.Prime → (IsTerm p ↔ p = 2 ∨ p = 3) := by
  sorry

end OMA.S_oeis_a281882
