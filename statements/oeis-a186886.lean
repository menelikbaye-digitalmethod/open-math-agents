import Mathlib

/-!
# OEIS A186886: least number with n distinct prime factors and irreducible Stern polynomial

Source: https://oeis.org/A186886
Credit: Sudharsan Rajendiran

A186886(n) is the least number `k` having exactly `n` distinct prime divisors such that the Stern
polynomial `B(k, x)` is irreducible. Maciej Ulas and Oliwia Ulas conjecture (Conjecture 6.5) that
`a(n)` exists for all `n`. Antti Karttunen (Dec 09 2025) notes `a(n) ≥ A002110(n+2)/6` for `n > 1`
and conjectures equality from `n = 5` onward, i.e. `a(n) = 5 * 7 * 11 * ... * prime(n+2)`. We state
both conjectures as a conjunction.

Conventions: offset 1. The Stern polynomials are `B(0) = 0`, `B(1) = 1`, `B(2m) = x B(m)`,
`B(2m+1) = B(m) + B(m+1)` (A125184), in `ℤ[X]`; irreducibility is `Irreducible` in `ℤ[X]` (the
relevant `B(k)` have constant term 1, hence are primitive). Distinct prime divisors are counted by
`k.primeFactors.card`. `Nat.nth Nat.Prime i` is the `(i+1)`-th prime, so
`∏ i ∈ Finset.range n, Nat.nth Nat.Prime (i + 2)` is the product of the `n` primes from 5 to
`prime(n+2)`, which equals `A002110(n+2)/6`.
-/

namespace OMA.S_oeis_a186886

open Polynomial in
/-- The Stern polynomial `B(n, x)`. -/
noncomputable def B : ℕ → Polynomial ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 =>
    if h : (n + 2) % 2 = 0 then X * B ((n + 2) / 2)
    else B ((n + 2) / 2) + B ((n + 2) / 2 + 1)
decreasing_by all_goals omega

/-- The numbers with exactly `n` distinct prime factors whose Stern polynomial is irreducible. -/
def S (n : ℕ) : Set ℕ := {k : ℕ | k.primeFactors.card = n ∧ Irreducible (B k)}

/-- Conjectures: `a(n)` exists for all `n ≥ 1`, and for `n ≥ 5` it is `5 * 7 * ... * prime(n+2)`. -/
theorem main :
    (∀ n : ℕ, 1 ≤ n → (S n).Nonempty) ∧
    (∀ n : ℕ, 5 ≤ n → IsLeast (S n) (∏ i ∈ Finset.range n, Nat.nth Nat.Prime (i + 2))) := by
  sorry

end OMA.S_oeis_a186886
