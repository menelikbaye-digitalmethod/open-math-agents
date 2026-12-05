import Mathlib

/-!
# OEIS A262061: a weaker form of Firoozbakht's conjecture

Source: https://oeis.org/A262061
Credit: Sudharsan Rajendiran

A262061(n) is the least prime `prime(i)` such that `prime(i)^(1+1/i) - prime(i) > n`. The entry recalls
Firoozbakht's conjecture (1982), `prime(n+1) < prime(n)^(1+1/n)` for all `n`, which can be rewritten as
`(log(prime(n+1))/log(prime(n)))^n < (1+1/n)^n`, and notes that this suggests a weaker conjecture:
`(log(prime(n+1))/log(prime(n)))^n < e` for all `n ≥ 1`. We state this weaker conjecture.

Conventions: `prime n` is the `n`-th prime with `prime 1 = 2`, i.e. `Nat.nth Nat.Prime (n - 1)`;
`e = Real.exp 1` and `log = Real.log`.
-/

namespace OMA.S_oeis_a262061

/-- The `n`-th prime, 1-indexed: `prime 1 = 2`. -/
noncomputable def prime (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- The weaker Firoozbakht-type conjecture: `(log prime(n+1) / log prime(n))^n < e` for all `n ≥ 1`. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n →
      (Real.log (prime (n + 1)) / Real.log (prime n)) ^ n < Real.exp 1 := by
  sorry

end OMA.S_oeis_a262061
