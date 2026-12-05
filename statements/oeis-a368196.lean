import Mathlib

/-!
# OEIS A368196: Trajectories of the prime-gap / x + primepi(x) map reach 2

Source: https://oeis.org/A368196
Credit: Sudharsan Rajendiran

A368196 (offset 4) is the irregular triangle whose row `n` is the trajectory starting from `n` and
ending with 2 of the map `x -> A368241(x)`, where A368241(x) = `x - prevprime(x)` if `x` is prime,
`x + primepi(x)` otherwise, and A368241(2) = 2. The entry conjectures that every starting `n`
reaches 2 eventually. We state: for every `n ≥ 4` there is `k` with `f^[k] n = 2`.

Conventions: `prevprime(x)` is the largest prime `< x`; `primepi(x)` is `Nat.primeCounting x`, the
number of primes `≤ x`. Starting values are `n ≥ 4`, matching the offset of the triangle (the
starts 1 and 3 lead to the fixed point 1). The definitions reproduce the listed data of A368241 and
of A368196 (checked numerically).
-/

namespace OMA.S_oeis_a368196

/-- The largest prime less than `x`. -/
noncomputable def prevPrime (x : ℕ) : ℕ := sSup {p : ℕ | p.Prime ∧ p < x}

/-- The map A368241. -/
noncomputable def f (x : ℕ) : ℕ :=
  if x = 2 then 2 else if x.Prime then x - prevPrime x else x + Nat.primeCounting x

theorem main : ∀ n : ℕ, 4 ≤ n → ∃ k : ℕ, f^[k] n = 2 := by
  sorry

end OMA.S_oeis_a368196
