import Mathlib

/-!
# OEIS A392184: least k with omega(k) omega(k+1) omega(k+2) = n

Source: https://oeis.org/A392184
Credit: Sudharsan Rajendiran

A392184(n) is the least `k` for which `omega(k) omega(k+1) omega(k+2) = n`, where `omega = A001221`
is the number of distinct prime factors, or -1 if no such `k` exists (offset 0). Vaclav Kotesovec
(Jan 2026) shows that for primes `p > 2`, `A002110(p) - 1 <= a(p) <= A075590(p) - 1`, and
conjectures that `a(p) = A075590(p) - 1`, where A075590(n) is the smallest number with `n`
distinct prime divisors which is the average of a twin prime pair. We state this conjecture.

Conventions: `k` ranges over positive integers (the data start with `a(0) = 1`; in Mathlib
`omega 0 = 0`). `omega m = m.primeFactors.card`. `a` is `ℤ`-valued with the `-1` convention
(`Nat.find` under `open Classical`). A075590(n) is `sInf` of the numbers `t` with `n` distinct prime
divisors such that `t - 1` and `t + 1` are both prime.
-/

namespace OMA.S_oeis_a392184

/-- `omega m`: the number of distinct prime factors of `m` (A001221). -/
def omega (m : ℕ) : ℕ := m.primeFactors.card

open Classical in
/-- A392184(n). -/
noncomputable def a (n : ℕ) : ℤ :=
  if h : ∃ k : ℕ, 0 < k ∧ omega k * omega (k + 1) * omega (k + 2) = n then (Nat.find h : ℤ)
  else -1

/-- A075590(n): the smallest number with `n` distinct prime divisors which is the average of a
twin prime pair. -/
noncomputable def A075590 (n : ℕ) : ℕ :=
  sInf {t | omega t = n ∧ (t - 1).Prime ∧ (t + 1).Prime}

theorem main : ∀ p : ℕ, p.Prime → 2 < p → a p = (A075590 p : ℤ) - 1 := by
  sorry

end OMA.S_oeis_a392184
