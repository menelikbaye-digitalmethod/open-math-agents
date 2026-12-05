import Mathlib

/-!
# OEIS A337476: position of the first occurrence of n in A337474

Source: https://oeis.org/A337476
Credit: Sudharsan Rajendiran

A337476(n) (offset 0) is the position of the first occurrence of `n` in A337474, where A337474(m)
(offset 1) is the number of prime shifts `x ↦ A003961(x)` needed before the result is deficient,
when starting from `x = A108951(m)`, the primorial inflation of `m`. Antti Karttunen conjectured
(Sep 18 2026) that for `n ≥ 2`, `a(n) = A000040(A396829(n))`, where A396829(n) is the least number
of prime factors of any squarefree abundant number whose least prime factor is `prime(n)`.

Conventions: A108951 is multiplicative with `p^e ↦ (p#)^e` (`primorial p`, the product of the
primes `≤ p`); A003961 is multiplicative with `p^e ↦ q^e`, `q` the next prime after `p`, written
`Nat.nth Nat.Prime (Nat.primeCounting p)`; `x` is deficient iff `σ(x) < 2x` and abundant iff
`σ(x) > 2x`, with `σ(x) = Sum_{d | x} d`. `prime(i)` (1-indexed) is `Nat.nth Nat.Prime (i - 1)`.
Least elements are taken with `sInf` (junk `0` for an empty set); the conjectured identity forces the
first occurrence to exist.
-/

namespace OMA.S_oeis_a337476

/-- A108951: primorial inflation, multiplicative with `p^e ↦ (p#)^e`. -/
def infl (n : ℕ) : ℕ := n.factorization.prod fun p e => primorial p ^ e

/-- A003961: prime shift, multiplicative with `p^e ↦ nextprime(p)^e`. -/
noncomputable def shift (x : ℕ) : ℕ :=
  x.factorization.prod fun p e => Nat.nth Nat.Prime (Nat.primeCounting p) ^ e

/-- `x` is deficient: `σ(x) < 2x`. -/
def IsDeficient (x : ℕ) : Prop := ∑ d ∈ x.divisors, d < 2 * x

/-- A337474(m): the least number `k` of prime shifts after which `A108951(m)` becomes deficient. -/
noncomputable def A337474 (m : ℕ) : ℕ := sInf {k | IsDeficient (shift^[k] (infl m))}

/-- A337476(n): the least `m ≥ 1` with `A337474(m) = n`. -/
noncomputable def a (n : ℕ) : ℕ := sInf {m | 1 ≤ m ∧ A337474 m = n}

/-- A396829(n): the least number of prime factors of a squarefree abundant number whose least
prime factor is `prime(n)`. -/
noncomputable def A396829 (n : ℕ) : ℕ :=
  sInf {k | ∃ m : ℕ, Squarefree m ∧ m.minFac = Nat.nth Nat.Prime (n - 1) ∧
    m.primeFactors.card = k ∧ 2 * m < ∑ d ∈ m.divisors, d}

theorem main : ∀ n : ℕ, 2 ≤ n → a n = Nat.nth Nat.Prime (A396829 n - 1) := by
  sorry

end OMA.S_oeis_a337476
