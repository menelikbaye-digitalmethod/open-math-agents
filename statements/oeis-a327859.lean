import Mathlib

/-!
# OEIS A327859: non-squarefree n have a(n) not dividing n

Source: https://oeis.org/A327859

Credit: @max-otc

Claim: if n is not squarefree (n in A013929, so n ≥ 1), then a(n) does not divide n, where
a(n) = A276086(A003415(n)).
Conventions: A003415 is the arithmetic derivative, with a value of 0 at n = 0 and n = 1. A276086(m) is the
product of prime(i+1)^(d_i), where d_i are the digits of m in primorial base (digit 0 has base 2, then 3, 5, ...).
A013929 starts at offset 1, so n = 0 is excluded.
-/

namespace OMA.S_oeis_a327859

/-- Arithmetic derivative A003415: sum over primes p dividing n of (n/p) times the exponent of p. -/
def arithDeriv (n : ℕ) : ℕ :=
  ∑ p ∈ n.primeFactors, n / p * n.factorization p

/-- Primorial base exp-function with fuel: reads digits of n in mixed radix 2,3,5,... starting at the
k-th prime (0-indexed) and multiplies prime^digit. -/
noncomputable def expAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | f + 1, k, n =>
    if n = 0 then 1
    else (Nat.nth Nat.Prime k) ^ (n % Nat.nth Nat.Prime k) *
      expAux f (k + 1) (n / Nat.nth Nat.Prime k)

/-- A276086: primorial base exp-function (fuel n suffices since each step divides by at least 2). -/
noncomputable def primExp (n : ℕ) : ℕ := expAux n 0 n

/-- A327859: a(n) = A276086(A003415(n)). -/
noncomputable def a (n : ℕ) : ℕ := primExp (arithDeriv n)

theorem main : ∀ n : ℕ, 0 < n → ¬ Squarefree n → ¬ (a n ∣ n) := by
  sorry

end OMA.S_oeis_a327859
