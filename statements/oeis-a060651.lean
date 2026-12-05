import Mathlib

/-!
# A060651: Smallest odd prime p such that Q(sqrt(-p)) has class number 2n+1.

Source: https://oeis.org/A060651
Credit: @jsnider3

Formalizes the conjecture of Jianing Song (Jul 20 2022) recorded in A060651:
Conjecture: a(n) = A002146(n) for all n >= 1. That is to say, A002148(n) > A002146(n) for all n >= 1.

Conventions:
* For k >= 1, Q(sqrt(-k)) is `AdjoinRoot (X^2 + k)` over Q, as in
  FormalConjectures/Wikipedia/ClassNumberProblem.lean (X^2 + k is irreducible over Q for k >= 1), and
  `h k` is its class number `NumberField.classNumber`.
* All three sequences have offset 0 and use `sInf`, which is 0 when no such prime exists:
  `a n` is the least odd prime p with h(p) = 2n + 1 (A060651), `c n` the least prime p == 7 (mod 8)
  with h(p) = 2n + 1 (A002146). Counting reduced binary quadratic forms reproduces the listed terms
  3, 23, 47, 71, 199, 167, ... of A060651 and 7, 23, 47, 71, 199, 167, ... of A002146.
* The conjecture is stated in its first form, a(n) = A002146(n) for all n >= 1. (As noted in
  A060651, such primes are == 3 (mod 4), so a(n) = min(A002146(n), A002148(n)), where A002148(n) is
  the least prime p == 3 (mod 8) with class number 2n + 1; this gives the reformulation.)
-/

namespace OMA.S_oeis_a060651

open Polynomial

open Classical in
/-- The class number of Q(sqrt(-k)) (and 0 if X^2 + k were reducible, which does not happen for
k >= 1). -/
noncomputable def h (k : ℕ) : ℕ :=
  if hk : Irreducible (X ^ 2 + C (k : ℚ)) then
    have := Fact.mk hk
    NumberField.classNumber (AdjoinRoot (X ^ 2 + C (k : ℚ)))
  else 0

/-- A060651 (offset 0): the least odd prime p such that Q(sqrt(-p)) has class number 2n + 1. -/
noncomputable def a (n : ℕ) : ℕ := sInf {p : ℕ | p.Prime ∧ Odd p ∧ h p = 2 * n + 1}

/-- A002146 (offset 0): the least prime p == 7 (mod 8) such that Q(sqrt(-p)) has class number
2n + 1. -/
noncomputable def c (n : ℕ) : ℕ := sInf {p : ℕ | p.Prime ∧ p % 8 = 7 ∧ h p = 2 * n + 1}

/-- Song's conjecture recorded in A060651. -/
theorem main : ∀ n : ℕ, 1 ≤ n → a n = c n := by
  sorry

end OMA.S_oeis_a060651
