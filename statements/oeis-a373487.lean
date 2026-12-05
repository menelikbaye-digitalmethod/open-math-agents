import Mathlib

/-!
# A373487 / A380527: the refuted conjecture of A380527

Source: https://oeis.org/A373487 and https://oeis.org/A380527

A373487 lists the numbers `k` such that `A276085(k)` is a multiple of `A003415(k)`. Its comment
(Antti Karttunen, Jan 28 2026) says that its nonsquarefree term `855523 = 67 * 113^2` *disproves the
conjecture I had made in A380527*. That conjecture reads (A380527):

*A380527: Numbers k such that k is a multiple of A327860(k), where A327860 is the arithmetic
derivative of the primorial base exp-function. It was conjectured that only terms of A276156 occur
here.*

`main` is that conjecture: every `k` that is a multiple of `A327860(k)` is a term of A276156.

Definitions used:
* Primorial base. Write `P_i = p_1 * ... * p_i` (`P_0 = 1`) for the product of the first `i` primes.
  Every `k` is uniquely `k = ∑ d_i * P_i` with `0 ≤ d_i < p_{i+1}`. The digit attached to the prime
  `p = p_{i+1}` has weight `P_i = primorial (p - 1)` (the product of the primes `< p`), so it is
  `digit p k = (k / primorial (p - 1)) % p`.
* A276086 (primorial base exp-function): `A276086(k) = ∏ p_{i+1} ^ d_i`. Only primes `p` with
  `primorial (p - 1) ≤ k` can carry a nonzero digit, and these satisfy `p ≤ k + 1`, so the product
  is taken over the primes `< k + 2`.
* A003415 (arithmetic derivative): `n' = ∑_{p ∣ n} v_p(n) * (n / p)`, with `0' = 1' = 0`.
* A327860(k) = A003415(A276086(k)).
* A276156: the numbers whose primorial base digits are all `0` or `1` (equivalently, sums of
  distinct primorials, the binary expansion of `n` reread in primorial base).
* "k is a multiple of A327860(k)" is `A327860 k ∣ k` (this includes `k = 0`, the first term of
  A380527).
-/

namespace OMA.S_oeis_a373487

/-- The primorial base digit of `k` attached to the prime `p`, whose weight is
`primorial (p - 1)`, the product of all primes `< p`. -/
def digit (p k : ℕ) : ℕ := k / primorial (p - 1) % p

/-- A276086: the primorial base exp-function `∏ p ^ (digit p k)`. -/
def primorialExp (k : ℕ) : ℕ :=
  ∏ p ∈ (Finset.range (k + 2)).filter Nat.Prime, p ^ digit p k

/-- A003415: the arithmetic derivative. -/
def arithDeriv (n : ℕ) : ℕ :=
  ∑ p ∈ n.primeFactors, n.factorization p * (n / p)

/-- A327860: the arithmetic derivative of the primorial base exp-function. -/
def a327860 (k : ℕ) : ℕ := arithDeriv (primorialExp k)

/-- `k` is a term of A276156: all its primorial base digits are at most `1`. -/
def InA276156 (k : ℕ) : Prop := ∀ p : ℕ, p.Prime → digit p k ≤ 1

/-- The conjecture of A380527, refuted in A373487 by the term `855523 = 67 * 113 ^ 2`. -/
theorem main : ∀ k : ℕ, a327860 k ∣ k → InA276156 k := by
  sorry

end OMA.S_oeis_a373487
