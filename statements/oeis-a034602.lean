import Mathlib

/-!
# A034602: Wolstenholme quotient W_p = (binomial(2p-1,p) - 1)/p^3 for prime p=A000040(n).

Source: https://oeis.org/A034602 (general formula: https://oeis.org/A223886)
Credit: @kristianstoyl

The conjecture listed in the entry (comment by Alexander R. Povolotsky, Apr 18 2013):
* The values of this sequence's terms are replicated by conjectured general formula, given in
  A223886 (and also added to the formula section here) for k=2, j=1 and n>=3.
The formula section of the entry spells it out:
* a(n) = (binomial(j*k*prime(n), j*prime(n)) - binomial(k*j, j)) / (k*prime(n)^3) for k=2, j=1,
  and n>=3.
The general formula of A223886 (conjectured there, after Gary Detlefs, to give integers for all
sufficiently large primes) is (binomial(j*k*prime(n), j*prime(n)) - binomial(k*j, j))/(k*prime(n)^3).

The statement says, for every n >= 3 (the offset of A034602 is 3, so prime(n) >= 5):
1. the Wolstenholme quotient is an integer: prime(n)^3 divides binomial(2*prime(n)-1, prime(n)) - 1;
2. the general formula with k = 2, j = 1 gives an integer: 2*prime(n)^3 divides
   binomial(1*2*prime(n), 1*prime(n)) - binomial(2*1, 1);
3. the two values agree: a(n) = general(2, 1, n).

Conventions (interpretation choices):
- `prime n` is the n-th prime with prime(1) = 2, that is `Nat.nth Nat.Prime (n - 1)`
  (`Nat.nth` counts from 0); the statement only uses n >= 3.
- Everything is in the natural numbers. `a n` and `general k j n` are defined with natural
  (floor) division and natural subtraction; parts 1 and 2 state that the divisions that occur
  are exact, so that part 3 is an equality of the actual rational values. The subtractions do
  not truncate (binomial(2p-1, p) >= 1 and binomial(2p, p) >= 2).
- The comment says the terms of this sequence are replicated by the general formula; the
  conjectural content of the general formula is that it produces integers, which is why
  integrality (parts 1 and 2) is included and not only the equality of the two expressions.

Data check: `Nat.nth` cannot be evaluated, so the check uses the primes directly: evaluated in
Lean, (binomial(2p-1, p) - 1)/p^3 for p = 5, 7, 11, 13, 17, 19, 23, 29, 31 gives the 9 DATA terms
of A034602 (1, 5, 265, 2367, 237493, 2576561, 338350897, 616410400171, 7811559753873), all nine
divisions are exact, and (binomial(2p, p) - 2)/(2*p^3) gives the same nine values.
-/

namespace OMA.S_oeis_a034602

/-- The n-th prime, with `prime 1 = 2` (A000040). -/
noncomputable def prime (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- OEIS A034602 (offset 3): the Wolstenholme quotient `(binomial(2p-1, p) - 1)/p^3` for
`p = prime n`. -/
noncomputable def a (n : ℕ) : ℕ :=
  ((2 * prime n - 1).choose (prime n) - 1) / prime n ^ 3

/-- The general formula of A223886:
`(binomial(j*k*prime(n), j*prime(n)) - binomial(k*j, j)) / (k*prime(n)^3)`. -/
noncomputable def general (k j n : ℕ) : ℕ :=
  ((j * k * prime n).choose (j * prime n) - (k * j).choose j) / (k * prime n ^ 3)

/-- For `n ≥ 3` the Wolstenholme quotient is an integer, the general formula of A223886 with
`k = 2`, `j = 1` is an integer, and the two agree. -/
theorem main : ∀ n : ℕ, 3 ≤ n →
    (prime n ^ 3 ∣ (2 * prime n - 1).choose (prime n) - 1) ∧
    (2 * prime n ^ 3 ∣ (1 * 2 * prime n).choose (1 * prime n) - (2 * 1).choose 1) ∧
    a n = general 2 1 n := by
  sorry

end OMA.S_oeis_a034602
