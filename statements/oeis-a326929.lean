import Mathlib

/-!
# A326929: numbers whose divisors and arithmetic mean of divisors are
palindromic

Source: https://oeis.org/A326929
Credit: @gaudinfrederic

Definition (OEIS): numbers `k` such that all divisors of `k` are
palindromic (in base `10`) and the arithmetic mean of the divisors of
`k` is a palindrome.

Conjecture (verbatim in the comments of A326929, Chai Wah Wu):
`(4*10^A259050(n) - 7)/3` and `(8*10^A259050(n) - 14)/3` are terms,
and it is conjectured that all terms `> 10` are of one of these two
forms — where A259050 enumerates the `k` such that `3*R_k + 10^k - 2`
is prime (`R_k = (10^k - 1)/9` the base-`10` repunit of length `k`).

## Encoding

* `Pal m` says the base-`10` digit list of `m` reads the same
  backwards.
* `inA a` is the A259050 predicate on `a`; `spec k` is the sequence
  membership predicate (all divisors palindromic and the divisor mean
  an integral palindrome).
-/

namespace OMA.S_oeis_a326929

/-- `m` is a palindrome in base `10`. -/
def Pal (m : ℕ) : Prop :=
  (Nat.digits 10 m).reverse = Nat.digits 10 m

/-- The A259050 predicate: `3*R_k + 10^k - 2` is prime, with
`R_k = (10^k - 1)/9` the repunit of length `k`. -/
def inA (k : ℕ) : Prop :=
  (3 * ((10 ^ k - 1) / 9) + 10 ^ k - 2).Prime

/-- Membership in A326929: every divisor of `k` is a base-`10`
palindrome and the arithmetic mean of the divisors is an integer
palindrome. -/
def spec (k : ℕ) : Prop :=
  (∀ d ∈ k.divisors, Pal d) ∧
    k.divisors.sum id % k.divisors.card = 0 ∧
      Pal (k.divisors.sum id / k.divisors.card)

/-- The conjecture of A326929: every term `t > 10` has the form
`(4*10^a - 7)/3` or `(8*10^a - 14)/3` for some `a` in A259050. -/
theorem main :
    ∀ t : ℕ, 10 < t → spec t →
      ∃ a : ℕ, inA a ∧
        (t = (4 * 10 ^ a - 7) / 3 ∨ t = (8 * 10 ^ a - 14) / 3) := by
  sorry

end OMA.S_oeis_a326929
