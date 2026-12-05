import Mathlib

/-!
# A333828: The 20-adic integer x = ...70D9AE7F1DI8 satisfying x^5 = x.

Source: https://oeis.org/A333828
Credit: @timlantin

The source comment (Patrick A. Thomas, Apr 07 2020) reads, verbatim:

  Conjecture: There exists a nontrivial n-adic integer x satisfying x^5 = x, and x^2, x^3, and
  x^4 are not x, if and only if n has a prime factor of the form 4k+1. Further, there is one
  nontrivial pair (x and -x) for each different prime factor of the form 4k+1.

This file states the FIRST sentence (the if and only if), for every base n >= 2.

Reading of the source:
* An n-adic integer is an element of the inverse limit of the rings Z/n^k: a family
  x k : ZMod (n ^ k) that is compatible with the reduction maps Z/n^(k+1) -> Z/n^k
  (`IsNAdic`). Mathlib's `PadicInt` only covers prime bases, and the source is about composite
  bases such as 20, so the inverse limit is spelled out. Ring operations are levelwise, so
  x^5 = x means `∀ k, x k ^ 5 = x k`, and x^j is not x means `¬ ∀ k, x k ^ j = x k`.
* The word nontrivial in the first sentence is taken to be what the sentence itself spells
  out: x^2, x^3 and x^4 are not x. (This already excludes 0 and 1, and also -1 and every
  other solution of x^3 = x.)
* A prime factor of the form 4k+1 is a prime p dividing n with p % 4 = 1.
* The base ranges over n >= 2, the bases for which n-adic integers are defined.

The SECOND sentence is deliberately omitted, because it is ambiguous. It has two readings:
(a) an exact count: the number of pairs {x, -x} of such x equals the number of distinct prime
    factors of n of the form 4k+1;
(b) a correspondence: each prime factor p of the form 4k+1 contributes such a pair (a primitive
    fourth root of unity in the p-component and 0 in the other components).
Reading (b) is true. Reading (a), with nontrivial meaning what the first sentence spells out,
fails at n = 20, the base of this very sequence: Z_20 = Z_2 x Z_5, the solutions of x^5 = x
are the 15 pairs (u, v) with u in {0, 1, -1} and v in {0, 1, -1, i, -i}, and the 6 of them
with v = i or v = -i have x^2, x^3, x^4 not x. That is 3 pairs for one prime factor of the
form 4k+1 (in general the count of such x is 5^a 3^b - 3^(a+b), with a primes of the form 4k+1
and b other primes). The source does not define nontrivial for the second sentence, so no
count is stated here.
-/

namespace OMA.S_oeis_a333828

/-- `x` is an n-adic integer: a family of residues `x k` modulo `n ^ k`, compatible with the
reduction maps from `ZMod (n ^ (k + 1))` to `ZMod (n ^ k)`. -/
def IsNAdic (n : ℕ) (x : (k : ℕ) → ZMod (n ^ k)) : Prop :=
  ∀ k : ℕ, ZMod.castHom (pow_dvd_pow n (Nat.le_succ k)) (ZMod (n ^ k)) (x (k + 1)) = x k

theorem main :
    ∀ n : ℕ, 2 ≤ n →
      ((∃ x : (k : ℕ) → ZMod (n ^ k), IsNAdic n x ∧
          (∀ k : ℕ, x k ^ 5 = x k) ∧
          (¬ ∀ k : ℕ, x k ^ 2 = x k) ∧
          (¬ ∀ k : ℕ, x k ^ 3 = x k) ∧
          (¬ ∀ k : ℕ, x k ^ 4 = x k)) ↔
        (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p % 4 = 1)) := by
  sorry

end OMA.S_oeis_a333828
