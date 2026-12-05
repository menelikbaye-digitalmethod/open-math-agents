import Mathlib

/-!
# OEIS A348749: odd k with A064989(sigma(k)) > A064989(k); products of coprime terms, and squares of primes under Legendre's conjecture

Source: https://oeis.org/A348749

A348749: "Odd numbers k for which A064989(sigma(k)) > A064989(k), where A064989 shifts the prime
factorization one step towards lower primes, and sigma is the sum of divisors function."

Comment (Robert Israel, Nov 12 2024): "If a and b are terms and are coprime, then a * b is a term.
If p > 2 is in A053182, Legendre's conjecture implies p^2 is in this sequence."

Conventions.
* `prevPrime q` is the largest prime `< q` (`Nat.findGreatest`, value 0 if there is none).
* `shift` is A064989, "multiplicative with a(2^e) = 1 and a(p^e) = prevprime(p)^e for odd primes
  p", written as the product over the prime factors of `n` with multiplicity of `1` (for the
  factor 2) or `prevPrime q` (for an odd prime factor `q`). Its first 30 values 1, 1, 2, 1, 3, 2,
  5, 1, 4, 3, 7, 2, 11, 5, 6, 1, 13, 4, 17, 3, 10, 7, 19, 2, 9, 11, 8, 5, 23, 6 agree with the DATA
  of A064989 (checked with `#eval`).
* `IsTerm k` is membership in A348749; sigma is `ArithmeticFunction.sigma 1`. Filtering `k < 630`
  gives exactly the 19 DATA terms 9, 25, 45, 49, 75, 81, 117, 121, 225, 243, 289, 325, 333, 405,
  441, 529, 549, 605, 625 (checked with `#eval`).
* A053182 is "primes p such that p^2 + p + 1 is prime".
* Legendre's conjecture: for every integer `k ≥ 1` there is a prime `p` with `k^2 < p < (k+1)^2`.
  It appears only as a hypothesis of the second part; the statement does not assert it.
* Both sentences of the comment are stated, as a conjunction.

Credit: @kristianstoyl
-/

namespace OMA.S_oeis_a348749

/-- The largest prime smaller than `q` (0 if there is none). -/
def prevPrime (q : ℕ) : ℕ := Nat.findGreatest Nat.Prime (q - 1)

/-- A064989: multiplicative with `a(2^e) = 1` and `a(p^e) = prevprime(p)^e` for odd primes `p`. -/
def shift (n : ℕ) : ℕ :=
  (n.primeFactorsList.map fun q => if q = 2 then 1 else prevPrime q).prod

/-- Membership in A348749: odd `k` with `A064989(sigma(k)) > A064989(k)`. -/
def IsTerm (k : ℕ) : Prop := k % 2 = 1 ∧ shift k < shift (ArithmeticFunction.sigma 1 k)

/-- Legendre's conjecture: there is a prime between `k^2` and `(k+1)^2` for every `k ≥ 1`. -/
def Legendre : Prop := ∀ k : ℕ, 1 ≤ k → ∃ p : ℕ, p.Prime ∧ k ^ 2 < p ∧ p < (k + 1) ^ 2

/-- "If a and b are terms and are coprime, then a * b is a term. If p > 2 is in A053182,
Legendre's conjecture implies p^2 is in this sequence." -/
theorem main :
    (∀ a b : ℕ, IsTerm a → IsTerm b → Nat.Coprime a b → IsTerm (a * b)) ∧
    (Legendre → ∀ p : ℕ, p.Prime → 2 < p → (p ^ 2 + p + 1).Prime → IsTerm (p ^ 2)) := by sorry

end OMA.S_oeis_a348749
