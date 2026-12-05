import Mathlib

/-!
# OEIS A389079: odd nonsquarefree k with usigma(k) + (sum of squarefree divisors) >= 2k

Source: https://oeis.org/A389079
Credit: Sudharsan Rajendiran

A389079 lists the odd nonsquarefree numbers `k` such that the sum of the unitary divisors of `k`
plus the sum of the squarefree divisors of `k` is at least `2k`. The entry (Antti Karttunen,
Sep 2025) states the conjecture that there are no common terms with A228058, and that for all
terms, `A001221(a(n)) >= 3` (at least three distinct prime factors). We state both as a
conjunction for every term `k`.

Conventions: a unitary divisor of `k` is a divisor `d` with `gcd(d, k/d) = 1`. A228058 is the set
of odd numbers of the form `p^(1+4j) r^2` with `p` a prime `= 1 (mod 4)`, `r > 1` and
`gcd(p, r) = 1` (Euler's form of odd perfect numbers). A001221 counts the distinct prime factors,
`k.primeFactors.card`.
-/

namespace OMA.S_oeis_a389079

/-- The unitary divisors of `k`. -/
def unitaryDivisors (k : ℕ) : Finset ℕ := k.divisors.filter fun d => Nat.Coprime d (k / d)

/-- `k` is a term of A389079. -/
def InSeq (k : ℕ) : Prop :=
  Odd k ∧ ¬ Squarefree k ∧
    2 * k ≤ (∑ d ∈ unitaryDivisors k, d) + ∑ d ∈ k.divisors.filter Squarefree, d

/-- `k` is a term of A228058. -/
def InA228058 (k : ℕ) : Prop :=
  Odd k ∧ ∃ p j r : ℕ, p.Prime ∧ p % 4 = 1 ∧ 1 < r ∧ Nat.Coprime p r ∧ k = p ^ (1 + 4 * j) * r ^ 2

theorem main : ∀ k : ℕ, InSeq k → ¬ InA228058 k ∧ 3 ≤ k.primeFactors.card := by
  sorry

end OMA.S_oeis_a389079
