import Mathlib

/-!
# A092967: Largest prime of the form a squarefree number + 1 where the prime divisors of the
squarefree number are < n.

Source: https://oeis.org/A092967
Credit: @Squee451

Data (offset 1): 2, 3, 7, 7, 31, 31, 211, 211, 211, 211, 2311, 2311, 6007, 6007, 6007, 6007, ...

Conjecture (in the entry's comments; the entry is by Amarnath Murthy, Mar 26 2004): a(n)-1 has
prime(n)-1 divisors.

Conventions.
* The data and the entry's example (a(13) = 6007 = 2*3*7*11*13 + 1) allow the prime divisors to be
  at most n, so `IsCandidate n p` says: `p` is prime, `p - 1` is squarefree, and every prime
  divisor of `p - 1` is at most `n`. `a(n)` is the largest such `p`; the statement is made for
  every `p` that is the largest candidate, without choosing a definition of the maximum.
* prime(n) is the n-th prime, prime(1) = 2: `Nat.nth Nat.Prime (n - 1)`.
* "Has d divisors" counts the positive divisors: `(p - 1).divisors.card`.
* Note: the statement is the conjecture as written, for all n ≥ 1. For n = 4 the candidates are
  2, 3 and 7 (under the strict reading `< n` of the title as well), so a(4) = 7.
-/

namespace OMA.S_oeis_a092967

/-- `p` is a prime of the form (squarefree number with all prime divisors at most `n`) + 1. -/
def IsCandidate (n p : ℕ) : Prop :=
  p.Prime ∧ Squarefree (p - 1) ∧ ∀ q : ℕ, q.Prime → q ∣ p - 1 → q ≤ n

theorem main : ∀ n p : ℕ, 1 ≤ n → IsCandidate n p → (∀ p' : ℕ, IsCandidate n p' → p' ≤ p) →
    (p - 1).divisors.card = Nat.nth Nat.Prime (n - 1) - 1 := by
  sorry

end OMA.S_oeis_a092967
