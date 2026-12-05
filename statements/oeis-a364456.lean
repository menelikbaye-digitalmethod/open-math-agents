import Mathlib

/-!
# OEIS A364456: distinct primes with a(1) * ... * a(n-1) - a(n) prime, a(1) = 5

Source: https://oeis.org/A364456
Credit: Sudharsan Rajendiran

A364456 is the lexicographically earliest sequence of distinct primes such that
a(1) * a(2) * ... * a(n-1) - a(n) is prime, with a(1) = 5 (offset 1). The entry states two
conjectures, both included here as a conjunction:
(1) the sequence contains all primes;
(2) with f(n) = a(1) * ... * a(n-1), for n > 1 the prime f(n) - a(n) is the previous prime of
f(n) - 1, i.e. the largest prime strictly less than f(n) - 1.

Conventions: lexicographic minimality is the greedy rule: a(n) is the least prime p not among
a(1), ..., a(n-1) such that f(n) - p is prime (truncated subtraction is harmless: if p ≥ f(n) the
difference is 0, which is not prime). In (2) previous prime is taken strictly, as in the data:
for n = 4, f(4) = 30 and f(4) - a(4) = 23, the largest prime below 29. The list terms k holds
a(1), ..., a(k+1) in order, a n reads position n - 1 of terms n (a 0 = 0 is junk), and
f n = a(1) * ... * a(n-1). We checked the definition against the 70 terms of the b-file and
conjecture (2) for n ≤ 40.
-/

namespace OMA.S_oeis_a364456

/-- The greedy next term after L = [a(1), ..., a(n-1)]. -/
noncomputable def next (L : List ℕ) : ℕ :=
  sInf {p : ℕ | p.Prime ∧ p ∉ L ∧ (L.prod - p).Prime}

/-- terms k = [a(1), ..., a(k+1)]. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [5]
  | k + 1 => terms k ++ [next (terms k)]

/-- A364456(n) for n ≥ 1 (a 0 = 0 is junk). -/
noncomputable def a (n : ℕ) : ℕ := (terms n).getD (n - 1) 0

/-- f(n) = a(1) * a(2) * ... * a(n-1). -/
noncomputable def f (n : ℕ) : ℕ := ∏ i ∈ Finset.Ico 1 n, a i

/-- Conjectures: every prime occurs in A364456, and for n > 1, f(n) - a(n) is the largest prime
strictly below f(n) - 1. -/
theorem main :
    (∀ p : ℕ, p.Prime → ∃ n : ℕ, 1 ≤ n ∧ a n = p) ∧
      ∀ n : ℕ, 2 ≤ n → IsGreatest {q : ℕ | q.Prime ∧ q < f n - 1} (f n - a n) := by
  sorry

end OMA.S_oeis_a364456
