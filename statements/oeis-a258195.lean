import Mathlib

/-!
# OEIS A258195: permutation of the odd primes

Source: https://oeis.org/A258195
Credit: @max-otc

Conjecture: the sequence is a permutation of the odd primes.
Conventions: offset 1. f(1)=1 and f(n)=f(n-1)<+>n, where a<+>b = odd part(odd part a + odd part b).
f 0 = 1 is a harmless placeholder, since f 1 = 1 also follows from the recursion and 1 is not prime.
a(n) is the f(k) for the smallest k with f(k) prime and not already among the earlier a-terms, or 0 if there is no such k.
This equals the n-th prime value of f in order of first occurrence, formalised with Nat.nth, which returns 0 when no such term exists.
The claim is that a is a bijection from {n ≥ 1} onto the odd primes.
-/

namespace OMA.S_oeis_a258195

/-- Odd part of n (A000265), i.e. n with all factors 2 removed. -/
def oddPart (n : ℕ) : ℕ := n / 2 ^ (n.factorization 2)

/-- f n = <+>_{1<=i<=n} i, with f 0 = 1 as a placeholder. -/
def f : ℕ → ℕ
  | 0 => 1
  | n + 1 => oddPart (oddPart (f n) + oddPart (n + 1))

/-- k is an index where f k is prime and has not appeared before. -/
def P (k : ℕ) : Prop := (f k).Prime ∧ ∀ j < k, f j ≠ f k

/-- The sequence A258195 (offset 1). -/
noncomputable def a (n : ℕ) : ℕ := f (Nat.nth P (n - 1))

theorem main : Set.BijOn a (Set.Ici 1) {p : ℕ | p.Prime ∧ p ≠ 2} := by
  sorry

end OMA.S_oeis_a258195
