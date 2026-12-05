import Mathlib

/-!
# OEIS A298210: rank of apparition of n in the Pell y-sequence A001542

Source: https://oeis.org/A298210
Credit: Sudharsan Rajendiran

A298210(n) is the smallest positive k such that A001542(k) is divisible by n, i.e.
x = A001541(a(n)), y = A001542(a(n)) is the fundamental solution of x^2 - 2*(n*y)^2 = 1. Here
A001542 is the y-sequence of the Pell equation x^2 - 2y^2 = 1: 0, 2, 12, 70, ... with
y(k+2) = 6 y(k+1) - y(k). A.H.M. Smeets conjectured (Jan 23 2018), writing (n/2) for the Kronecker
symbol (A091337):
1. if n is prime and n mod 24 is in {2,3,5,7,11,13,19,23}, then (n - (n/2))/a(n) == 2 (mod 4);
2. if n is a safe prime and n mod 24 is in {7,23}, then (n - (n/2))/a(n) = 2 (i.e. a(n) is a Sophie
   Germain prime);
3. if n is prime and n mod 24 is in {1,17}, then (n - (n/2))/a(n) == 0 (mod 4).
We state all three as a conjunction.

Conventions: the Kronecker symbol (n/2) is `kr n`: 1 if n == 1, 7 (mod 8), -1 if n == 3, 5 (mod 8),
and 0 if n is even. For prime n, a(n) divides n - (n/2) (stated on the OEIS page), and the quotient
is the integer division `(n - kr n) / a n` in `ℤ`. A safe prime is a prime `n` with `(n - 1)/2` prime.
-/

namespace OMA.S_oeis_a298210

/-- A001542: 0, 2, 12, 70, ..., the y-values of the solutions of x^2 - 2y^2 = 1. -/
def y : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | (k + 2) => 6 * y (k + 1) - y k

/-- A298210(n): the smallest positive `k` such that `n` divides A001542(k). -/
noncomputable def a (n : ℕ) : ℕ := sInf {k : ℕ | 0 < k ∧ n ∣ y k}

/-- The Kronecker symbol (n/2) (A091337). -/
def kr (n : ℕ) : ℤ :=
  if n % 8 = 1 ∨ n % 8 = 7 then 1 else if n % 8 = 3 ∨ n % 8 = 5 then -1 else 0

theorem main :
    (∀ p : ℕ, p.Prime → p % 24 ∈ ({2, 3, 5, 7, 11, 13, 19, 23} : Finset ℕ) →
      ((p : ℤ) - kr p) / (a p : ℤ) % 4 = 2) ∧
    (∀ p : ℕ, p.Prime → ((p - 1) / 2).Prime → p % 24 ∈ ({7, 23} : Finset ℕ) →
      ((p : ℤ) - kr p) / (a p : ℤ) = 2) ∧
    (∀ p : ℕ, p.Prime → p % 24 ∈ ({1, 17} : Finset ℕ) →
      ((p : ℤ) - kr p) / (a p : ℤ) % 4 = 0) := by
  sorry

end OMA.S_oeis_a298210
