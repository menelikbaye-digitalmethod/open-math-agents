import Mathlib

/-!
# OEIS A346485: zeros after the first are exactly A036785, and there are no negative terms

Source: https://oeis.org/A346485 (OEIS Foundation, CC BY-SA 4.0).
Credit: @xor2k

Entry (Antti Karttunen, Aug 26 2021), offset 1: Moebius transform of A342001, where
A342001(n) = A003415(n)/A003557(n). Formula: a(n) = Sum_{d|n} A008683(n/d) * A342001(d).
Comments:
  Conjecture 1: After the initial zero, the positions of other zeros is given by A036785.
  Conjecture 2: No negative terms. Checked up to n = 2^24.
  The conjectures are true and follow from the 4th formula. - Amiram Eldar, Oct 09 2026

The sequences involved, from their entries: A342001(n) is the arithmetic derivative of n
divided by A003557(n); A003415(n) = n' is the arithmetic derivative (0' = 1' = 0, p' = 1 for
primes p, (mn)' = m n' + n m'); A003557(n) is n divided by the largest squarefree divisor of n;
A008683 is the Moebius function mu; A036785 lists the numbers divisible by the squares of two
distinct primes (offset 1, data 36, 72, 100, ...).

Formalization notes:
* n' is written in its closed form n * Sum_{p | n} v_p(n)/p (A003415, formula section) as
  Sum_{p | n} v_p(n) * (n / p), each division exact; it gives 0' = 1' = 0, p' = 1 for primes.
* The largest squarefree divisor of n is the product of the primes dividing n (A007947).
* A342001 and A346485 are rational-valued, so that every division in the entries is exact;
  on n >= 1 they take the integer values listed in the entries. mu is Mathlib's
  `ArithmeticFunction.moebius` (mu(1) = 1, (-1)^k on products of k distinct primes, else 0).
* `main` states both conjectures of the comment, which are linked: (1) the initial term is a
  zero, a(1) = 0, and for n >= 2, a(n) = 0 exactly when n is in A036785; (2) a(n) >= 0 for all
  n >= 1 (the offset).
* Numerical check (python, same definitions): compared with DATA: identical for the first 94
  terms (all terms in the entry); first terms 0, 1, 1, 1, 1, 3, 1, 1, 1, 5, 1, 2, 1, 7, 6, 1, 1,
  1, 1, 4; for n <= 3000 all values are nonnegative integers and the zeros at 2 <= n <= 3000 are
  exactly the members of A036785.
-/

namespace OMA.S_oeis_a346485

/-- n' = A003415(n), the arithmetic derivative n * Sum_{p | n} v_p(n) / p, written as
Sum_{p | n} v_p(n) * (n / p) (each division is exact). -/
def deriv (n : ℕ) : ℕ := ∑ p ∈ n.primeFactors, n.factorization p * (n / p)

/-- A007947(n), the largest squarefree divisor of n: the product of the primes dividing n. -/
def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

/-- A003557(n): n divided by the largest squarefree divisor of n. -/
def a003557 (n : ℕ) : ℕ := n / rad n

/-- A342001(n) = A003415(n) / A003557(n). -/
def a342001 (n : ℕ) : ℚ := (deriv n : ℚ) / (a003557 n : ℚ)

/-- A346485(n), the Moebius transform of A342001: Sum_{d | n} mu(n/d) * A342001(d). -/
def a (n : ℕ) : ℚ := ∑ d ∈ n.divisors, (ArithmeticFunction.moebius (n / d) : ℚ) * a342001 d

/-- A036785: the numbers divisible by the squares of two distinct primes. -/
def A036785 : Set ℕ :=
  {n | 0 < n ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ^ 2 ∣ n ∧ q ^ 2 ∣ n}

/-- Conjecture 1: after the initial zero a(1) = 0, the zeros of A346485 are exactly at
A036785; Conjecture 2: A346485 has no negative terms. -/
theorem main :
    (a 1 = 0 ∧ ∀ n : ℕ, 2 ≤ n → (a n = 0 ↔ n ∈ A036785)) ∧ ∀ n : ℕ, 1 ≤ n → 0 ≤ a n := by
  sorry

end OMA.S_oeis_a346485
