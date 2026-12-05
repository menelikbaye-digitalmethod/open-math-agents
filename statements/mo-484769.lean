import Mathlib

/-!
# Infinitely many polynomial-additive coprime triples (a, b, a + b)

Source: https://mathoverflow.net/questions/484769
Credit: Sudharsan Rajendiran

The question (Orges Leka, MathOverflow 484769) attaches to each natural number n an integer
polynomial f_n with f_n(2) = n: f_n = prod over primes p dividing n of f_p ^ v_p(n), where
f_2 = x and f_p = 1 + prod over primes q dividing p - 1 of f_q ^ v_q(p - 1) = 1 + f_(p-1) for odd
primes p. Writing n' = f_n'(2) and W(a, b) = a' b - b' a, the asker shows an abc-like inequality
for coprime a, b with W(a, b) /= 0 and f_a + f_b = f_(a+b), and asks whether one can prove that
there are infinitely many triples (a, b, a + b) with a + b not prime satisfying
gcd(a, b) = 1, W(a, b) /= 0 and f_a + f_b = f_(a+b) (an identity of polynomials).
We state the affirmative answer (which the asker seeks and which the numerical data supports:
there are 619 such triples with a <= b and a + b <= 400).

Conventions: f is computed by recursion with fuel (g k n uses g (k - 1) on p - 1 < n, so fuel n
suffices and f n = g n n is the intended polynomial; f 1 = 1). Triples are counted as pairs (a, b)
of positive integers; the derivative is evaluated at x = 2 in the integers.
-/

namespace OMA.S_mo_484769

open Polynomial

/-- Fuelled recursion for the polynomials f_n. -/
noncomputable def g : ℕ → ℕ → ℤ[X]
  | 0, _ => 1
  | k + 1, n => ∏ p ∈ n.primeFactors,
      (if p = 2 then (X : ℤ[X]) else 1 + g k (p - 1)) ^ (n.factorization p)

/-- The polynomial f_n of the question. -/
noncomputable def f (n : ℕ) : ℤ[X] := g n n

/-- The Wronskian W(a, b) = f_a'(2) * b - f_b'(2) * a. -/
noncomputable def W (a b : ℕ) : ℤ :=
  (derivative (f a)).eval 2 * (b : ℤ) - (derivative (f b)).eval 2 * (a : ℤ)

theorem main :
    Set.Infinite {t : ℕ × ℕ | 0 < t.1 ∧ 0 < t.2 ∧ ¬ (t.1 + t.2).Prime ∧
      Nat.Coprime t.1 t.2 ∧ W t.1 t.2 ≠ 0 ∧ f t.1 + f t.2 = f (t.1 + t.2)} := by
  sorry

end OMA.S_mo_484769
