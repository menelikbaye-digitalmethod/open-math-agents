import Mathlib

/-!
# A317849: closed form and generating function of the state counts of the automata G_n

Source: https://oeis.org/A317849

OEIS name: Number of states of the Finite State Automaton Gn accepting the language of maximal
(or minimal) lexicographic representatives of elements in the positive braid monoid An.
Offset 1; data 1, 5, 18, 56, 161, 443, 1190, 3156, 8315, 21835, ...

Conjecture (R. J. Mathar, Aug 17 2018), as recorded in the entry:
g.f. -x*(1-x+x^2) / ( (x^2-3*x+1)*(x-1)^3 ).
a(n) = 2*A001519(n+1) -n*(n+1)/2 -2 = 2*A001519(n+1)-A152948(n+2).

Formalization. The automata G_n of Flores and Gonzalez-Meneses (arXiv:1808.02755) are not
reasonably formalizable here, so the sequence is defined through the formula that the entry
records for its terms (not as a conjecture; it comes from the cited paper, and the entry's
Mathematica, PARI, Magma and GAP programs all compute the sequence this way):
a(n) = Sum_{i=1..n} (binomial(n+1-i, 2)+1)*Fibonacci(2*i).
For n = 0 the sum is empty, so a(0) = 0, which matches the g.f. (it has no constant term).
A001519 is defined by its OEIS name (a(n) = 3*a(n-1) - a(n-2) for n >= 2, a(0) = a(1) = 1) and
A152948 by its OEIS name (a(n) = (n^2 - 3*n + 6)/2; the numerator is always even, so the integer
division is exact). In the closed form, n*(n+1)/2 is an exact integer division as well.

The statement has two parts: both closed forms for every n >= 1, and the g.f. as an identity of
formal power series over the integers for the series Sum_{n >= 0} a(n) x^n with the denominator
cleared.
-/

namespace OMA.S_oeis_a317849

open PowerSeries

/-- A317849 through the entry's formula a(n) = Sum_{i=1..n} (binomial(n+1-i, 2)+1)*F(2i). -/
def a (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc 1 n, ((n + 1 - i).choose 2 + 1) * Nat.fib (2 * i)

/-- A001519: a(n) = 3*a(n-1) - a(n-2) for n >= 2, with a(0) = a(1) = 1. -/
def A001519 : ℕ → ℤ
  | 0 => 1
  | 1 => 1
  | n + 2 => 3 * A001519 (n + 1) - A001519 n

/-- A152948: a(n) = (n^2 - 3*n + 6)/2. -/
def A152948 (n : ℕ) : ℤ := ((n : ℤ) ^ 2 - 3 * n + 6) / 2

/-- Mathar's conjecture: both closed forms for n >= 1, and the g.f.
-x*(1-x+x^2) / ((x^2-3*x+1)*(x-1)^3) with the denominator cleared. -/
theorem main :
    (∀ n : ℕ, 1 ≤ n →
      (a n : ℤ) = 2 * A001519 (n + 1) - (n : ℤ) * (n + 1) / 2 - 2 ∧
      (a n : ℤ) = 2 * A001519 (n + 1) - A152948 (n + 2)) ∧
    PowerSeries.mk (fun n => (a n : ℤ)) * ((X ^ 2 - 3 * X + 1) * (X - 1) ^ 3) =
      -X * (1 - X + X ^ 2) := by
  sorry

end OMA.S_oeis_a317849
