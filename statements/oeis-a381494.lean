import Mathlib

/-!
# A381494: Smallest number with reciprocal of period length n in base 7.

Source: https://oeis.org/A381494
Credit: @xor2k

R. J. Mathar (Mar 03 2025), in the formula section of A381494:
  Conjecture: a(n) = A218358(n) for n>=2.

A218358 is: Minimal order of degree-n irreducible polynomials over GF(7) (offset 1).

Both sequences are defined here by their NAMES, not by the divisor formulas or comments of the
entries (the comment of A381494 on divisors of 7^n - 1 and the formula a(n) = min(M(n)) of
A218358 are not used in the definitions).

Conventions:
* `digit d k` is the k-th digit after the radix point of 1/d written in base 7, that is
  floor(7^k / d) mod 7 (the greedy expansion; for k = 0 it is the integer part mod 7).
* The expansion of 1/d terminates if its digits are eventually 0. The period length of 1/d is
  0 if the expansion terminates (the convention of the entry: a(0) = 1) and otherwise the least
  p ≥ 1 such that the digits are eventually periodic with period p (digit (k + p) = digit k for
  all large k; a preperiod is allowed, so d need not be coprime to 7).
* A381494 (offset 0): `a n` is the least d ≥ 1 such that 1/d has period length n.
* The order of a polynomial f over GF(7) = ZMod 7 with f(0) ≠ 0 is the least e ≥ 1 such that f
  divides X^e - 1 (`polyOrder f`). The polynomial X (and its scalar multiples), for which no
  such e exists, is excluded as usual by the condition f(0) ≠ 0; this only matters for n = 1.
* A218358 (offset 1): `b n` is the least value of `polyOrder f` over all irreducible f of degree
  n over ZMod 7 with f(0) ≠ 0 (irreducible polynomials are not required to be monic; this does
  not change the orders).
* The claim is stated for every n ≥ 2, as an equality of natural numbers. (For n = 1 the two
  sequences differ: a(1) = 2, A218358(1) = 1.)

Numerical check: a Python copy of the digit definition gives a(0..4) = 1, 2, 4, 9, 5 and
a(6..12) = 36, 29, 64, 27, 11, 1123, 13 (a(5) = 2801 was not searched by digits); a Python copy
of the polynomial definition (all monic irreducible polynomials of degree n over GF(7), order of
X modulo f) gives b(1..5) = 1, 4, 9, 5, 2801. Compared with DATA of A381494
(1, 2, 4, 9, 5, 2801, 36, 29, 64, 27, 11, 1123, 13, ...) and of A218358
(1, 4, 9, 5, 2801, 36, 29, 64, 27, 11, 1123, 13, ...): identical for the terms computed.
-/

namespace OMA.S_oeis_a381494

open Polynomial

/-- The k-th digit after the radix point of 1/d in base 7. -/
def digit (d k : ℕ) : ℕ := 7 ^ k / d % 7

/-- The base 7 expansion of 1/d terminates: its digits are eventually 0. -/
def Terminates (d : ℕ) : Prop := ∃ N, ∀ k, N ≤ k → digit d k = 0

/-- The period length of 1/d in base 7: 0 for a terminating expansion, otherwise the least
p ≥ 1 such that the digits are eventually periodic with period p. -/
noncomputable def period (d : ℕ) : ℕ :=
  open Classical in
  if Terminates d then 0
  else sInf {p | 0 < p ∧ ∃ N, ∀ k, N ≤ k → digit d (k + p) = digit d k}

/-- A381494 (offset 0): the smallest number whose reciprocal has period length n in base 7. -/
noncomputable def a (n : ℕ) : ℕ := sInf {d | 0 < d ∧ period d = n}

/-- The order of a polynomial f over GF(7): the least e ≥ 1 with f ∣ X^e - 1. -/
noncomputable def polyOrder (f : (ZMod 7)[X]) : ℕ := sInf {e | 0 < e ∧ f ∣ X ^ e - 1}

/-- A218358 (offset 1): the minimal order of the irreducible polynomials of degree n over
GF(7) (those with nonzero constant term, for which the order is defined). -/
noncomputable def b (n : ℕ) : ℕ :=
  sInf {e | ∃ f : (ZMod 7)[X], Irreducible f ∧ f.natDegree = n ∧ f.coeff 0 ≠ 0 ∧ polyOrder f = e}

/-- Mathar's conjecture: a(n) = A218358(n) for n ≥ 2. -/
theorem main : ∀ n : ℕ, 2 ≤ n → a n = b n := by
  sorry

end OMA.S_oeis_a381494
