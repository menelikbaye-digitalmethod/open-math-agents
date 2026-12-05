import Mathlib

/-!
# A382943: Numbers k such that A382883(k) = 0.

Source: https://oeis.org/A382943
Credit: @xor2k

Peter Luschny (author of the entry, Apr 12 2025; the line is unsigned), in the formula section of A382943:
  Conjecture: A059404 is a subsequence.

Formalized as: every term of A059404 is a term of A382943, i.e. the set A059404 is contained in
the set A382943 (both sequences are the increasing enumerations of these sets of positive integers).

Conventions:
* A382881 (offset 0) is the triangle T(n, k) = -Sum_{d|n, d<n} V(n, d)*T(d, k) for k >= 1,
  T(n, 0) = 0^n, T(n, n) = 1, where V(n, d) = 1 if d = 1 otherwise valuation(n, d) (its name).
  valuation(n, d) is the largest e with d^e dividing n (IntegerExponent / Sage valuation, also
  for composite d); here it is `Nat.findGreatest (fun e => d ^ e ∣ n) n`, which is exactly that
  for n >= 1 and d >= 2 (the only case used: d is a divisor of n >= 2 with d > 1, and d^e | n
  forces e < n). For n = 0 there are no proper divisors, so V is never used there.
* A382883 (offset 1): a(n) = A382881(n, 1) (its name); A382883 n = T n 1.
* A382943: the positive k with A382883(k) = 0 (its name).
* A059404: numbers with different exponents in their prime factorizations (its name), i.e. the
  positive n having two prime divisors p, q with different exponents v_p(n) /= v_q(n).

Numerical check: a Python copy of these definitions reproduces the DATA of the entries: A382881
identical for all 91 terms, A382883 identical for all 77 terms, A382943 identical for all 60 terms,
A059404 identical for all 61 terms; the inclusion holds for n <= 400.
-/

namespace OMA.S_oeis_a382943

/-- valuation(n, d): the largest e (at most n) with d^e dividing n. -/
def valuation (n d : ℕ) : ℕ := Nat.findGreatest (fun e => d ^ e ∣ n) n

/-- V(n, d) = 1 if d = 1 otherwise valuation(n, d). -/
def V (n d : ℕ) : ℕ := if d = 1 then 1 else valuation n d

/-- A382881: T(n, 0) = 0^n, T(n, n) = 1, T(n, k) = -Sum_{d|n, d<n} V(n, d)*T(d, k) for k >= 1. -/
def T (n k : ℕ) : ℤ :=
  if n = k then 1
  else if k = 0 then (if n = 0 then 1 else 0)
  else -∑ d ∈ (Nat.properDivisors n).attach, (V n d : ℤ) * T d k
termination_by n
decreasing_by exact (Nat.mem_properDivisors.mp d.property).2

/-- A382883: a(n) = A382881(n, 1). -/
def A382883 (n : ℕ) : ℤ := T n 1

/-- A382943: numbers k such that A382883(k) = 0. -/
def A382943 : Set ℕ := {k | 1 ≤ k ∧ A382883 k = 0}

/-- A059404: numbers with different exponents in their prime factorizations. -/
def A059404 : Set ℕ :=
  {n | 1 ≤ n ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ∣ n ∧ q ∣ n ∧ n.factorization p ≠ n.factorization q}

/-- The conjecture: A059404 is a subsequence of A382943. -/
theorem main : A059404 ⊆ A382943 := by
  sorry

end OMA.S_oeis_a382943
