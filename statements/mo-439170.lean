import Mathlib

/-!
# Triples a + b = c with prescribed sets of odd prime divisors

For a positive integer n, let P(n) be the set of odd prime divisors of n. The question defines a
simplicial complex whose simplices S are the sets of sets of odd primes such that for every
triple {A, B, C} in S there are integers a, b, c with P(a) = A, P(b) = B, P(c) = C and a + b = c.
It gives the example that {empty, {3}, {5}, {7}, {11}, {13}} is such a simplex, and lists the
largest triples of integers needed for it:
7 + 13^2 = 2^4 * 11, 3^2 + 2^4 * 7 = 11^2, 2^4 * 3 + 11^2 = 13^2, 5^3 + 2^2 * 11 = 13^2.

This formalizes only those four explicit witnesses: for each of the four equations, the odd prime
divisor sets of the three terms are the sets {7}, {13}, {11}; {3}, {7}, {11}; {3}, {11}, {13};
{5}, {11}, {13} respectively (as claimed in the question's example). Questions 1 and 2 (the
largest dimension, and the automorphisms) and the remaining triples are not formalized.

Source: https://mathoverflow.net/questions/439170

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_439170

/-- The set of odd prime divisors of `n`. -/
def oddPrimes (n : ℕ) : Finset ℕ := n.primeFactors.erase 2

theorem main :
    (7 + 13 ^ 2 = 2 ^ 4 * 11 ∧ oddPrimes 7 = {7} ∧ oddPrimes (13 ^ 2) = {13} ∧
      oddPrimes (2 ^ 4 * 11) = {11}) ∧
    (3 ^ 2 + 2 ^ 4 * 7 = 11 ^ 2 ∧ oddPrimes (3 ^ 2) = {3} ∧ oddPrimes (2 ^ 4 * 7) = {7} ∧
      oddPrimes (11 ^ 2) = {11}) ∧
    (2 ^ 4 * 3 + 11 ^ 2 = 13 ^ 2 ∧ oddPrimes (2 ^ 4 * 3) = {3} ∧ oddPrimes (11 ^ 2) = {11} ∧
      oddPrimes (13 ^ 2) = {13}) ∧
    (5 ^ 3 + 2 ^ 2 * 11 = 13 ^ 2 ∧ oddPrimes (5 ^ 3) = {5} ∧ oddPrimes (2 ^ 2 * 11) = {11} ∧
      oddPrimes (13 ^ 2) = {13}) := by sorry

end OMA.S_mo_439170
