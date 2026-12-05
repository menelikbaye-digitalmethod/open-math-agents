import Mathlib

/-!
# A192931: Numbers n for which A193262(n) = 0

Source: https://oeis.org/A192931
-- Credit: @julianibarz

Statement:
A192931 lists the numbers n for which A193262(n) = 0.
Conjecture (OEIS comment): The sequence is finite.

Conventions:
- A193262 (offset 1): a(n) is the number of representations of 2 * p_n as
  p + q with p, q prime and p * q - 2 prime, where p_n is the n-th prime
  (p_1 = 2). Representations are unordered and p = q is allowed, so we count
  primes p with 2 <= p <= p_n (the smaller summand) and q = 2 * p_n - p.
  Example from OEIS: a(4) = 2 since 14 = 3 + 11 = 7 + 7 with 31 and 47 prime.
- The n-th prime p_n is Nat.nth Nat.Prime (n - 1) (Mathlib is 0-indexed).
- A192931 is the set of indices n >= 1 with A193262(n) = 0; it starts
  11, 13, 22, 35, ... The conjecture says this set is finite.
- ℕ subtraction is harmless: q = 2 * p_n - p >= p_n >= 2 and p * q >= 4.
-/

namespace OMA.S_oeis_a192931

/-- Number of unordered representations 2 * r = p + q with p, q prime and
p * q - 2 prime, counted by the smaller summand p. -/
def reps (r : ℕ) : ℕ :=
  ((Finset.Icc 2 r).filter fun p =>
    p.Prime ∧ (2 * r - p).Prime ∧ (p * (2 * r - p) - 2).Prime).card

/-- A193262(n), offset 1: reps applied to the n-th prime. -/
noncomputable def a193262 (n : ℕ) : ℕ := reps (Nat.nth Nat.Prime (n - 1))

/-- Membership in A192931: indices n >= 1 with A193262(n) = 0. -/
def IsTerm (n : ℕ) : Prop := 1 ≤ n ∧ a193262 n = 0

theorem main : Set.Finite {n : ℕ | IsTerm n} := by
  sorry

end OMA.S_oeis_a192931
