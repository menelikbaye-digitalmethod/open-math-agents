import Mathlib

/-!
# A112730: Numbers k such that the equation sigma(x)-phi(x)=k has at least one solution.

Source: https://oeis.org/A112730
Credit: @xor2k

Farideh Firoozbakht (Dec 12 2005), first comment of A112730:
  It is conjectured that if n>2 then all solutions of the equation sigma(x)-phi(x)=n (*) are less
  than or equal to (n-1)^2/4 and 2 is the only number n such that the equation (*) has infinitely
  many solutions. In fact in the case n=2 prime numbers are all solutions of (*). All numbers of
  the form 2p+1 where p is prime are in the sequence because p^2 is a solution for the equation
  sigma(x)-phi(x)=2p+1. All numbers of the form 3*2^n-1 are in the sequence because 2^(n+1) is a
  solution for the equation sigma(x)-phi(x)=3*2^n-1 and etc.
The next comment of the entry says the conjecture was established by Luke Pebody (Rivera link,
Prime Puzzle 343) and reproduces his proof of the bound.

Formalized claim, the whole comment as one conjunction:
1. the bound: for n > 2 every solution x of (*) satisfies x ≤ (n-1)^2/4 (an inequality in ℚ);
2. (*) with n = 2 has infinitely many solutions;
3. for every natural n ≠ 2 the equation (*) has only finitely many solutions
   (2 and 3 together: 2 is the only n with infinitely many solutions);
4. every prime is a solution of (*) with n = 2;
5. for every prime p, p^2 is a solution of (*) with n = 2p+1, and 2p+1 is in the sequence;
6. for every n ≥ 0, 2^(n+1) is a solution of (*) with n replaced by 3*2^n-1, and 3*2^n-1 is in
   the sequence.

Conventions:
* sigma(x) is the sum of the positive divisors of x, phi(x) is Euler's totient; x ranges over the
  positive integers (`Sol n x` contains `0 < x`), and the equation is read in ℤ.
* n ranges over the natural numbers (sigma(x) ≥ phi(x) for every x ≥ 1, so no other integer has a
  solution).
* The sequence: `S` is the set of POSITIVE k for which (*) has a solution. Positivity is a reading
  choice forced by the DATA: x = 1 gives sigma(1)-phi(1) = 0, but the DATA starts with 2 (and the
  Maple program of the entry keeps only values v > 0). a(n), offset 1, is `Nat.nth (· ∈ S) (n - 1)`.
  The sequence enters the claim through parts 5 and 6.
* In part 4 the sentence is read as: all prime numbers are solutions.

Numerical check: a Python copy of the definition (searching x ≤ (k-1)^2/4, which is exhaustive
for k > 2 by part 1; k = 1 has no solution, k = 2 has x = 2) gives 2, 5, 7, 10, 11, 14, 15, 16,
18, 20, 22, 23, 24, 26, 27, 28, 30, 32, 33, 34, 35, 36, 38, 39, 40, 42, 44, 47, 48, 50, ...;
compared with DATA: identical for all 68 terms of the entry (up to 112). The bound of part 1 was
also checked for all x ≤ 14400.
-/

namespace OMA.S_oeis_a112730

/-- sigma(x): the sum of the divisors of x. -/
def sigma (x : ℕ) : ℕ := ∑ d ∈ Nat.divisors x, d

/-- `Sol n x`: the positive integer x is a solution of sigma(x) - phi(x) = n. -/
def Sol (n x : ℕ) : Prop := 0 < x ∧ (sigma x : ℤ) - (Nat.totient x : ℤ) = (n : ℤ)

/-- Positive numbers k such that sigma(x) - phi(x) = k has at least one solution. -/
def S : Set ℕ := {k | 0 < k ∧ ∃ x : ℕ, Sol k x}

/-- A112730 (offset 1): the n-th element of S in increasing order. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth (· ∈ S) (n - 1)

/-- Firoozbakht's conjecture (Pebody's theorem) and the linked remarks of the comment. -/
theorem main :
    (∀ n x : ℕ, 2 < n → Sol n x → (x : ℚ) ≤ ((n : ℚ) - 1) ^ 2 / 4) ∧
    {x : ℕ | Sol 2 x}.Infinite ∧
    (∀ n : ℕ, n ≠ 2 → {x : ℕ | Sol n x}.Finite) ∧
    (∀ p : ℕ, p.Prime → Sol 2 p) ∧
    (∀ p : ℕ, p.Prime → Sol (2 * p + 1) (p ^ 2) ∧ 2 * p + 1 ∈ S) ∧
    (∀ n : ℕ, Sol (3 * 2 ^ n - 1) (2 ^ (n + 1)) ∧ 3 * 2 ^ n - 1 ∈ S) := by
  sorry

end OMA.S_oeis_a112730
