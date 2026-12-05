import Mathlib

/-!
# A276202: Collatz trajectories with exactly n semiprimes

Source: https://oeis.org/A276202
-- Credit: @julianibarz

Statement:
A276202(n) is the smallest integer k such that the number of semiprimes in
{k, f(k), f(f(k)), ..., 1} is equal to n, where f is the Collatz function.
Conjecture (OEIS comment): a(n) exists for any n.

Conventions:
- Offset 0 (a(0) = 1, a(1) = 4, a(2) = 3, a(5) = 7).
- f(x) = x/2 for even x and 3x+1 for odd x (the OEIS Mathematica program).
- The set {k, f(k), ..., 1} only makes sense when the trajectory of k reaches 1;
  we take the iterates f^[i](k) for i < m, where m is the first index with
  f^[m](k) = 1. These iterates are pairwise distinct (a repeat would give a cycle
  avoiding 1), so counting indices equals counting set elements; the final 1 is
  not a semiprime, so including or excluding it does not matter.
- Semiprime: Omega(x) = 2, i.e. ArithmeticFunction.cardFactors x = 2.
- a(n) exists iff some positive k has exactly n semiprimes in its trajectory
  (the smallest such k then exists by well-ordering), so the conjecture is
  stated as: for every n there is such a k.
-/

namespace OMA.S_oeis_a276202

open ArithmeticFunction

/-- The Collatz function. -/
def collatz (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else 3 * x + 1

/-- The trajectory of k reaches 1, and it contains exactly n semiprimes
(A275866(k) = n). -/
def HasSemiprimeCount (k n : ℕ) : Prop :=
  ∃ m : ℕ, collatz^[m] k = 1 ∧ (∀ i < m, collatz^[i] k ≠ 1) ∧
    ((Finset.range m).filter (fun i => cardFactors (collatz^[i] k) = 2)).card = n

theorem main : ∀ n : ℕ, ∃ k : ℕ, 0 < k ∧ HasSemiprimeCount k n := by
  sorry

end OMA.S_oeis_a276202
