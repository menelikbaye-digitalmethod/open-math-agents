import Mathlib

/-!
# OEIS A282814: loop lengths of Conway's subprime Fibonacci sequences

Source: https://oeis.org/A282814
Credit: Sudharsan Rajendiran

Conway's subprime Fibonacci sequence with starting values n, k: each new term is the sum of the
two previous terms, divided by its least prime factor when that sum is not prime. T(n, k) is the
length of the loop that the sequence enters. Peter Kagey (Nov 2017): all terms are in A214897
(the cycle lengths 1, 10, 11, 18, 19, 56, 136), which is conjectured to be finite, i.e. that list
is conjectured complete (A214897: checked to [10^5, 10^5]).

We state: for all n, k >= 1 the sequence eventually becomes periodic and its loop length lies in
{1, 10, 11, 18, 19, 56, 136}.

Conventions: the sequence is encoded by the step map on consecutive pairs,
(a, b) -> (b, reduce (a + b)); the loop length is Function.minimalPeriod of this map at some
iterate of the starting pair (n, k), which is 0 for a non-periodic point (0 is not in the list).
Since 1 is not prime and Nat.minFac 1 = 1, reduce 1 = 1.
-/

namespace OMA.S_oeis_a282814

/-- Keep a prime; divide a nonprime by its least prime factor. -/
def reduce (m : ℕ) : ℕ :=
  if m.Prime then m else m / m.minFac

/-- One step of the subprime Fibonacci recursion on pairs of consecutive terms. -/
def step (x : ℕ × ℕ) : ℕ × ℕ :=
  (x.2, reduce (x.1 + x.2))

theorem main : ∀ n k : ℕ, 1 ≤ n → 1 ≤ k →
    ∃ N : ℕ, Function.minimalPeriod step (step^[N] (n, k)) ∈
      ({1, 10, 11, 18, 19, 56, 136} : Finset ℕ) := by
  sorry

end OMA.S_oeis_a282814
