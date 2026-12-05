import Mathlib

/-!
# A374670: coefficients of generalized Collatz maps whose every orbit reaches 1

Source: https://oeis.org/A374670
Credit: @eltociear

The source defines, for a coefficient C >= 3 and an integer N > 1, the sequence
c(1) = N, c(n+1) = c(n) * C + 1 if F > C, and c(n+1) = c(n) / F otherwise, where F is the
smallest factor of c(n). It lists the coefficients C for which all integers reduce to 1:

  For each integer coefficient C >= 3, check the generalized Collatz sequence of each
  integer N > 1 ... If all integers reduce to 1, C belongs in the sequence.

The source says, in its COMMENTS section:

  All terms are as yet only conjectures.

The statement below is that conjecture for the six terms of the entry, 3, 5, 7, 25, 29, 41:
for each of these coefficients and every N > 1, some iterate of the step reaches 1. The
smallest factor F is written with Nat.minFac, which is the smallest divisor greater than 1
for N >= 2, and the step is the source's own case distinction F > C versus F <= C. For
C = 3 the step is the usual Collatz map on the odd part (a factor 2 is always at most 3,
so an even c is halved), and the coefficient 3 itself is a term of the entry only if the
Collatz conjecture holds, as the source's EXAMPLE says.

The entry names the first counterexample to the general pattern: for C = 11 the orbit of
188 is 188, 94, 47, 518, 259, 37, 408, ... and contains the nontrivial loop
188, 518, 408, 188, so 11 is not a term. The statement restricts to the six coefficients
the entry does list and does not claim that the list is complete.

Check that the statement is not trivially false: running the step from below confirms that
every N with 2 <= N <= 20000 reaches 1 for each of C = 3, 5, 7, 25, 29, 41, and the same
run reproduces the source's cycle 188, 518, 408, 188 for C = 11.
-/

namespace OMA.S_oeis_a374670

def genStep (C n : ℕ) : ℕ := if C < Nat.minFac n then C * n + 1 else n / Nat.minFac n

def genIter (C : ℕ) : ℕ → ℕ → ℕ
  | 0, n => n
  | k + 1, n => genIter C k (genStep C n)

def coeffs : Finset ℕ := {3, 5, 7, 25, 29, 41}

theorem main :
    ∀ C ∈ coeffs, ∀ N : ℕ, 1 < N → ∃ k : ℕ, genIter C k N = 1 := by
  sorry

end OMA.S_oeis_a374670
