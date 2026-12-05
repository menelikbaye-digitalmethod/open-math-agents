import Mathlib

/-!
# OEIS A276069: zero terms of A276034

Source: https://oeis.org/A276069 (OEIS Foundation, CC BY-SA 4.0).

A276034 counts unordered representations of `2*n` as a sum of two primes from A274987.
A276069 is the sequence of positive indices for which no such representation exists. The
entry conjectures that this sequence is finite and that all its terms have been found.

Formalization notes:
* A prime `p` is in A274987 when `2 * 3^floor(log_3(2p - 1)) - p` is also prime.
* Because the theorem concerns only existence, the unordered-counting convention of A276034
  is irrelevant: a decomposition is any ordered pair `(p, q)` of A274987 primes with
  `p + q = 2*n`.
* The explicit right-hand set is the complete list of 17 conjectured indices given in the
  comments of A276034: `{1, 2, 16, 26, 64, 97, 107, 122, 146, 167, 194, 391, 451, 496,
  707, 856, 958}`.
-/

namespace OMA.S_oeis_a276069

/-- Membership in OEIS A274987. -/
def inA274987 (p : ℕ) : Prop :=
  p.Prime ∧ (2 * 3 ^ Nat.log 3 (2 * p - 1) - p).Prime

/-- The even number `2*n` has a decomposition into two primes from A274987. -/
def HasDecomposition (n : ℕ) : Prop :=
  ∃ p q : ℕ, inA274987 p ∧ inA274987 q ∧ p + q = 2 * n

/-- The positive indices of zero terms of A276034. -/
def ZeroIndices : Set ℕ :=
  {n | 0 < n ∧ ¬ HasDecomposition n}

/-- A276069 is finite, with exactly the 17 displayed indices. -/
theorem main :
    ZeroIndices =
      {1, 2, 16, 26, 64, 97, 107, 122, 146, 167, 194, 391, 451, 496, 707, 856, 958} := by
  sorry

end OMA.S_oeis_a276069
