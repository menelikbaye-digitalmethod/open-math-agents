import Mathlib

/-!
# OEIS A276522: zero terms of A276520

Source: https://oeis.org/A276522 (OEIS Foundation, CC BY-SA 4.0).

A276520 uses primes from A274987 to decompose `n` as `p + c*q`, where `c = 1` for even `n`
and `c = 2` for odd `n`. A276522 is the sequence of positive indices for which no such
decomposition exists. The entry conjectures that this sequence is finite and that all its
terms have been found.

Formalization notes:
* A prime `p` is in A274987 when `2 * 3^floor(log_3(2p - 1)) - p` is also prime.
* Since the theorem concerns only existence, the ordered/unordered counting convention of
  A276520 is irrelevant.
* Equality with the explicit 25-element set expresses both finite enumerability and the
  claim that no further zero terms exist.
-/

namespace OMA.S_oeis_a276522

/-- Membership in OEIS A274987. -/
def inA274987 (p : ℕ) : Prop :=
  p.Prime ∧ (2 * 3 ^ Nat.log 3 (2 * p - 1) - p).Prime

/-- The parity-dependent coefficient used in A276520: `1` for even `n` and `2` for odd `n`. -/
def coefficient (n : ℕ) : ℕ :=
  if n % 2 = 0 then 1 else 2

/-- The integer `n` has an A276520 decomposition. -/
def HasDecomposition (n : ℕ) : Prop :=
  ∃ p q : ℕ, inA274987 p ∧ inA274987 q ∧ n = p + coefficient n * q

/-- The positive indices of zero terms of A276520. -/
def ZeroIndices : Set ℕ :=
  {n | 0 < n ∧ ¬ HasDecomposition n}

/-- A276522 is finite, with exactly the 25 displayed indices. -/
theorem main :
    ZeroIndices =
      {1, 2, 3, 4, 5, 7, 32, 52, 55, 61, 128, 194, 214, 244, 292, 334, 388, 782, 902,
        992, 1414, 1571, 1712, 1916, 2551} := by
  sorry

end OMA.S_oeis_a276522
