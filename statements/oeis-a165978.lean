import Mathlib

/-!
# OEIS A165978: largest prime factor of a(n-1) with a 1 appended, a(1)=2

Source: https://oeis.org/A165978
Credit: @max-otc

Claim (Lowell's conjecture): no number occurs twice in the sequence, i.e. a is injective on n ≥ 1.
Conventions: offset 1, a(1) = 2, a(n+1) = largest prime factor of 10*a(n)+1. a 0 is a junk value and is not used.
Note: the OEIS comments say this conjecture was disproved (the cycle 43,431,479,1597,15971,383,1277 repeats from a(18)).
The statement is given as the conjecture is worded.
-/

namespace OMA.S_oeis_a165978

/-- Largest prime factor of m (0 if m has no prime factor). -/
def lpf (m : ℕ) : ℕ := m.primeFactors.sup id

/-- Shifted sequence: seq 0 = 2, seq (k+1) = largest prime factor of 10 * seq k + 1. -/
def seq : ℕ → ℕ
  | 0 => 2
  | k + 1 => lpf (10 * seq k + 1)

/-- The OEIS sequence A165978 with offset 1: a n = seq (n-1). -/
def a (n : ℕ) : ℕ := seq (n - 1)

theorem main : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → m ≠ n → a m ≠ a n := by
  sorry

end OMA.S_oeis_a165978
