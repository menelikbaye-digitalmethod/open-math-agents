import Mathlib

/-!
# OEIS A088060: finiteness of the sequence

Source: https://oeis.org/A088060
Credit: @max-otc

For each m ≥ 1, the sequence looks for the smallest Fibonacci number F(k) > F(m) with F(m) + F(k) a square, and appends it if it exists. The conjecture is that the sequence is finite.
Each index m ≥ 1 contributes at most one term, and it contributes one exactly when some k has F(m) < F(k) and F(m) + F(k) a square. So the sequence is finite iff the set of such m is finite, and that is what is stated.
Convention: m ≥ 1, and F is Nat.fib, so F(1) = F(2) = 1 and both indices are counted separately, as in the OEIS data.
-/

namespace OMA.S_oeis_a088060

/-- The set of indices m ≥ 1 for which some Fibonacci number F(k) > F(m) makes F(m) + F(k) a perfect square; these are the indices that contribute a term to A088060. -/
def contributing : Set ℕ :=
  {m : ℕ | 1 ≤ m ∧ ∃ k : ℕ, Nat.fib m < Nat.fib k ∧ IsSquare (Nat.fib m + Nat.fib k)}

theorem main : contributing.Finite := by
  sorry

end OMA.S_oeis_a088060
