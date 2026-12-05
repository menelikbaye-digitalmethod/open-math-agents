import Mathlib

/-!
# OEIS A329440: the last value in each row is A051903(n)

Source: https://oeis.org/A329440

Credit: @max-otc

Claim: for every n ≥ 1, the last entry of row n (the smallest position of a digit 1 in A329126(n), with positions counted from 0 at the units digit) equals the maximum exponent in the prime factorization of n (A051903(n), which is 0 for n = 1).
Conventions: A329126(n) is the least positive m whose decimal digits are all 0 or 1 and such that, for every base b ≥ 2, reading those digits in base b gives a multiple of n. Rows are read in decreasing position order, so the last entry is the lowest position holding a 1.
Not stated here: the other questions in the comments (each row has n entries, rows form arithmetic progressions).
-/

namespace OMA.S_oeis_a329440

/-- A329126(n): least positive m with all decimal digits in {0,1} such that reading its digits in every base b ≥ 2 gives a multiple of n. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ (∀ d ∈ Nat.digits 10 m, d ≤ 1) ∧
    ∀ b : ℕ, 2 ≤ b → n ∣ Nat.ofDigits b (Nat.digits 10 m)}

/-- A051903(n): maximum exponent in the prime factorization of n (0 for n = 1). -/
def maxExp (n : ℕ) : ℕ := n.primeFactors.sup (fun p => n.factorization p)

/-- The lowest position (from 0 at the units digit) of a digit 1 in the decimal expansion of m. -/
def lowestOne (m : ℕ) : ℕ := (Nat.digits 10 m).idxOf 1

theorem main : ∀ n : ℕ, 1 ≤ n → lowestOne (a n) = maxExp n := by
  sorry

end OMA.S_oeis_a329440
