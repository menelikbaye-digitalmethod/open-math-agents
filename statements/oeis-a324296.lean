import Mathlib

/-!
# A324296: the values of A217157 are at most 16

Source: https://oeis.org/A324296
Credit: @max-otc

A324296(n) is the smallest m with A217157(m) = n, where A217157(m) is the least k ≥ 1 such that the decimal expansion of m^k has two consecutive equal digits (m ≥ 2).
Conjecture: the sequence is finite with at most 16 terms. Here this is read as: no m ≥ 2 has A217157(m) > 16, i.e. every m ≥ 2 has some k with 1 ≤ k ≤ 16 such that m^k has two adjacent equal digits.
Conventions: m ranges over m ≥ 2 (the offset of A217157), and k starts at 1.
Not stated here: the individual listed terms.
-/

namespace OMA.S_oeis_a324296

/-- A natural number has two adjacent equal decimal digits. -/
def HasRepeat (N : ℕ) : Prop :=
  ∃ i, i + 1 < (Nat.digits 10 N).length ∧
    (Nat.digits 10 N).getD i 0 = (Nat.digits 10 N).getD (i + 1) 0

/-- Every m ≥ 2 has an exponent k in [1, 16] with m^k having two consecutive identical digits. -/
theorem main : ∀ m : ℕ, 2 ≤ m → ∃ k : ℕ, 1 ≤ k ∧ k ≤ 16 ∧ HasRepeat (m ^ k) := by
  sorry

end OMA.S_oeis_a324296
