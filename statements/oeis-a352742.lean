import Mathlib

/-!
# OEIS A352742: no term is a multiple of 5

Source: https://oeis.org/A352742
Credit: @max-otc

a(n) is the smallest number > 1 that is not divisible by 10 but is divisible by the n-th power of the sum of its digits. Offset 1.
The stated claim is the OEIS conjecture that no term is a multiple of 5, for all n ≥ 1.
Not stated here: the comment that a(28) = 265^28 disproves this conjecture, so the statement is expected to be false.
-/

namespace OMA.S_oeis_a352742

/-- a(n): the least m > 1 with 10 ∤ m and (digit sum of m)^n ∣ m. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {m : ℕ | 1 < m ∧ ¬ 10 ∣ m ∧ ((Nat.digits 10 m).sum) ^ n ∣ m}

theorem main : ∀ n : ℕ, 1 ≤ n → ¬ 5 ∣ a n := by
  sorry

end OMA.S_oeis_a352742
