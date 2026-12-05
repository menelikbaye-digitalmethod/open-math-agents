import Mathlib

/-!
# OEIS A156703: terms by digit length

Source: https://oeis.org/A156703
Credit: @max-otc

Claim: for every L ≥ 1, exactly 2L+1 terms of the sequence have exactly L decimal digits (3 single-digit, 5 two-digit, 7 three-digit, ...).
Conventions: offset 1. The term a(n) is 10^d*(k-1)/k, where k = A003592(n+1) = 2^i*5^j and d = max(i,j) (Robert Israel's formula). Here A003592(n+1) is Nat.nth of the 5-smooth-over-{2,5} predicate at index n, since A003592 starts 1,2,4,5,8,...
Counting is over indices n ≥ 1 (terms counted with multiplicity).
Not stated here: the vague remark 'as it fills out' and the comment that the sequence 'seems infinite and volatile'.
-/

namespace OMA.S_oeis_a156703

/-- Numbers of the form 2^i * 5^j (A003592). -/
def IsReg (m : ℕ) : Prop := ∃ i j : ℕ, m = 2 ^ i * 5 ^ j

/-- A156703 via the formula a(n) = 10^d*(k-1)/k, k = A003592(n+1), d = max(i,j). -/
noncomputable def a (n : ℕ) : ℕ :=
  let k := Nat.nth IsReg n
  10 ^ (max (k.factorization 2) (k.factorization 5)) * (k - 1) / k

/-- Exactly 2L+1 terms have exactly L digits, for every L ≥ 1. -/
theorem main : ∀ L : ℕ, 1 ≤ L →
    {n : ℕ | 1 ≤ n ∧ (Nat.digits 10 (a n)).length = L}.ncard = 2 * L + 1 := by
  sorry

end OMA.S_oeis_a156703
