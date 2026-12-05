import Mathlib

/-!
# A341654: sign conjecture for even n, k

Source: https://oeis.org/A341654
Credit: @max-otc

Claim: T(n,k) < 0 whenever n and k are both even (n, k ≥ 1), except for (n,k) = (2,2).
Conventions: T(n,k) is 0 if no j ≥ 1 has d(j) = n and d(j+1) = k. Otherwise it is the least such j,
taken positive if exactly one such j exists and negative if more than one exists.
-/

namespace OMA.S_oeis_a341654

/-- The set of j ≥ 1 such that j has n divisors and j+1 has k divisors. -/
def S (n k : ℕ) : Set ℕ :=
  {j | 0 < j ∧ (Nat.divisors j).card = n ∧ (Nat.divisors (j + 1)).card = k}

/-- The table entry T(n,k) of A341654. -/
noncomputable def T (n k : ℕ) : ℤ :=
  if S n k = ∅ then 0
  else if (S n k).encard = 1 then ((sInf (S n k) : ℕ) : ℤ)
  else -((sInf (S n k) : ℕ) : ℤ)

theorem main : ∀ n k : ℕ, 0 < n → 0 < k → Even n → Even k → (n, k) ≠ (2, 2) → T n k < 0 := by
  sorry

end OMA.S_oeis_a341654
