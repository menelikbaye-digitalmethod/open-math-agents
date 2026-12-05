import Mathlib

/-!
# Solutions of tau(n) mod (n-1) = 1

Source: https://mathoverflow.net/questions/292486
Credit: @max-otc

Claim: for n > 1, with a(n) = tau(n) mod (n-1) (nonnegative residue), a(n) = 1 holds exactly for n = 4 and n = 16.
Conventions: tau(k) is the coefficient of x^(k-1) in the product of (1 - x^n)^24. The product is truncated at n = k, which does not change that coefficient. The residue is Int.emod, taken in ℤ.
Not stated here: the numerical data (no other solutions up to 10^7, the counts b(k)).
-/

namespace OMA.S_mo_292486

open Polynomial

/-- Ramanujan tau: coefficient of x^(k-1) in the product over n from 1 to k of (1 - x^n)^24. -/
noncomputable def tau (k : ℕ) : ℤ :=
  ((∏ n ∈ Finset.Icc 1 k, (1 - (X : ℤ[X]) ^ n) ^ 24).coeff (k - 1))

theorem main : ∀ n : ℕ, 2 ≤ n → (tau n % ((n : ℤ) - 1) = 1 ↔ n = 4 ∨ n = 16) := by
  sorry

end OMA.S_mo_292486
