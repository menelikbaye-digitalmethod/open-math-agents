import Mathlib

/-!
# Positivity of certain polynomial coefficients

Source: https://mathoverflow.net/questions/302028
Credit: @max-otc

The rational function F_n(q) = (1-q)^(-2n) * sum_{k=0}^n (-q)^k (2k+1)/(n+k+1) * C(2n,n-k)
* prod_{j≠k, 0≤j≤n} (1+q^(2j+1))/(1+q) is claimed to be a polynomial with positive coefficients,
for every n.
Conventions: 'positive' is read as nonnegative (coefficients may be 0). F_n is expressed by clearing
denominators: P * (1-X)^(2n) * (1+X)^n equals the numerator sum, where each product has n factors.
Not stated here: the remark F_n(1) = E_{2n} (Euler numbers).
-/

namespace OMA.S_mo_302028

open Polynomial

/-- The Catalan-triangle number (2k+1)/(n+k+1) * C(2n, n-k) as a rational. -/
def cat (n k : ℕ) : ℚ := ((2 * k + 1 : ℚ) / (n + k + 1)) * (Nat.choose (2 * n) (n - k) : ℚ)

/-- Numerator: sum_k (-X)^k cat(n,k) prod_{j≠k} (1+X^(2j+1)). -/
noncomputable def num (n : ℕ) : ℚ[X] :=
  ∑ k ∈ Finset.range (n + 1),
    (-X) ^ k * C (cat n k) *
      ∏ j ∈ (Finset.range (n + 1)).erase k, (1 + X ^ (2 * j + 1))

theorem main : ∀ n : ℕ, ∃ P : ℚ[X],
    P * ((1 - X) ^ (2 * n) * (1 + X) ^ n) = num n ∧ ∀ i : ℕ, 0 ≤ P.coeff i := by
  sorry

end OMA.S_mo_302028
