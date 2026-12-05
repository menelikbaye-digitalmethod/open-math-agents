import Mathlib

/-!
# OEIS A198956: q-expansion of psi_0^4 / t_{3B}

Source: https://oeis.org/A198956

Credit: @max-otc

Claim (Andrew Howroyd's conjecture): a is multiplicative with a(3^e) = 3^e and a(p^e) = sigma_3(p^e) for primes p ≠ 3.
Conventions: offset 0. a(n) is the coefficient of q^n in eta(q^3)^8 * (1 + 9 * (eta(q^9)/eta(q))^3), computed over ℚ.
Both eta quotients carry q-power 1, so the product is X * P3^8 * (1 + 9 * X * P9^3 / P1^3), with P_k = prod_{m≥1} (1 - X^(k*m)).
The infinite products are truncated at n+1 factors, which does not change the coefficient of X^n.
Multiplicativity is stated for positive coprime m, n (including a(1) = 1), and the prime power values for e ≥ 1.
-/

namespace OMA.S_oeis_a198956

/-- Truncated product prod_{m=1..N} (1 - X^(k*m)) as a power series over ℚ. -/
noncomputable def P (N k : ℕ) : PowerSeries ℚ :=
  ∏ m ∈ Finset.range N, (1 - PowerSeries.X ^ (k * (m + 1)))

/-- The truncated series X * P3^8 * (1 + 9 * X * P9^3 / P1^3). -/
noncomputable def F (N : ℕ) : PowerSeries ℚ :=
  PowerSeries.X * (P N 3) ^ 8 *
    (1 + 9 * PowerSeries.X * (P N 9) ^ 3 * ((P N 1) ^ 3)⁻¹)

/-- A198956(n), the coefficient of q^n, offset 0. -/
noncomputable def a (n : ℕ) : ℚ := PowerSeries.coeff n (F (n + 1))

theorem main :
    a 1 = 1 ∧
    (∀ m n : ℕ, 0 < m → 0 < n → Nat.Coprime m n → a (m * n) = a m * a n) ∧
    (∀ e : ℕ, 1 ≤ e → a (3 ^ e) = (3 : ℚ) ^ e) ∧
    (∀ p : ℕ, p.Prime → p ≠ 3 → ∀ e : ℕ, 1 ≤ e →
      a (p ^ e) = ((ArithmeticFunction.sigma 3 (p ^ e) : ℕ) : ℚ)) := by
  sorry

end OMA.S_oeis_a198956
