import Mathlib

/-!
# OEIS A206622: Product_{n>0} ((1+x^n)/(1-x^n))^(n^2), supercongruences

Source: https://oeis.org/A206622
Credit: Sudharsan Rajendiran

A206622 has g.f. `A(x) = Product_{n>0} ((1+x^n)/(1-x^n))^(n^2)`. The entry (Peter Bala) states: let
`m` be an integer and define `u(n) = [x^n] A(x)^(m*n)`; we conjecture that the supercongruence
`u(n p^r) ≡ u(n p^(r-1)) (mod p^(3r))` holds for all positive integers `n` and `r` and all primes
`p ≥ 5`. We state this for every integer `m`.

Conventions: power series over `ℚ`. `P N` is the partial product over `1 ≤ k ≤ N`; since the
factor for `k` is `1 + O(x^k)`, `P N` agrees with `A` up to `x^N`, hence `P N ^ e` agrees with
`A ^ e` up to `x^N` for every integer `e`, and `u(n) = [x^n] (P n)^(m n)` exactly. Integer powers
use `⁻¹` (the inverse in `ℚ⟦X⟧`; all constant coefficients are `1`) for negative exponents. The
congruence is stated in `ℚ` as: the difference is `p^(3r)` times an integer.
-/

namespace OMA.S_oeis_a206622

/-- The partial product `Product_{k=1..N} ((1+x^k)/(1-x^k))^(k^2)`. -/
noncomputable def P (N : ℕ) : PowerSeries ℚ :=
  ∏ k ∈ Finset.Icc 1 N,
    ((1 + PowerSeries.X ^ k) * (1 - PowerSeries.X ^ k)⁻¹) ^ (k ^ 2)

/-- Integer powers of a power series over `ℚ`. -/
noncomputable def zpow (A : PowerSeries ℚ) (e : ℤ) : PowerSeries ℚ :=
  if 0 ≤ e then A ^ e.toNat else A⁻¹ ^ (-e).toNat

/-- `u(n) = [x^n] A^(m n)`, computed with the partial product `P n`. -/
noncomputable def u (m : ℤ) (n : ℕ) : ℚ := PowerSeries.coeff n (zpow (P n) (m * n))

theorem main : ∀ m : ℤ, ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ n : ℕ, 0 < n → ∀ r : ℕ, 0 < r →
    ∃ z : ℤ, u m (n * p ^ r) - u m (n * p ^ (r - 1)) = (p : ℚ) ^ (3 * r) * z := by
  sorry

end OMA.S_oeis_a206622
