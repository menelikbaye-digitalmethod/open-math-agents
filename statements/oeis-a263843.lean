import Mathlib

/-!
# OEIS A263843: Reversion of g.f. for A162395 (squares with signs)

Source: https://oeis.org/A263843
Credit: Sudharsan Rajendiran

A263843 is the series reversion of the g.f. `x(1 - x)/(1 + x)^3` of A162395 (`1, -4, 9, -16, ...`);
offset 0, data `0, 1, 4, 23, 156, 1162, ...`. Its g.f. `G(x)` satisfies `G = x(1 + G)^3/(1 - G)`.
Peter Bala (Apr 2020) lets `A(x) = G(x)/x = 1 + 4x + 23x^2 + ...` (the sequence with offset 0) and
conjectures that for every positive integer `r` and every integer `s`, the sequence
`b(r,s;n) = [x^(rn)] A(x)^(sn)` satisfies the supercongruences
`b(n p^k) == b(n p^(k-1)) (mod p^(3k))` for all primes `p >= 3` and all positive integers `n, k`
(the case `r = s = 1` being `b = 1, 4, 62, 1084, ...`). We state this general conjecture.

Conventions: series are in `ℚ⟦X⟧`. `A` is characterized as a hypothesis by
`A (1 - X A) = (1 + X A)^3`, i.e. `G = X A` satisfies `G (1 - G) = X (1 + G)^3`, which is the
reversion property; comparing coefficients shows this equation has exactly one solution (it forces
constant coefficient `1` and determines each coefficient from the earlier ones). For `s < 0`,
`A^(sn)` is `(A⁻¹)^(|s| n)` (`A` has constant coefficient `1`). A congruence `u == v (mod m)` is
stated as `u - v = m * z` for an integer `z`.
-/

namespace OMA.S_oeis_a263843

/-- `A^(s m)` for an integer `s`, using the inverse for negative `s`. -/
noncomputable def zpowMul (A : PowerSeries ℚ) (s : ℤ) (m : ℕ) : PowerSeries ℚ :=
  if 0 ≤ s then A ^ (s.toNat * m) else A⁻¹ ^ (s.natAbs * m)

/-- Bala's `b(r,s;n) = [x^(rn)] A(x)^(sn)`. -/
noncomputable def b (A : PowerSeries ℚ) (r : ℕ) (s : ℤ) (n : ℕ) : ℚ :=
  PowerSeries.coeff (r * n) (zpowMul A s n)

open PowerSeries in
theorem main : ∀ A : PowerSeries ℚ, A * (1 - X * A) = (1 + X * A) ^ 3 →
    ∀ r : ℕ, 1 ≤ r → ∀ s : ℤ, ∀ p : ℕ, p.Prime → 3 ≤ p → ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, 1 ≤ k →
      ∃ z : ℤ, b A r s (n * p ^ k) - b A r s (n * p ^ (k - 1)) = (p : ℚ) ^ (3 * k) * z := by
  sorry

end OMA.S_oeis_a263843
