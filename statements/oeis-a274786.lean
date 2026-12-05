/-
OEIS A274786:
Diagonal of the rational function 1/(1 - (wxz + wy + wz + xy + xz + y + z)).
Offset: 0,2.
Data: 1, 6, 114, 2940, 87570, 2835756, 96982116, 3446781624, 126047377170, ...

Conjecture (Peter Bala, Sep 21 2021):
a(n) = [x^n] (1 + x)^(2*n) * P(n, (1 + x)/(1 - x))^2,
where P(n, x) denotes the n-th Legendre polynomial.
-/

import Mathlib

namespace OMA.S_oeis_a274786

/-- The 4-variable polynomial `w*x*z + w*y + w*z + x*y + x*z + y + z` in `MvPowerSeries (Fin 4) ℚ`,
with variables `0 -> w`, `1 -> x`, `2 -> y`, `3 -> z`. -/
noncomputable def P : MvPowerSeries (Fin 4) ℚ :=
  MvPowerSeries.X 0 * MvPowerSeries.X 1 * MvPowerSeries.X 3 +
  MvPowerSeries.X 0 * MvPowerSeries.X 2 +
  MvPowerSeries.X 0 * MvPowerSeries.X 3 +
  MvPowerSeries.X 1 * MvPowerSeries.X 2 +
  MvPowerSeries.X 1 * MvPowerSeries.X 3 +
  MvPowerSeries.X 2 +
  MvPowerSeries.X 3

/-- OEIS A274786: the `n`-th diagonal coefficient `[w^n x^n y^n z^n]` of `(1 - P)⁻¹`. -/
noncomputable def a (n : ℕ) : ℚ :=
  MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm (fun _ => n)) (1 - P)⁻¹

/-- The `n`-th Legendre polynomial `P_n(X) ∈ ℚ[X]`, defined by the standard 3-term recurrence:
`P_0 = 1`, `P_1 = X`, `(n + 2) P_{n+2} = (2n + 3) X P_{n+1} - (n + 1) P_n`. -/
noncomputable def legendrePoly : ℕ → Polynomial ℚ
  | 0 => 1
  | 1 => Polynomial.X
  | n + 2 =>
    Polynomial.C (((2 * n + 3 : ℕ) : ℚ) / ((n + 2 : ℕ) : ℚ)) * Polynomial.X * legendrePoly (n + 1) -
    Polynomial.C (((n + 1 : ℕ) : ℚ) / ((n + 2 : ℕ) : ℚ)) * legendrePoly n

/-- Peter Bala's conjecture for OEIS A274786:
`a(n) = [x^n] (1 + x)^(2*n) * P_n((1 + x)/(1 - x))^2` for all `n ≥ 0`. -/
theorem main :
    ∀ n : ℕ,
      a n = PowerSeries.coeff n
        ((1 + PowerSeries.X) ^ (2 * n) *
          (Polynomial.aeval ((1 + PowerSeries.X) * (1 - PowerSeries.X)⁻¹) (legendrePoly n)) ^ 2) := by
  sorry

end OMA.S_oeis_a274786
