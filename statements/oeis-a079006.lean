/-
Problem ID: oeis-a079006
OEIS A079006: Expansion of q^(-1/4) * (eta(q) * eta(q^4)^2 / eta(q^2)^3)^2 in powers of q.
https://oeis.org/A079006

OEIS Conjecture (R. J. Mathar / Michael Somos):
- a(n) = A208933(4*n+1) - A215348(4*n+1) (conjectured).

Where:
- A208933: Expansion of phi(q^4) / phi(-q) in powers of q.
- A215348: Expansion of q * phi(q) * psi(q^8) / (phi(-q) * phi(q^4)) in powers of q.
- Ramanujan theta functions: phi(q) = sum_{k in Z} q^(k^2), psi(q) = sum_{k >= 0} q^(k*(k+1)/2).
-/

import Mathlib

namespace OMA.S_oeis_a079006

/-- Substitute `X^s` for `X` in a formal power series (for `s ≥ 1`). -/
noncomputable def substPow (s : ℕ) (f : PowerSeries ℤ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => if s ∣ n then PowerSeries.coeff (n / s) f else 0

/-- Finite truncated product `∏_{k=1}^N (1 - X^(s*k))` in `ℤ⟦X⟧`. -/
noncomputable def etaFin (s N : ℕ) : PowerSeries ℤ :=
  ∏ k ∈ Finset.Icc 1 N, ((1 : PowerSeries ℤ) - PowerSeries.X ^ (s * k))

/-- Exact inverse of `etaFin s N` in `ℤ⟦X⟧`: `∏_{k=1}^N (1 - X^(s*k))⁻¹`. -/
noncomputable def etaFinInv (s N : ℕ) : PowerSeries ℤ :=
  ∏ k ∈ Finset.Icc 1 N, PowerSeries.mk fun n => if s * k ∣ n then (1 : ℤ) else 0

/-- OEIS A079006(n): coefficient of `q^n` in
`q^(-1/4) * (eta(q) * eta(q^4)^2 / eta(q^2)^3)^2 = ∏_{k ≥ 1} ((1 - q^k)(1 - q^(4k))^2 / (1 - q^(2k))^3)^2`. -/
noncomputable def A079006 (n : ℕ) : ℤ :=
  PowerSeries.coeff n (etaFin 1 n ^ 2 * etaFin 4 n ^ 4 * etaFinInv 2 n ^ 6)

open Classical in
/-- Ramanujan's theta function `phi(q) = 1 + 2 * ∑_{k ≥ 1} q^(k^2)`. -/
noncomputable def phiPS : PowerSeries ℤ :=
  PowerSeries.mk fun n =>
    if n = 0 then 1 else if ∃ k : ℕ, k * k = n then 2 else 0

open Classical in
/-- `phi(-q) = 1 + 2 * ∑_{k ≥ 1} (-1)^(k^2) * q^(k^2)`. -/
noncomputable def phiNegPS : PowerSeries ℤ :=
  PowerSeries.mk fun n =>
    if n = 0 then 1 else if ∃ k : ℕ, k * k = n then 2 * (-1 : ℤ) ^ n else 0

open Classical in
/-- Ramanujan's theta function `psi(q) = ∑_{k ≥ 0} q^(k*(k+1)/2)`. -/
noncomputable def psiPS : PowerSeries ℤ :=
  PowerSeries.mk fun n =>
    if ∃ k : ℕ, k * (k + 1) / 2 = n then 1 else 0

/-- OEIS A208933 generating function: `phi(q^4) / phi(-q)` in `ℤ⟦q⟧`. -/
noncomputable def gfA208933 : PowerSeries ℤ :=
  substPow 4 phiPS * Ring.inverse phiNegPS

/-- OEIS A215348 generating function: `q * phi(q) * psi(q^8) / (phi(-q) * phi(q^4))` in `ℤ⟦q⟧`. -/
noncomputable def gfA215348 : PowerSeries ℤ :=
  PowerSeries.X * phiPS * substPow 8 psiPS * Ring.inverse (phiNegPS * substPow 4 phiPS)

/-- OEIS A079006 conjecture: `A079006(n) = A208933(4*n + 1) - A215348(4*n + 1)` for all `n ≥ 0`. -/
theorem main :
    ∀ n : ℕ,
      A079006 n =
        PowerSeries.coeff (4 * n + 1) gfA208933 - PowerSeries.coeff (4 * n + 1) gfA215348 := by
  sorry

end OMA.S_oeis_a079006
