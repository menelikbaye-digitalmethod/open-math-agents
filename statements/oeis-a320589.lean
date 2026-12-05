import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Topology.Order.Basic

/-!
# OEIS A320589: Asymptotic conjecture for `(1/(1 + x)) * ∑_{k≥1} k x^k / (x^k + (1 + x)^k)`

Source: https://oeis.org/A320589
Conjecture (Vaclav Kotesovec, Jun 26 2019):
  `a(n) ~ -(-1)^n * c * 2^n * n`, where `c = Pi^2 / 48 = 0.205616758356...`

Formalization notes:
* Offset 1 (`a(1) = 1, a(2) = -1, a(3) = 4, a(4) = -13, ...`).
* In the formal power series ring `PowerSeries ℝ`, every denominator `1 + X` and
  `X^k + (1 + X)^k` (for `k ≥ 1`) has constant term `1`, hence is invertible.
* Since the `k`-th summand `k * X^k * (X^k + (1 + X)^k)⁻¹` has order at least `k`,
  summing `k` over `1..n` gives the exact `x^n` coefficient of the infinite formal sum
  `(1/(1 + x)) * ∑_{k≥1} k x^k / (x^k + (1 + x)^k)` for every `n ≥ 1`.
* Verified against all 21 OEIS DATA terms `a(1)..a(21)` (`1, -1, 4, -13, ..., 8687753`).
-/

namespace OMA.S_oeis_a320589

/-- Truncated generating function `(1 + X)⁻¹ * ∑_{k=1}^N k * X^k * (X^k + (1 + X)^k)⁻¹`,
agreeing with the infinite formal power series through degree `N`. -/
noncomputable def gfTrunc (N : ℕ) : PowerSeries ℝ :=
  (1 + PowerSeries.X)⁻¹ *
    ∑ k ∈ Finset.Icc 1 N,
      (k : PowerSeries ℝ) * PowerSeries.X ^ k *
        (PowerSeries.X ^ k + (1 + PowerSeries.X) ^ k)⁻¹

/-- OEIS A320589(n): coefficient of `x^n` in `(1/(1 + x)) * ∑_{k≥1} k x^k / (x^k + (1 + x)^k)`. -/
noncomputable def a (n : ℕ) : ℝ :=
  PowerSeries.coeff n (gfTrunc n)

/-- Conjecture (Vaclav Kotesovec, Jun 26 2019): `a(n) ~ -(-1)^n * (π² / 48) * 2^n * n`. -/
theorem main :
    Filter.Tendsto
      (fun n : ℕ => a n / (-((-1 : ℝ) ^ n) * (Real.pi ^ 2 / 48) * (2 : ℝ) ^ n * (n : ℝ)))
      Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a320589
