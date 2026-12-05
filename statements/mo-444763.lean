import Mathlib

/-!
# A complex integral identity

Source: https://mathoverflow.net/questions/444763

The question asks for a proof of
`Re ∫_0^∞ exp(-i k - k / √(1 - 4 i k)) dk = Im ∫_0^{1/4} exp(-k + i k / √(1 - 4 k)) dk`,
where `√` is the principal square root.

We state that the first integrand is integrable on `(0, ∞)` (so the improper integral converges
absolutely and equals the Lebesgue integral used below), that the second integrand is integrable
on `[0, 1/4]` (it is bounded, although it oscillates infinitely often near `k = 1/4`), and that
the identity holds. The principal square root of a complex number `u` is `u ^ (1 / 2 : ℂ)`.
-/

namespace OMA.S_mo_444763

open Complex

/-- The integrand `exp(-i k - k / √(1 - 4 i k))` on `(0, ∞)`. -/
noncomputable def lhsIntegrand (k : ℝ) : ℂ :=
  cexp (-(I * k) - k / (1 - 4 * I * k) ^ (1 / 2 : ℂ))

/-- The integrand `exp(-k + i k / √(1 - 4 k))` on `[0, 1/4]`. -/
noncomputable def rhsIntegrand (k : ℝ) : ℂ :=
  cexp (-(k : ℂ) + I * k / (Real.sqrt (1 - 4 * k) : ℂ))

theorem main :
    MeasureTheory.IntegrableOn lhsIntegrand (Set.Ioi 0) ∧
      IntervalIntegrable rhsIntegrand MeasureTheory.volume 0 (1 / 4) ∧
      (∫ k in Set.Ioi (0 : ℝ), lhsIntegrand k).re = (∫ k in (0 : ℝ)..(1 / 4), rhsIntegrand k).im := by
  sorry

end OMA.S_mo_444763
