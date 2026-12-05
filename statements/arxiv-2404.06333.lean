import Mathlib.RingTheory.LaurentSeries
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace OMA.S_arxiv_2404_06333

/-- The constant-term calculation for the 3-divisibility obstruction in
Section 3.4. The arbitrary power series a represents the tail after q. -/
theorem main : ∀ (Δ : LaurentSeries ℚ) (k : ℤ) (a : PowerSeries ℚ), Δ ≠ 0 →
    let ι := HahnSeries.ofPowerSeries ℤ ℚ
    let C := ι.comp PowerSeries.C
    (C (1 / 2) * Δ * C (k : ℚ) * Δ ^ (-16 : ℤ) *
      ι (PowerSeries.C (1 / 12) + PowerSeries.X * a) * C 8 * Δ ^ (15 : ℤ)).coeff 0 =
      (k : ℚ) / 3 := by
  sorry

end OMA.S_arxiv_2404_06333
