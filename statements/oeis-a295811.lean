import Mathlib.RingTheory.PowerSeries.Basic

-- Credit: @menelikbaye-digitalmethod
namespace OMA.S_oeis_a295811

/-- Paul D. Hanna's parity conjecture for OEIS A295811. The two adjacent
coefficients in each specified power define the generating function. Its odd
coefficients occur exactly at indices one less than a power of two, including
index zero.

Source: https://oeis.org/A295811 -/
theorem main :
    ∀ A : PowerSeries ℤ, PowerSeries.constantCoeff A = 1 →
      (∀ n : ℕ, 2 ≤ n →
        PowerSeries.coeff (n - 1) (A ^ (n ^ 2)) =
          (2 * (n : ℤ)) * PowerSeries.coeff (n - 2) (A ^ (n ^ 2))) →
      ∀ k : ℕ, Odd (PowerSeries.coeff k A) ↔ ∃ j : ℕ, k + 1 = 2 ^ j := by
  sorry

end OMA.S_oeis_a295811
