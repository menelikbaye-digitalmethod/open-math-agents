import Mathlib.RingTheory.PowerSeries.Basic

-- Credit: @menelikbaye-digitalmethod
namespace OMA.S_oeis_a295766

/-- Paul D. Hanna's parity conjecture for OEIS A295766. The series begins
with constant and linear coefficients equal to one. Its defining relation
is written over the integers by clearing the square denominator. The odd
indices are one less than the entries of A075427, equivalently those
indices for which adding two or three gives a power of two.

Sources: https://oeis.org/A295766 and https://oeis.org/A075427 -/
theorem main :
    ∀ A : PowerSeries ℤ, PowerSeries.constantCoeff A = 1 →
      PowerSeries.coeff 1 A = 1 →
      (∀ n : ℕ, 2 ≤ n →
        PowerSeries.coeff (n-1) (A^(n^2)) =
          (n:ℤ)^2 * PowerSeries.coeff (n-2) (A^(n^2))) →
      ∀ k : ℕ, Odd (PowerSeries.coeff k A) ↔
        (∃ j : ℕ, k+2 = 2^j) ∨ (∃ j : ℕ, k+3 = 2^j) := by
  sorry

end OMA.S_oeis_a295766
