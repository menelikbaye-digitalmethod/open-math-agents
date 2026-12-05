import Mathlib

/-!
# Ratios of the reduced numerators of the inverse prime series

Clark Kimberling defines A225131 by the convolution inverse of the primes
7, 13, 19, 31, 37, ... in the progression 1 modulo 6. This choice agrees with
the title, worked convolution and program. The entry links to A007528, the
complementary progression 5 modulo 6. Our coefficient index 0 gives OEIS
index 1. The conjecture says that the displayed ratios have no finite real limit.

Source: https://oeis.org/A225131
-/
namespace OMA.S_oeis_a225131

open Filter

noncomputable def primesIn (q a n : ℕ) : ℕ :=
  Nat.nth (fun p => p.Prime ∧ p ≡ a [MOD q]) n

noncomputable def primeSeries (p : ℕ → ℕ) : PowerSeries ℚ :=
  PowerSeries.mk (fun n => (p n : ℚ))

noncomputable def reciprocal (p : ℕ → ℕ) (n : ℕ) : ℚ :=
  PowerSeries.coeff n (primeSeries p)⁻¹

noncomputable def numerator (p : ℕ → ℕ) (n : ℕ) : ℤ :=
  (reciprocal p n).num

theorem main : ¬ ∃ L : ℝ, Tendsto
    (fun n => (numerator (primesIn 6 1) (n+1):ℝ) / numerator (primesIn 6 1) n) atTop (nhds L) := by
  sorry

end OMA.S_oeis_a225131

