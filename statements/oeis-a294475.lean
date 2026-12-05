-- Credit: @menelikbaye-digitalmethod
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Substitution

namespace OMA.S_oeis_a294475

/-- After its initial two terms, every term of OEIS A294475 is even.
The fibbinary generating function is determined by its constant term and the
identity below. Its signed inverse-power coefficient divided by `(n+1)^2`
is the term of A294475. Clearing the denominator expresses exact evenness
over the integers.

Source: https://oeis.org/A294475 -/
theorem main :
    ∀ F : PowerSeries ℤ, PowerSeries.constantCoeff F = 1 →
      F = PowerSeries.subst (PowerSeries.X ^ 2) F +
        PowerSeries.X * PowerSeries.subst (PowerSeries.X ^ 4) F →
      ∀ n : ℕ, 2 ≤ n → ∃ k : ℤ,
        (-1 : ℤ)^n * PowerSeries.coeff n ((Ring.inverse F) ^ ((n+1)^2)) =
          2 * ((n : ℤ) + 1)^2 * k := by
  sorry

end OMA.S_oeis_a294475
