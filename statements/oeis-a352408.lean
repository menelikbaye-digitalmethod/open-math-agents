import Mathlib.RingTheory.PowerSeries.Catalan
import Mathlib.RingTheory.PowerSeries.Expand

/-!
# Hanna's divisibility conjecture for a Catalan coefficient
Source: https://oeis.org/A352408 (Paul D. Hanna, March 2022)
Credit: @NOELOO6

The conjectured integer quotient is divisible by three. Expressing the
numerator as an exact multiple of three times the original denominator
also asserts the integrality of that quotient.
-/
namespace OMA.S_oeis_a352408
open PowerSeries
open scoped PowerSeries
noncomputable section

def Cℤ : ℤ⟦X⟧ := PowerSeries.map (Nat.castRingHom ℤ) catalanSeries

theorem main : ∀ n : ℕ, 0<n →
    ∃ k : ℤ, coeff (n+1) ((1+X-X^2*expand 3 (by decide) Cℤ)^(n*(2*n+1))) =
      (n*(2*n+1):ℕ)*(3*k) := by
  sorry

end
end OMA.S_oeis_a352408
