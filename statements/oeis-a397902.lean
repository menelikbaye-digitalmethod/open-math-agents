import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Hanna’s parity conjecture for square-exponent diagonals
Source: https://oeis.org/A397902 (Paul D. Hanna, 2026)
Credit: @NOELOO6

The factor with coefficient d^j is the formal geometric series
1/(1−d*x). The original vanishing conditions define A over the
rationals. In the conclusion A comes from an integral series and
its odd coefficients, apart from the first two indices, occur in
blocks of four consecutive degrees ending at powers of two.
-/
namespace OMA.S_oeis_a397902
open PowerSeries
open scoped PowerSeries
noncomputable section

def Defines (a : ℚ⟦X⟧) : Prop := constantCoeff a=0 ∧ ∀ n : ℕ,1<n →
  coeff (n-1) ((1-a)^(n^2)*mk (fun j : ℕ => ((n^2:ℕ):ℚ)^j))=0

theorem main : (∃! a : ℚ⟦X⟧, Defines a) ∧
    ∀ a : ℚ⟦X⟧, Defines a → ∃ f : ℤ⟦X⟧, a=map (Int.castRingHom ℚ) f ∧
    ∀ n : ℕ,2<n → (((coeff n f:ℤ):ZMod 2)=1 ↔
      ∃ k : ℕ,1<k ∧ (n=2^k ∨ n+1=2^k ∨ n+2=2^k ∨ n+3=2^k)) := by
  sorry

end
end OMA.S_oeis_a397902
