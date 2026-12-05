import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Data.ZMod.Basic

/-!
# Hanna's divisibility conjecture for a self-composed power series
Source: https://oeis.org/A212425
Credit: @NOELOO6

Write j = n−1, so j begins at zero. The original series has zero
constant term and satisfies A(x) = (x+A(A(x)))^b. The selected
coefficient is the one in degree (b²−1)j+b, and its proposed divisor
is (b−1)j+1. The concrete entry uses b = 3. The source also
asks for the statement for general b.
-/
namespace OMA.S_oeis_a212425
open PowerSeries
open scoped PowerSeries
noncomputable section

def defines (b : ℕ) (a : ℚ⟦X⟧) :=
  constantCoeff a=0 ∧ a=(X+subst a a)^b

def general (b : ℕ) := (∃! a : ℚ⟦X⟧,defines b a) ∧
  ∀ a : ℚ⟦X⟧,defines b a → ∃ z : ℤ⟦X⟧,map (Int.castRingHom ℚ) z=a ∧
    (∀ n : ℕ,(n:ZMod (b*b-1))≠b → coeff n z=0) ∧
    ∀ j : ℕ,(((b-1)*j+1:ℕ):ℤ)∣coeff ((b*b-1)*j+b) z

theorem main : ((∃! a : ℚ⟦X⟧,defines 3 a) ∧
    ∀ a : ℚ⟦X⟧,defines 3 a → ∀ j : ℕ,∃ z : ℤ,coeff (8*j+3) a=((2*j+1:ℕ):ℚ)*z) ∧
    ∀ b : ℕ,2≤b → general b := by
  sorry

end
end OMA.S_oeis_a212425
