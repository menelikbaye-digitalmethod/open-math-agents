import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Data.ZMod.Basic

/-!
# Divisibility by 2n−1 in Hanna’s ternary reversion series
Source: https://oeis.org/A259268 (Paul D. Hanna, June 2015)
Credit: @NOELOO6

The two substitution identities express compositional reversion. The
zero constant term fixes the constant of integration in the companion
series whose derivative is twice the first series. Proves integrality of the rational coefficients and Hanna's exact divisibility
at every positive index.
-/
namespace OMA.S_oeis_a259268
open PowerSeries
open scoped PowerSeries
noncomputable section

abbrev Pair (R : Type*) [CommRing R] := PowerSeries R × PowerSeries R

def Defines (k : ℕ) (p : Pair ℚ) : Prop :=
  let U := X-C ((k+1:ℕ):ℚ)*(p.1*p.2^k)
  (constantCoeff p.1=0 ∧ constantCoeff p.2=0) ∧
  derivative ℚ p.2=2*p.1 ∧ subst p.1 U=X ∧ subst U p.1=X

theorem main : (∃! p : Pair ℚ, Defines 2 p) ∧
    ∀ p : Pair ℚ, Defines 2 p → ∃ a b : ℤ⟦X⟧,
      p.1=map (Int.castRingHom ℚ) a ∧ p.2=map (Int.castRingHom ℚ) b ∧
      (∀ n : ℕ,(n:ZMod 4)≠1 → coeff n a=0) ∧
      (∀ n : ℕ,(n:ZMod 4)≠2 → coeff n b=0) ∧
      ∀ n : ℕ, 0<n → coeff (4*n-3) a=((2:ℤ)*n-1)*coeff (4*n-2) b := by
  sorry

end
end OMA.S_oeis_a259268
