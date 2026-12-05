import Mathlib.RingTheory.PowerSeries.Catalan
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Data.ZMod.Basic

/-!
# Hanna's congruences for the series with a zero coefficient diagonal
Source: https://oeis.org/A352409 (Paul D. Hanna, March 2022)
Credit: @NOELOO6

The integral coefficient equations are the original definition. All four
coefficient congruences and the proposed generating functions occur in
the conclusion. OEIS A039969(n) is defined as Catalan(n) modulo three.
-/
namespace OMA.S_oeis_a352409
open PowerSeries
open scoped PowerSeries
noncomputable section

def defines (v : ℤ⟦X⟧) : Prop :=
  ∀ n : ℕ, coeff (n+1) ((1+X-X^2*v)^(n*(2*n+1)))=0

def red₃ := PowerSeries.map (Int.castRingHom (ZMod 3))

def C₃ := red₃ (PowerSeries.map (Nat.castRingHom ℤ) catalanSeries)

theorem main : (∃! v : ℤ⟦X⟧, defines v) ∧
    ∀ v : ℤ⟦X⟧, defines v →
      red₃ v=expand 3 (by decide) C₃ ∧ red₃ v=C₃^3 ∧
      red₃ v=1+X^3*(red₃ v)^2 ∧
      ∀ n : ℕ, ((coeff (3*n) v:ℤ):ZMod 3)=(catalan n:ZMod 3) ∧
        ((coeff (3*n+1) v:ℤ):ZMod 3)=0 ∧ ((coeff (3*n+2) v:ℤ):ZMod 3)=0 ∧
        ((coeff n v:ℤ):ZMod 2)=1 := by
  sorry

end
end OMA.S_oeis_a352409
