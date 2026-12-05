import Mathlib.Combinatorics.Colex
import Mathlib.Data.Nat.Pairing
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Manyama's product and exponential for the set grammar
Source: https://oeis.org/A052870
Credit: @NOELOO6

The INRIA grammar encodes each finite set of distinct branches by its
bit indices. A branch pairs the length of a nonempty unary string
minus one with its child object. The mass of a set is the sum of its
branch weights. A052829 counts branches, and A052870 takes its first
differences. In the product the diagonal d+1 corresponds to j+k
with j ≥ 1 and k ≥ 0. Stabilization is asserted for both truncations.
-/
namespace OMA.S_oeis_a052870
open PowerSeries Finset
open scoped PowerSeries
noncomputable section
def grammar (m : ℕ → ℕ) := ∀ t : ℕ,m t=∑ b∈Finset.equivBitIndices t,
  ((Nat.unpair b).1+1+m (Nat.unpair b).2)
def branches (m : ℕ → ℕ) (n : ℕ) := Nat.card {b : ℕ //
  (Nat.unpair b).1+1+m (Nat.unpair b).2=n}
def differences (m : ℕ → ℕ) (n : ℕ) := branches m (n+1)-branches m n
def series (m : ℕ → ℕ) : ℚ⟦X⟧ := mk fun n => (differences m n:ℚ)
def partialProduct (m : ℕ → ℕ) (N : ℕ) : ℚ⟦X⟧ :=
  ∏ d∈range N,∏ k∈range (d+1),(1+X^(d+1))^differences m k
def partialLog (m : ℕ → ℕ) (N : ℕ) : ℚ⟦X⟧ := ∑ j∈range N,
  C ((-1:ℚ)^((j+1)+1)/((j+1:ℕ):ℚ)) * subst (X^(j+1)) (series m) *
    X^(j+1) * (1-X^(j+1))⁻¹
def logArgument (m : ℕ → ℕ) : ℚ⟦X⟧ := mk fun n => coeff n (partialLog m n)

theorem main : (∃! m,grammar m) ∧ ∀ m,grammar m →
    series m=subst (logArgument m) (PowerSeries.exp ℚ) ∧
    ∀ n N : ℕ,n≤N →
      coeff n (partialProduct m N)=coeff n (series m) ∧
      coeff n (partialLog m N)=coeff n (logArgument m) := by
  sorry

end
end OMA.S_oeis_a052870
