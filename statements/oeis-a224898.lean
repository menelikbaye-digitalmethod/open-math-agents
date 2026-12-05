import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Beck’s shifted even-minus-odd partition identity
Source: https://oeis.org/A224898 and https://oeis.org/A286744 and https://oeis.org/A286745
Credit: @NOELOO6

The signed generating series is the sum over m of the term
(−1)^m x^(m(m+1)) / ((1−x)...(1−x^m)). The coefficient of degree n
uses only m ≤ n. Expanding 1/(1−x) by k+1 gives 1/(1−x^(k+1)).
The two counting sequences are actual partitions of n into increasing
parts at least two, separated by gaps of at least two, with even and
odd numbers of parts respectively. Both catalogue offsets are zero.
-/
namespace OMA.S_oeis_a224898
open PowerSeries Finset
open scoped PowerSeries
noncomputable section

def ray (k : ℕ) : ℤ⟦X⟧ := expand (k+1) (by omega) (invOneSubPow ℤ 1).val
def summand (m : ℕ) : ℤ⟦X⟧ := X^(m*(m+1))*∏ k∈range m,ray k
def signedGF : ℤ⟦X⟧ := mk fun n =>
  coeff n (∑ m∈range (n+1),C ((-1:ℤ)^m)*summand m)

def gaps : ℕ → List ℕ → Prop
  | _,[] => True
  | s,a::L => s+2≤a ∧ gaps a L
def Parts (n p : ℕ) := {L : List ℕ // gaps 0 L ∧ L.sum=n ∧ L.length%2=p}

theorem main : ∀ n : ℕ, coeff (n+1) signedGF=
    (Nat.card (Parts n 0):ℤ)-(Nat.card (Parts n 1):ℤ) := by
  sorry

end
end OMA.S_oeis_a224898
