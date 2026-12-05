import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Topology.Instances.Rat

/-!
# Peter Kagey's ménage triangle conjectures
Source: https://oeis.org/A332709 and https://oeis.org/A127548
Credit: @NOELOO6

In one-based notation the row counts permutations avoiding the diagonal
and the circular successor, with first image k. Thus 3 ≤ k ≤ n.
The adjacent difference compares two entries of the row, so k ≥ 4.
The second sequence is given by its original factorial generating series.
-/
namespace OMA.S_oeis_a332709
open PowerSeries
open scoped PowerSeries.WithPiTopology
noncomputable section

def entry : ℕ → ℕ → ℕ
  | N+1,k+1 => Nat.card {π : Equiv.Perm (Fin (N+1)) //
      (π 0).val=k ∧ ∀ i, π i≠i ∧ π i≠finRotate (N+1) i}
  | _,_ => 0

def term (s : ℕ) : ℚ⟦X⟧ :=
  C (s.factorial : ℚ) * (X * ((1+X : ℚ⟦X⟧)⁻¹)^2)^s

theorem main :
    (∀ n : ℕ, 3 ≤ n → ∃ p : ℕ, 3 ≤ p ∧ p ≤ n ∧
      (∀ i : ℕ, 3 ≤ i → i < p → entry n i ≤ entry n (i+1)) ∧
      (∀ i : ℕ, p ≤ i → i < n → entry n (i+1) ≤ entry n i)) ∧
    Summable term ∧
    (∀ n k : ℕ, 4 ≤ k → 2*k-3 ≤ n →
      (entry n k : ℚ)-entry n (k-1)=coeff (n+4-2*k) (∑' s, term s)) := by
  sorry
end
end OMA.S_oeis_a332709
