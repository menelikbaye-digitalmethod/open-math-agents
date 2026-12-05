import Mathlib.Analysis.Real.Sqrt
import Mathlib.Order.Lattice.Nat

/-!
# The record locations of the four-square balance gap

Source: https://oeis.org/A396760
Author of the conjecture: Nenad Micic, June 2026
Credit: @NOELOO6

A122921(n) is the smallest possible largest part x of an ordered
representation n = x² + y² + z² + w², x ≥ y ≥ z ≥ w ≥ 0. Subtract
the natural ceiling of the real square root of n/4. A396760 lists
the positive indices attaining a strict record for this gap.
-/
namespace OMA.S_oeis_a396760
noncomputable section

def sorted (n x : ℕ) := ∃ y z w : ℕ,x≥y ∧ y≥z ∧ z≥w ∧ x^2+y^2+z^2+w^2=n
def sourceLargest (n : ℕ) := sInf {x : ℕ | sorted n x}
def sourceGap (n : ℕ) := sourceLargest n-⌈Real.sqrt ((n:ℝ)/4)⌉₊

theorem main : ∀ n : ℕ,
    (0<n ∧ ∀ j,0<j → j<n → sourceGap j<sourceGap n) ↔
    (n=1 ∨ n=11 ∨ n=53 ∨ (∃ k : ℕ,n=96*4^k) ∨
      (∃ k : ℕ,n=224*4^k) ∨ ∃ k : ℕ,n=2816*4^k) := by
  sorry

end
end OMA.S_oeis_a396760
