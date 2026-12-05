import Mathlib

/-!
# George Beck's Ferrers intersection matrix

Source: https://oeis.org/A290959. The displayed conjecture uses A000005(n+2).
A partition is represented by its Ferrers diagram in a zero-based n by n box:
a lower set of exactly n cells. Each matrix entry is the size of an intersection.
-/
namespace OMA.S_oeis_a290959
open Finset
def boardBox (n : ℕ) := range n ×ˢ range n

open Classical in
/-- The finite set of all n-cell Ferrers diagrams. -/
noncomputable def diagrams (n : ℕ) : Finset (Finset (ℕ × ℕ)) :=
  ((boardBox n).powersetCard n).filter (fun s : Finset (ℕ × ℕ) => IsLowerSet (s : Set (ℕ × ℕ)))

abbrev Shape (n : ℕ) := ↥(diagrams n)

open Classical in
noncomputable def intersectionRank (n : ℕ) : ℕ :=
  (Matrix.of fun p q : Shape n => ((p.val ∩ q.val).card : ℚ)).rank

theorem main : ∀ n : ℕ, 3 < n →
    intersectionRank (n+1) - intersectionRank n = (n+2).divisors.card := by
  sorry

end OMA.S_oeis_a290959
