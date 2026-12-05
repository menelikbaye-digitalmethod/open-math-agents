import Mathlib

/-!
Schwob’s enumeration of finite lower sets of the Young–Fibonacci lattice. Words encode the letters one and two by false and true. The recurrence in the OEIS definition specifies the number of balanced series-reduced plane trees.

Source: https://oeis.org/A119262 (CC BY-SA 4.0).
-/

namespace OMA.S_oeis_a119262

open Filter Topology
open scoped Classical

def predecessors : List Bool → Finset (List Bool)
  | [] => ∅
  | false :: w => {w}
  | true :: w => insert (false :: w) ((predecessors w).image (true :: ·))

def lowerIdeal (I : Finset (List Bool)) : Prop :=
  ∀ w ∈ I, predecessors w ⊆ I

theorem main : ∀ a : ℕ → ℕ, a 0 = 0 → a 1 = 1 →
    (∀ n : ℕ, 2 ≤ n → a n = ∑ k ∈ Finset.Icc 1 (n/2),
      a k * (n-k-1).choose (k-1)) →
    ∀ m : ℕ, {I : Finset (List Bool) | lowerIdeal I ∧ I.card = m}.ncard =
      a (m+1) := by sorry

end OMA.S_oeis_a119262
