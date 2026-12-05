import Mathlib

/-!
# What is the maximal number of partitions with this maximal intersection property?

Source: https://mathoverflow.net/questions/218070
Credit: @marcusbuffett
-/

namespace OMA.S_mo_218070

open scoped BigOperators

/-- The packing bound for families of equipartitions. A subset of size
`ell + 1` can occur in at most one block across the entire family.
Partitions are indexed by `Fin m`, with the fibers of each map as its blocks. -/
theorem main : ∀ (s k m ell : ℕ) (_ : 1 ≤ ell) (_ : ell ≤ s)
    (p : Fin m → Fin (s * k) → Fin k)
    (_distinct : ∀ i j, i ≠ j →
      (Set.range fun a => {x | p i x = a}) ≠ (Set.range fun a => {x | p j x = a}))
    (_blocks : ∀ i a, ((Finset.univ : Finset (Fin (s * k))).filter
      fun x => p i x = a).card = s)
    (_intersection : ∀ i j, i ≠ j → ∀ a b,
      ((Finset.univ : Finset (Fin (s * k))).filter
        fun x => p i x = a ∧ p j x = b).card ≤ ell),
    m ≤ k ^ (s * k) ∧ m * k * s.choose (ell + 1) ≤ (s * k).choose (ell + 1) := by
  sorry

end OMA.S_mo_218070
