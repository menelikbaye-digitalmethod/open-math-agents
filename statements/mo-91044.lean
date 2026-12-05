import Mathlib

/-!
The question asks for an algorithm deciding when one distribution on the subsets of a finite set
dominates another, a matching problem in the power set lattice. The classical matching result in
that lattice is Sperner's theorem, stated here: an antichain of subsets of an n-element set has at
most C(n, ⌊n/2⌋) members.

Source: https://mathoverflow.net/questions/91044
-/

namespace OMA.S_mo_91044

/-- Sperner's theorem. -/
theorem main : ∀ (n : ℕ) (𝒜 : Finset (Finset (Fin n))),
    IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin n))) → 𝒜.card ≤ n.choose (n / 2) := by
  sorry

end OMA.S_mo_91044
