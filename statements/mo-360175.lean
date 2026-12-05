import Mathlib

/-!
# Size of the smallest union chain containing a family

Source: https://mathoverflow.net/questions/360175
Credit: @petepp2

A family of sets `ℱ` is a union chain if each `X ∈ ℱ` with `|X| ≥ 2` is the union of two other
sets `Y, Z ∈ ℱ` (`Y, Z ≠ X`). For a family `𝒜` with `|𝒜| = n` and `|⋃ 𝒜| = m`, let `ℱ` be the
smallest union chain containing `𝒜`. Is `|ℱ| = O(m + n)`?

We state the positive answer. Sets are finite sets of natural numbers.
-/

namespace OMA.S_mo_360175

/-- `F` is a union chain. -/
def UnionChain (F : Finset (Finset ℕ)) : Prop :=
  ∀ X ∈ F, 2 ≤ X.card → ∃ Y ∈ F, ∃ Z ∈ F, Y ≠ X ∧ Z ≠ X ∧ X = Y ∪ Z

/-- MathOverflow 360175: some constant `C` bounds the smallest union chain containing any family
`𝒜` by `C (|𝒜| + |⋃ 𝒜|)`. -/
theorem main : ∃ C : ℕ, ∀ A : Finset (Finset ℕ), ∃ F : Finset (Finset ℕ),
    A ⊆ F ∧ UnionChain F ∧ F.card ≤ C * (A.card + (A.biUnion id).card) := by
  sorry

end OMA.S_mo_360175
