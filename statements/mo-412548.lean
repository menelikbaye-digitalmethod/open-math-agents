import Mathlib

/-!
# The Heine-Borel theorem for the real line

The question looks for a generalization of the closed and bounded subsets of non-Archimedean fields to
topological spaces. Formalized here: the classical case it generalizes: a subset of `ℝ` is compact
exactly when it is closed and bounded.

Source: https://mathoverflow.net/questions/412548
-/

namespace OMA.S_mo_412548

theorem main : ∀ s : Set ℝ, IsCompact s ↔ IsClosed s ∧ Bornology.IsBounded s := by
  sorry

end OMA.S_mo_412548
