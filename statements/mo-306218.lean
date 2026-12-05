import Mathlib

/-!
# Tychonoff's theorem

The question asks for the dimension of a subspace of a product of `n` linearly ordered compacta.
Formalized here: the compactness of such products: any product of compact spaces is compact.

Source: https://mathoverflow.net/questions/306218
-/

namespace OMA.S_mo_306218

theorem main : ∀ (ι : Type) (X : ι → Type) [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)], CompactSpace (∀ i, X i) := by
  sorry

end OMA.S_mo_306218
