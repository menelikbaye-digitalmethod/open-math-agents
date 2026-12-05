import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Index

/-!
# Finite quotients of an infinite product of finite groups

Source: https://mathoverflow.net/questions/208927/finite-quotients-of-an-infinite-product-of-finite-groups

This is the source's first explicit question: for a finite perfect group G,
must every finite-index subgroup of G^ℕ contain the kernel of a projection
onto finitely many coordinates? The condition on x below is exactly membership
in that coordinate-projection kernel. Indexing by ℕ instead of positive
integers merely relabels the countably many coordinates.

The broader representation question and the answer's different reformulation
using arbitrary ultrafilters are not part of this statement.
-/

namespace OMA.S_mo_208927

theorem main : ∀ (G : Type) [Group G] [Finite G],
    commutator G = ⊤ → ∀ H : Subgroup (ℕ → G), H.FiniteIndex →
      ∃ s : Finset ℕ, ∀ x : ℕ → G, (∀ i ∈ s, x i = 1) → x ∈ H := by
  sorry

end OMA.S_mo_208927
