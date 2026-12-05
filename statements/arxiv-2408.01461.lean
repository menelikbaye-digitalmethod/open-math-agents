import Mathlib

/-!
# N-compactness of zero-dimensional Lindelöf spaces

AliReza Olfati and Eliza Wajch, *Characterizations of N-compactness and
realcompactness via ultrafilters in the absence of the axiom of choice*,
Theorem 6.1(i). https://arxiv.org/abs/2408.01461

A Lindelöf T₁ space with a clopen basis embeds as a closed subspace of a
product of copies of the discrete natural numbers. The coordinates of this
embedding are all continuous natural-valued functions.
-/

namespace OMA.S_arxiv_2408_01461

open Topology

theorem main : ∀ (X : Type) [TopologicalSpace X] [T1Space X] [LindelofSpace X],
    TopologicalSpace.IsTopologicalBasis {U : Set X | IsClopen U} →
    IsClosedEmbedding (fun (x : X) (f : C(X, ℕ)) => f x) := by
  sorry

end OMA.S_arxiv_2408_01461
