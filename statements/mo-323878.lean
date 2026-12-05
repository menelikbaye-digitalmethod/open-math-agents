import Mathlib

/-! # Projection of rational normal scroll
https://mathoverflow.net/questions/323878
-/

namespace OMA.S_mo_323878

/-- A line in projective space is represented by a two-dimensional vector
subspace. A projective cone is represented by the union of the subspaces
representing its generating lines, with a common one-dimensional vertex.
Projection from a point is induced by the quotient by its one-dimensional
subspace. These assertions apply to the generating lines of a cone and to
all lines (in particular every ruling) of a rational normal scroll. -/
theorem main :
    ∀ (k V : Type*) [Field k] [AddCommGroup V] [Module k V]
      (C : Submodule k V), Module.finrank k C = 1 →
      (∀ L : Submodule k V, Module.finrank k L = 2 → Disjoint L C →
        Module.finrank k (L.map C.mkQ) = 2 ∧ Function.Injective (fun x : L => C.mkQ x)) ∧
      (∀ (A : Submodule k V) (G : Set (Submodule k V)),
        Module.finrank k A = 1 → G.Nonempty →
        (∀ L ∈ G, Module.finrank k L = 2 ∧ A ≤ L ∧ Disjoint L C) →
        Module.finrank k (A.map C.mkQ) = 1 ∧
        (∀ L ∈ G, Module.finrank k (L.map C.mkQ) = 2 ∧ A.map C.mkQ ≤ L.map C.mkQ) ∧
        C.mkQ '' (⋃ L ∈ G, (L : Set V)) =
          ⋃ L ∈ G, (L.map C.mkQ : Set (V ⧸ C))) := by sorry

end OMA.S_mo_323878
