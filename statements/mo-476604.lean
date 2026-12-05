import Mathlib

namespace OMA.S_mo_476604

/-- MO 476604. A continuous map between trivial coverings of U over the identity
of U need not itself be a covering map. Empty fibers are allowed. -/
theorem main :
    ¬ ∀ (U I J : Type) [TopologicalSpace U] [TopologicalSpace I] [TopologicalSpace J]
      [DiscreteTopology I] [DiscreteTopology J] (f : U × I → U × J),
      Continuous f → (∀ p, (f p).1 = p.1) → IsCoveringMap f := by sorry

end OMA.S_mo_476604
