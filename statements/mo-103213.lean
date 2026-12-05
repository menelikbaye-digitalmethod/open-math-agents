import Mathlib

/-!
# When do sheaves which are constant along the fibers come from the base?

Source: https://mathoverflow.net/questions/103213
-- Credit: @max-otc

Claim (the asker's conjecture): let `f : X → Y` be an open, surjective continuous map between
topological spaces with path-connected fibers. If a sheaf `F` on `X` is constant on every
fiber of `f`, then `F` comes from the base, i.e. `F ≅ f^* G` for a sheaf `G` on `Y`.

Conventions: sheaves of sets are modelled as étale spaces, i.e. local homeomorphisms
`π : E → X`. `F` is constant on the fiber over `y` iff the pullback of `E` to the fiber
`f ⁻¹' {y}` is a trivial covering `S × fiber` with `S` discrete (homeomorphism over `X`).
`F` comes from the base iff there is an étale space `p : G → Y` with `E ≅ X ×_Y G` over `X`
(the étale space of `f^* G` is the fiber product `X ×_Y G`).
-/

namespace OMA.S_mo_103213

theorem main :
    ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y),
      Continuous f → IsOpenMap f → Function.Surjective f →
      (∀ y : Y, IsPathConnected (f ⁻¹' {y})) →
      ∀ (E : Type) [TopologicalSpace E] (π : E → X), IsLocalHomeomorph π →
        (∀ y : Y, ∃ (S : Type) (t : TopologicalSpace S) (_ : @DiscreteTopology S t),
          ∃ φ : {e : E // f (π e) = y} ≃ₜ (S × {x : X // f x = y}),
            ∀ e, ((φ e).2 : X) = π e.1) →
        ∃ (G : Type) (_ : TopologicalSpace G) (p : G → Y), IsLocalHomeomorph p ∧
          ∃ ψ : E ≃ₜ {z : X × G // f z.1 = p z.2}, ∀ e, (ψ e).1.1 = π e := by
  sorry

end OMA.S_mo_103213
