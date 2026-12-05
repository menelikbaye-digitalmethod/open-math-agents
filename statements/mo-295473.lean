import Mathlib

/-! # Algebraization of open formal subschemes
https://mathoverflow.net/questions/295473

We model opens of the adic completion by opens of its closed fiber `X₀`:
the underlying space of the completion is that of `X₀`, and an open formal
subscheme has the restricted structure sheaf. Completing an open of `X`
corresponds, in this representation, to pulling its open back to `X₀`.
The bound on every other lift records the open-complement construction.
-/

open AlgebraicGeometry CategoryTheory

namespace OMA.S_mo_295473

theorem main :
    ∀ {X X₀ : Scheme} (i : X₀ ⟶ X) [IsClosedImmersion i] (V : X₀.Opens),
      ∃ U : X.Opens,
        i ⁻¹ᵁ U = V ∧
        (U : Set X) = (i '' ((V : Set X₀)ᶜ))ᶜ ∧
        ∀ W : X.Opens, i ⁻¹ᵁ W = V → W ≤ U := by sorry

end OMA.S_mo_295473
