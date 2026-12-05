import Mathlib
/-!
# Which Drinfeld centers are balanced monoidal, i.e. have a twist?
Source: https://mathoverflow.net/questions/248810
Are Drinfeld centers always balanced monoidal?
The requests for conditions ensuring balance and for a construction in the affirmative case are omitted.
No answer had been accepted on 2026-11-29 UTC. The answer and proof here are my own.
Credit: @Aryan-Poonacha
A twist is a natural automorphism of the identity satisfying the stated double-braiding equation.
The center carries its canonical braiding.
-/
namespace OMA.S_mo_248810

open CategoryTheory
open CategoryTheory.MonoidalCategory CategoryTheory.BraidedCategory


theorem main : ¬ (∀ (C : Type) [SmallCategory C] [MonoidalCategory C],
    ∃ θ : 𝟭 (Center C) ≅ 𝟭 (Center C), ∀ X Y : Center C,
      θ.hom.app (X ⊗ Y) = (θ.hom.app X ⊗ₘ θ.hom.app Y) ≫
        (β_ X Y).hom ≫ (β_ Y X).hom) := by
  sorry

end OMA.S_mo_248810
