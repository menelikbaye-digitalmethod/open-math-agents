import Mathlib
/-! # A further example of the phenomenon
Source: https://mathoverflow.net/questions/332597

In the discrete model structure on sets, all maps are fibrations and
cofibrations, all objects are cofibrant, and weak equivalences are bijections.
The following gives the sum/square adjunction by natural hom-set equivalences,
shows preservation of weak equivalences (the remaining preservation conditions
are automatic for all maps), and rules out any right adjoint to square by the
necessary natural hom-set equivalences. Thus square is right Quillen and has
the requested additional preservation property, but is not a left adjoint.
-/
namespace OMA.S_mo_332597
 def squareMap {X Y : Type} (f : X → Y) : X × X → Y × Y := fun p => (f p.1, f p.2)
 theorem main :
 (∃ e : ∀ X Y : Type, (Sum X X → Y) ≃ (X → Y × Y),
   (∀ (X Y Z : Type) (f : X → Y) (g : Sum Y Y → Z),
      e X Z (g ∘ Sum.map f f) = (e Y Z g) ∘ f) ∧
   (∀ (X Y Z : Type) (f : Y → Z) (g : Sum X X → Y),
      e X Z (f ∘ g) = squareMap f ∘ (e X Y g))) ∧
 (∀ (X Y : Type) (f : X → Y), Function.Bijective f → Function.Bijective (squareMap f)) ∧
 ¬ (∃ R : Type → Type, ∃ e : ∀ X Y : Type, (X × X → Y) ≃ (X → R Y),
   ∀ (X Y Z : Type) (f : X → Y) (g : Y × Y → Z),
     e X Z (g ∘ squareMap f) = (e Y Z g) ∘ f) := by sorry
end OMA.S_mo_332597
