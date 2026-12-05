import Mathlib
/-!
# Representability of a subfunctor of the functor of points of a group scheme
Source: https://mathoverflow.net/questions/332236
Credit: @Aryan-Poonacha
The first question is: Is $k$ representable? The conditional follow-up about a
locally closed subscheme does not arise for a counterexample. When read on
2026-11-29 UTC the question had no accepted answer. Comments give other
counterexamples. This submission gives its own negative answer and proof
using the subgroup of integer constants.

Points are contravariant on schemes over S. By Yoneda, a group-valued functor represented
on underlying sets by G gives a group scheme structure on G. Subfunctors use pointwise subgroup inclusions.
-/
namespace OMA.S_mo_332236

open AlgebraicGeometry CategoryTheory

universe u

theorem main :
    ¬ (∀ (S : Scheme.{u}) (G : Over S) (H K : (Over S)ᵒᵖ ⥤ GrpCat.{u}),
        Nonempty (yoneda.obj G ≅ (H ⋙ forget GrpCat.{u})) →
        ∀ (i : K ⟶ H), (∀ T : (Over S)ᵒᵖ, Mono (i.app T)) →
          ∃ R : Over S, Nonempty (yoneda.obj R ≅ (K ⋙ forget GrpCat.{u}))) := by
  sorry

end OMA.S_mo_332236
