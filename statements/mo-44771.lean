import Mathlib

/-!
Source: https://mathoverflow.net/questions/44771
Credit: @joaonevess

The question asks:
> Given a module A and submodules M, N we may consider the intersection and sum of M and N.
> In an abelian category, given two monics f:M->A and g:N->A, we can form the intersection
> by taking the pullback of f,g, and the pullback object is a subobject of M,N because
> pullbacks of monics are monics. The best way I can think of taking the sum M+N is to
> factor f,g through the coproduct of M,N, then take the image of this arrow, but this
> does not use the fact that f,g are monic (unlike for intersection). Is there any
> better way of expressing M+N?

The thread's answer takes the pushout of the two pullback projections. Here the intersection
is the chosen pullback of the monomorphisms, and the sum is the categorical image of the
map induced by f and g from the coproduct. The binary biproduct supplies that coproduct.
The two coproduct inclusions followed by the map to the image are the canonical maps into
the sum. The conclusion gives the pushout universal property for those very maps.
-/

namespace OMA.S_mo_44771

open CategoryTheory CategoryTheory.Limits

universe v u

theorem main : ∀ {C : Type u} [Category.{v} C] [Abelian C]
    {M N A : C} (f : M ⟶ A) (g : N ⟶ A) [Mono f] [Mono g],
    IsPushout (pullback.fst f g) (pullback.snd f g)
      (biprod.inl ≫ factorThruImage (biprod.desc f g))
      (biprod.inr ≫ factorThruImage (biprod.desc f g)) := by sorry

end OMA.S_mo_44771
