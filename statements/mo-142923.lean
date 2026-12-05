import Mathlib

/-!
# Is the canonical map from the coimage a monomorphism?

Source: https://mathoverflow.net/questions/142923
Credit: @thomasfredrickson

The question: in a complete, cocomplete and well-powered category with a zero object, consider
the canonical factorization `f = k ∘ coim(f)` of a morphism `f`, where (as the asker clarifies in
the comments) `coim(f)` is `coker(ker f)` and `k` is obtained from the universal property of the
cokernel. Is `k` always a monomorphism?

Formalization notes:
* `main` is the claim asked about: `k` is a monomorphism for every morphism `f`.
* Categories are locally small: objects in `Type 1`, morphisms in `Type 0`. "Complete" and
  "cocomplete" are `HasLimits C` and `HasColimits C` (all small limits and colimits);
  "well-powered" is `WellPowered.{0} C` (every object has a small set of subobjects).
* "With zero object" is `HasZeroObject C`. Zero morphisms (`HasZeroMorphisms C`, needed to speak of
  kernels and cokernels) are then unique, since `HasZeroMorphisms C` is a subsingleton.
* `Abelian.coimage f` is Mathlib's `cokernel (kernel.ι f)`, `Abelian.coimage.π f` its projection,
  and `Abelian.factorThruCoimage f` is the map `k`, with `coimage.π f ≫ factorThruCoimage f = f`.
-/

namespace OMA.S_mo_142923

open CategoryTheory CategoryTheory.Limits

theorem main :
    ∀ (C : Type 1) [Category.{0} C] [HasLimits C] [HasColimits C] [WellPowered.{0} C]
      [HasZeroObject C] [HasZeroMorphisms C] {X Y : C} (f : X ⟶ Y),
      Mono (Abelian.factorThruCoimage f) := by
  sorry

end OMA.S_mo_142923
