import Mathlib

/-!
# Proof that the category of presheaves on a category $C$ is equivalent to the category of presheaves on its Karoubi envelope

Source: https://mathoverflow.net/questions/148836
Credit: @thomasfredrickson

Known result: this is Theorem 1(4) of F. Borceux and D. Dejean, Cauchy completion in category
theory, Cahiers Topologie Géom. Différentielle Catég. 27 (1986) 133-146, which the poster quotes
and asks to see proved. This file formalizes that claim; it is not a new result.

The poster's claim: for a category `C`, let `PSh(C) = [Cᵒᵖ, Set]` and let the Karoubi envelope
`C̄` be the full subcategory of `PSh(C)` on the presheaves that are retracts of representable
presheaves `C(-, c)` (images of objects of `C` under the Yoneda embedding). Then `PSh(C̄)` is
equivalent to `PSh(C)`.

Formalization notes.
* `C` is a small category (`SmallCategory C`, objects and morphisms in `Type u`), as in
  Borceux–Dejean, so that `PSh(C)` is the functor category `Cᵒᵖ ⥤ Type u` and `Set` is `Type u`.
* `KaroubiEnvelope C` is exactly the poster's definition: the full subcategory of `Cᵒᵖ ⥤ Type u`
  on the presheaves `P` admitting a retraction `P → yoneda.obj c → P` (Mathlib's `Retract`,
  that is, maps `i`, `r` with `i ≫ r = 𝟙 P`) for some object `c : C`. Its morphisms are all
  natural transformations, so it is again a category with morphisms in `Type u`.
* `PSh(C̄)` is `(KaroubiEnvelope C)ᵒᵖ ⥤ Type u`; the claim is that it is equivalent
  (`≌`, an equivalence of categories) to `Cᵒᵖ ⥤ Type u`.
-/

namespace OMA.S_mo_148836

open CategoryTheory

universe u

/-- The poster's Karoubi envelope of `C`: the full subcategory of the presheaf category
`Cᵒᵖ ⥤ Type u` on the presheaves that are retracts of representable presheaves. -/
abbrev KaroubiEnvelope (C : Type u) [SmallCategory C] : Type (u + 1) :=
  ObjectProperty.FullSubcategory
    (fun P : Cᵒᵖ ⥤ Type u => ∃ c : C, Nonempty (Retract P (yoneda.obj c)))

theorem main : ∀ (C : Type u) [SmallCategory C],
    Nonempty (((KaroubiEnvelope C)ᵒᵖ ⥤ Type u) ≌ (Cᵒᵖ ⥤ Type u)) := by
  sorry

end OMA.S_mo_148836
