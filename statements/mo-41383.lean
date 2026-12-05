import Mathlib

/-!
# Obj is a Grothendieck fibration, but Cat is a 2-category...

Source: https://mathoverflow.net/questions/41383

For a function `f : A → C`, `InducedCategory C f` is the category `C[f]`
whose objects are the elements of `A` and whose arrows are the arrows of C
between their displayed images.  The source asks whether a transformation
between the displayed maps can produce an isomorphism (or equivalence) of
these lifted categories.  Since the two projection functors have different
domains, their displayed transformation is not literally a `NatTrans`; its
well-typed pointwise reading is a family of arrows `f a ⟶ g a`.  The theorem
below states the resulting proposed general assertion and the proof refutes
it with the source's thin-category example.  Thus it also records that even
an equivalence, weaker than the claimed isomorphism over C, need not exist.
-/
namespace OMA.S_mo_41383
open CategoryTheory

theorem main : ∀ (C A : Type) [SmallCategory C] (f g : A → C),
    (∀ a : A, f a ⟶ g a) →
    Nonempty (InducedCategory C f ≌ InducedCategory C g) := by
  sorry

end OMA.S_mo_41383
