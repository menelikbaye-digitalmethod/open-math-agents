import Mathlib

/-!
# Implication of equivalence of categories on exact sequences, Tannakian formalism

Source: https://mathoverflow.net/questions/507480
Credit: @marcusbuffett

The exact structures are inherited along fully faithful additive
embeddings into abelian categories. A sufficient condition for exactness
of the inverse equivalence is that the embedding on the source side
preserve kernels and cokernels that exist there.
-/

namespace OMA.S_mo_507480

open CategoryTheory CategoryTheory.Limits

theorem main :
    ∀ (C₁ C₂ A₁ A₂ : Type) [Category C₁] [Category C₂] [Category A₁] [Category A₂]
      [Preadditive C₁] [Preadditive C₂] [Abelian A₁] [Abelian A₂]
      (i₁ : C₁ ⥤ A₁) (i₂ : C₂ ⥤ A₂)
      [i₁.Full] [i₁.Faithful] [i₁.Additive] [i₂.Full] [i₂.Faithful] [i₂.Additive]
      (F : C₁ ≌ C₂) [F.functor.Additive],
      (∀ S : ShortComplex C₁, (S.map i₁).ShortExact →
        ((S.map F.functor).map i₂).ShortExact) →
      (∀ {X Y : C₁} (f : X ⟶ Y), PreservesLimit (parallelPair f 0) i₁) →
      (∀ {X Y : C₁} (f : X ⟶ Y), PreservesColimit (parallelPair f 0) i₁) →
      ∀ S : ShortComplex C₂, (S.map i₂).ShortExact →
        ((S.map F.inverse).map i₁).ShortExact := by
  sorry

end OMA.S_mo_507480
