import Mathlib

/-!
# Naturality of the associated sheaf

Source: https://mathoverflow.net/questions/51467
Credit: @marcusbuffett

Changing coefficient categories commutes with sheafification if the
coefficient functor preserves limits and filtered colimits. The natural
isomorphism is compatible with the maps into the associated sheaves.
A corresponding change-of-site criterion is continuity and
cocontinuity, with pointwise right Kan extensions in the coefficient
category. In that case the comparison follows from the uniqueness of
the left adjoint to the common right adjoint. For arbitrary
sheafification adjunctions, once the coefficient functor sends
sheaves to sheaves, the canonical comparison is invertible exactly
when the functor preserves the maps inverted by sheafification.
-/

namespace OMA.S_mo_51467

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor Opposite

theorem main :
  (∀ (C D E : Type) [Category C] [Category D] [Category E]
      (J : GrothendieckTopology C) (F : D ⥤ E)
      [HasLimits D] [HasLimits E] [HasColimits D] [HasColimits E]
      [PreservesLimits F] [PreservesFilteredColimits F] (P : Cᵒᵖ ⥤ D),
      Presheaf.IsSheaf J (J.sheafify (P ⋙ F)) →
      ∃ e : J.sheafify (P ⋙ F) ≅ J.sheafify P ⋙ F,
        J.toSheafify (P ⋙ F) ≫ e.hom = whiskerRight (J.toSheafify P) F) ∧
  (∀ (C D A : Type) [Category C] [Category D] [Category A]
      (J : GrothendieckTopology C) (K : GrothendieckTopology D) (G : C ⥤ D)
      [G.IsContinuous J K] [G.IsCocontinuous J K]
      [∀ P : Cᵒᵖ ⥤ A, G.op.HasPointwiseRightKanExtension P]
      [HasWeakSheafify J A] [HasWeakSheafify K A],
      Nonempty ((whiskeringLeft _ _ A).obj G.op ⋙ presheafToSheaf J A ≅
        presheafToSheaf K A ⋙ G.sheafPushforwardContinuous A J K)) ∧
  (∀ (C D E : Type) [Category C] [Category D] [Category E]
      (J : GrothendieckTopology C) (F : D ⥤ E) [J.HasSheafCompose F]
      [HasWeakSheafify J D] [HasWeakSheafify J E],
      J.PreservesSheafification F ↔ IsIso
        (sheafComposeNatTrans J F (sheafificationAdjunction J D) (sheafificationAdjunction J E))) := by
  sorry

end OMA.S_mo_51467
