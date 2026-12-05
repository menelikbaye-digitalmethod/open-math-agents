import OMAStatements.S_mo_280343

open CategoryTheory AlgebraicGeometry

namespace OMA.P_mo_280343

universe u

/-- Presheaf inverse image followed by sheafification is left adjoint to forgetting
followed by presheaf direct image. -/
noncomputable def adjL {S' S : Scheme.{u}} (f : S' ⟶ S) :
    ((Functor.whiskeringLeft _ _ (Type (u + 1))).obj (Over.map f).op ⋙
        presheafToSheaf (Scheme.fppfTopology.over S') (Type (u + 1))) ⊣
      (sheafToPresheaf (Scheme.fppfTopology.over S') (Type (u + 1)) ⋙
        (Functor.whiskeringLeft _ _ (Type (u + 1))).obj (Over.pullback f).op) :=
  ((Over.mapPullbackAdj f).op.whiskerLeft (Type (u + 1))).comp (sheafificationAdjunction _ _)

/-- Sheafification followed by sheaf inverse image is left adjoint to the same functor. -/
noncomputable def adjR {S' S : Scheme.{u}} (f : S' ⟶ S) :
    (presheafToSheaf (Scheme.fppfTopology.over S) (Type (u + 1)) ⋙
        Scheme.fppfTopology.overMapPullback (Type (u + 1)) f) ⊣
      (sheafToPresheaf (Scheme.fppfTopology.over S') (Type (u + 1)) ⋙
        (Functor.whiskeringLeft _ _ (Type (u + 1))).obj (Over.pullback f).op) :=
  ((sheafificationAdjunction _ _).comp
    ((Over.mapPullbackAdj f).sheafPushforwardContinuous (E := Type (u + 1)) _ _)).ofNatIsoRight
    (Functor.sheafPushforwardContinuousCompSheafToPresheafIso _ _ _ _)

end OMA.P_mo_280343

theorem OMA.solution : type_of% @OMA.S_mo_280343.main := by
  intro S' S f F
  exact ⟨(Adjunction.leftAdjointUniq (OMA.P_mo_280343.adjL f)
    (OMA.P_mo_280343.adjR f)).app F⟩
