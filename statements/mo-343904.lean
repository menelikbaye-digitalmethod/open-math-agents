import Mathlib

open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial Opposite

namespace OMA.S_mo_343904

noncomputable def holimWeight (J : Type) [SmallCategory J]
    (m : SimplexCategory) : J ⥤ SSet.{0} :=
  Over.mapFunctor J ⋙ nerveFunctor ⋙ tensorRight (SSet.stdSimplex.obj m)

noncomputable def holimWeightMap {J : Type} [SmallCategory J]
    {m n : SimplexCategory} (f : m ⟶ n) :
    holimWeight J m ⟶ holimWeight J n where
  app j := nerve (Over j) ◁ SSet.stdSimplex.map f
  naturality _ _ _ := by
    apply NatTrans.ext
    funext k
    apply ConcreteCategory.hom_ext
    rintro ⟨a, b⟩
    rfl

noncomputable def holim {J : Type} [SmallCategory J]
    (X : J ⥤ SSet.{0}) : SSet.{0} where
  obj m := holimWeight J m.unop ⟶ X
  map f := TypeCat.ofHom fun α => holimWeightMap f.unop ≫ α
  map_id _ := by
    apply ConcreteCategory.hom_ext
    intro α
    change holimWeightMap (𝟙 _) ≫ α = α
    rw [← Category.id_comp α]
    congr 1
    apply NatTrans.ext
    funext j
    apply NatTrans.ext
    funext k
    apply ConcreteCategory.hom_ext
    rintro ⟨a, b⟩
    change (a, SSet.stdSimplex.map (𝟙 _) |>.app k b) = (a, b)
    congr 1
    exact SSet.stdSimplex.objEquiv.injective (by ext i; rfl)
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro α
    change holimWeightMap (f ≫ g).unop ≫ α = holimWeightMap g.unop ≫ holimWeightMap f.unop ≫ α
    rw [← Category.assoc]
    congr 1

noncomputable def holimProj₀ {J : Type} [SmallCategory J]
    (X : J ⥤ SSet.{0}) (j : J) (α : (holim X) _⦋0⦌) : (X.obj j) _⦋0⦌ :=
  ((α.app j).app (op ⦋0⦌))
    ⟨nerveEquiv.symm (Over.mk (𝟙 j)), SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)⟩

noncomputable def holimPiZeroCone {J : Type} [SmallCategory J]
    (X : J ⥤ SSet.{0}) : Cone (X ⋙ SSet.π₀Functor) where
  pt := SSet.π₀ (holim X)
  π :=
    { app := fun j => TypeCat.ofHom
        (SSet.π₀.lift (fun α => SSet.π₀.mk (holimProj₀ X j α))
          (fun α₀ α₁ e => by
            let αe : holimWeight J ⦋1⦌ ⟶ X := e.edge
            let pt : (nerve (Over j)) _⦋1⦌ :=
              (nerve (Over j)).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
                (nerveEquiv.symm (Over.mk (𝟙 j)))
            let edge1 : (X.obj j) _⦋1⦌ :=
              ((αe.app j).app (op ⦋1⦌)) ⟨pt, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)⟩
            refine SSet.π₀.sound (SSet.Edge.mk edge1 ?_ ?_)
            · have h1 := NatTrans.naturality_apply (αe.app j)
                (SimplexCategory.δ (n := 0) 1).op ⟨pt, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)⟩
              have hsrc : (holim X).δ 1 e.edge = α₀ := e.src_eq
              rw [← hsrc]
              change (X.obj j).map (SimplexCategory.δ (n := 0) 1).op
                (((αe.app j).app (op ⦋1⦌)) ⟨pt, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)⟩) =
                holimProj₀ X j ((holim X).δ 1 e.edge)
              rw [← h1]
              congr 1
            · have h0 := NatTrans.naturality_apply (αe.app j)
                (SimplexCategory.δ (n := 0) 0).op ⟨pt, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)⟩
              have htgt : (holim X).δ 0 e.edge = α₁ := e.tgt_eq
              rw [← htgt]
              change (X.obj j).map (SimplexCategory.δ (n := 0) 0).op
                (((αe.app j).app (op ⦋1⦌)) ⟨pt, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)⟩) =
                holimProj₀ X j ((holim X).δ 0 e.edge)
              rw [← h0]
              congr 1))
      naturality := fun j₁ j₂ g => by
        apply ConcreteCategory.hom_ext
        intro x
        induction x using SSet.π₀.rec with
        | mk α =>
          dsimp
          let α₀ : holimWeight J ⦋0⦌ ⟶ X := α
          let p1 : (nerve (Over j₂)) _⦋1⦌ :=
            ComposableArrows.mk₁ (Over.homMk (U := Over.mk g) (V := Over.mk (𝟙 j₂)) g)
          symm
          refine SSet.π₀.sound (SSet.Edge.mk
            (((α₀.app j₂).app (op ⦋1⦌))
              ⟨p1, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)⟩) ?_ ?_)
          · have hnat := NatTrans.naturality_apply (α₀.app j₂) (SimplexCategory.δ (n := 0) 1).op
              ⟨p1, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)⟩
            have hα : (X.map g).app (op ⦋0⦌) ((α₀.app j₁).app (op ⦋0⦌)
                ⟨nerveEquiv.symm (Over.mk (𝟙 j₁)), SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)⟩) =
              (α₀.app j₂).app (op ⦋0⦌) (((holimWeight J ⦋0⦌).map g).app (op ⦋0⦌)
                ⟨nerveEquiv.symm (Over.mk (𝟙 j₁)), SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)⟩) :=
              ConcreteCategory.congr_hom (NatTrans.congr_app (α₀.naturality g).symm (op ⦋0⦌))
                ⟨nerveEquiv.symm (Over.mk (𝟙 j₁)), SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)⟩
            change (X.obj j₂).map (SimplexCategory.δ (n := 0) 1).op
              (((α₀.app j₂).app (op ⦋1⦌))
                ⟨p1, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)⟩) =
              (X.map g).app (op ⦋0⦌) (holimProj₀ X j₁ α₀)
            rw [← hnat]
            dsimp [holimProj₀]
            rw [hα]
            congr 1
            apply Prod.ext
            · apply ComposableArrows.ext₀
              change (Over.mk g : Over j₂) = Over.mk (𝟙 j₁ ≫ g)
              rw [Category.id_comp]
            · exact SSet.stdSimplex.objEquiv.injective (by ext i; fin_cases i; rfl)
          · have hnat := NatTrans.naturality_apply (α₀.app j₂) (SimplexCategory.δ (n := 0) 0).op
              ⟨p1, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)⟩
            change (X.obj j₂).map (SimplexCategory.δ (n := 0) 0).op
              (((α₀.app j₂).app (op ⦋1⦌))
                ⟨p1, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)⟩) =
              holimProj₀ X j₂ α₀
            rw [← hnat]
            dsimp [holimProj₀, α₀]
            congr 1
            apply Prod.ext
            · apply ComposableArrows.ext₀
              rfl
            · exact SSet.stdSimplex.objEquiv.injective (by ext i; fin_cases i; rfl) }

noncomputable def holimPiZeroComparison {J : Type} [SmallCategory J]
    (X : J ⥤ SSet.{0}) :
    SSet.π₀ (holim X) ⟶ limit (X ⋙ SSet.π₀Functor) := by
  exact limit.lift (X ⋙ SSet.π₀Functor) (holimPiZeroCone X)

theorem main :
    ∀ (J : Type) [SmallCategory J] (X : J ⥤ SSet.{0}),
      (∀ (j : J), SSet.KanComplex (X.obj j)) →
      Function.Bijective (holimPiZeroComparison X) := by
  sorry

end OMA.S_mo_343904
