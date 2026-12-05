import Mathlib

namespace OMA.S_mo_334427

open CategoryTheory
open CategoryTheory.Limits

universe u

/-- For any functor `F : C ⥤ ModuleCat.{u} k`, each `F.obj X` carries a canonical left
`End F`-module structure where a natural endomorphism `η : F ⟶ F` acts by `η.app X`. -/
abbrev endModule {k : Type u} [Field k]
    {C : Type (u + 1)} [Category.{u} C]
    (F : C ⥤ ModuleCat.{u} k) (X : C) : Module (End F) (F.obj X) where
  smul η v := η.app X v
  one_smul v := by
    change (NatTrans.app (𝟙 F) X) v = v
    simp
  mul_smul η θ v := by
    change (NatTrans.app (θ ≫ η) X) v = η.app X (θ.app X v)
    simp
  smul_zero η := map_zero (η.app X).hom
  smul_add η v w := map_add (η.app X).hom v w
  add_smul η θ v := by
    change (η.app X + θ.app X) v = η.app X v + θ.app X v
    rfl
  zero_smul v := by
    change (0 : F.obj X ⟶ F.obj X) v = 0
    rfl

/-- The canonical comparison functor `C ⥤ ModuleCat.{u} (End F)` sending `X` to `F.obj X`
equipped with its canonical left `End F`-module action and `f : X ⟶ Y` to `F.map f`. -/
def comparisonFunctor {k : Type u} [Field k]
    {C : Type (u + 1)} [Category.{u} C]
    (F : C ⥤ ModuleCat.{u} k) : C ⥤ ModuleCat.{u} (End F) where
  obj X :=
    letI : Module (End F) (F.obj X) := endModule F X
    ModuleCat.of (End F) (F.obj X)
  map {X Y} f :=
    letI : Module (End F) (F.obj X) := endModule F X
    letI : Module (End F) (F.obj Y) := endModule F Y
    ModuleCat.ofHom
      { toFun := fun v => F.map f v
        map_add' := fun v w => map_add (F.map f).hom v w
        map_smul' := fun η v => by
          change F.map f (η.app X v) = η.app Y (F.map f v)
          have hnat := η.naturality f
          exact (congrArg (fun (g : F.obj X ⟶ F.obj Y) => g v) hnat).symm }
  map_id X := by
    ext v
    change F.map (𝟙 X) v = v
    simp
  map_comp {X Y Z} f g := by
    ext v
    change F.map (f ≫ g) v = F.map g (F.map f v)
    simp

/-- Converse to Tannaka duality for rings (MathOverflow 334427):
Let `k` be a field, `C` a locally `u`-small `k`-linear category, and
`F : C ⥤ ModuleCat.{u} k` a `k`-linear functor. Then `End F` is `u`-small and the
canonical comparison functor `comparisonFunctor F : C ⥤ ModuleCat.{u} (End F)` is an
equivalence of categories if and only if `C` has `u`-small coproducts and cokernels,
`F` admits a left adjoint, `F` preserves `u`-small coproducts and cokernels, and `F`
reflects isomorphisms. -/
theorem main :
    ∀ {k : Type u} [Field k]
      {C : Type (u + 1)} [Category.{u} C] [Preadditive C] [Linear k C]
      (F : C ⥤ ModuleCat.{u} k) [F.Additive] [F.Linear k],
      (Small.{u} (End F) ∧ (comparisonFunctor F).IsEquivalence) ↔
        (HasCoproducts.{u} C ∧
          HasCokernels C ∧
          F.IsRightAdjoint ∧
          (∀ (J : Type u), PreservesColimitsOfShape (Discrete J) F) ∧
          (∀ {X Y : C} (f : X ⟶ Y), PreservesColimit (parallelPair f 0) F) ∧
          F.ReflectsIsomorphisms) := by
  sorry

end OMA.S_mo_334427
