import OMAStatements.S_mo_483716

open CategoryTheory CategoryTheory.Abelian CategoryTheory.CartesianMonoidalCategory
open CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules hiding pullback
open scoped CategoryTheory.MonObj

namespace OMA.S_mo_483716

lemma equivariant_atPoint {G : ComplexGroup} {X : ComplexScheme}
    {a : AlgebraicAction G X} {E F : X.left.Modules}
    {linE : Linearization a E} {linF : Linearization a F} {f : E ⟶ F}
    (hf : Equivariant linE linF f) (g : Point G.X) :
    (Scheme.Modules.pullback (translationOfScheme a g).hom).map f ≫ (linF.atPoint g).inv =
      (linE.atPoint g).inv ≫ f := by
  have h := hf X (toUnit X ≫ g) (𝟙 X)
  have square : (linE.atPoint g).hom ≫ (Scheme.Modules.pullback (translationOfScheme a g).hom).map f =
      f ≫ (linF.atPoint g).hom := by
    change ((pullbackId X.left).inv.app E ≫ (linearizationAt linE.iso (toUnit X ≫ g) (𝟙 X)).hom) ≫
      (preimage (a.translate (toUnit X ≫ g) (𝟙 X))).map f =
        f ≫ (pullbackId X.left).inv.app F ≫ (linearizationAt linF.iso (toUnit X ≫ g) (𝟙 X)).hom
    have natural := (pullbackId X.left).inv.naturality f
    change f ≫ (pullbackId X.left).inv.app F =
      (pullbackId X.left).inv.app E ≫ (preimage (𝟙 X)).map f at natural
    rw [Category.assoc, h, ← Category.assoc, ← natural, Category.assoc]
  apply (cancel_mono (linF.atPoint g).hom).1
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, ← square,
    ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

/- Naturality for the arrows induced by bundle maps and by the extension class. -/

section

variable {C : Type*} [Category C] [Abelian C] [HasExt C]

lemma cohomAction_arrow {A M N : C} (F : C ⥤ C) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (source : A ⟶ F.obj A) (coeffM : F.obj M ⟶ M) (coeffN : F.obj N ⟶ N)
    (f : M ⟶ N) (hf : F.map f ≫ coeffN = coeffM ≫ f)
    {n : ℕ} (x : Ext A M n) :
    cohomAction F source coeffN (x.comp (Ext.mk₀ f) (add_zero n)) =
      (cohomAction F source coeffM x).comp (Ext.mk₀ f) (add_zero n) := by
  simp only [cohomAction, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.comp_assoc_of_second_deg_zero, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, hf]

lemma cohomAction_δ {A : C} (F : C ⥤ C) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (source : A ⟶ F.obj A) {S : ShortComplex C} (hS : S.ShortExact)
    (φ : S.map F ⟶ S) {n : ℕ} (x : Ext A S.X₃ n) :
    cohomAction F source φ.τ₁ (x.comp hS.extClass rfl) =
      (cohomAction F source φ.τ₃ x).comp hS.extClass rfl := by
  simp only [cohomAction, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass,
    Ext.comp_assoc_of_third_deg_zero]
  let s := Ext.mk₀ source
  let y : Ext (F.obj A) (S.map F).X₃ n := x.mapExactFunctor F
  let e := (hS.map_of_exact F).extClass
  let f₁ := Ext.mk₀ φ.τ₁
  let f₃ := Ext.mk₀ φ.τ₃
  let a := hS.extClass
  have comm : e.comp f₁ (add_zero 1) = f₃.comp a (zero_add 1) :=
    (hS.map_of_exact F).extClass_naturality hS φ
  change s.comp ((y.comp e rfl).comp f₁ (add_zero (n + 1))) (zero_add (n + 1)) =
    (s.comp (y.comp f₃ (add_zero n)) (zero_add n)).comp a rfl
  calc
    _ = s.comp (y.comp (e.comp f₁ (add_zero 1)) rfl) (zero_add (n + 1)) :=
      congrArg (fun z => s.comp z (zero_add (n + 1)))
        (Ext.comp_assoc_of_third_deg_zero y e f₁ rfl)
    _ = s.comp (y.comp (f₃.comp a (zero_add 1)) rfl) (zero_add (n + 1)) := by rw [comm]
    _ = _ := by
      symm
      exact (Ext.comp_assoc s (y.comp f₃ (add_zero n)) a (zero_add n) rfl (by omega)).trans
        (congrArg (fun z => s.comp z (zero_add (n + 1)))
          (Ext.comp_assoc_of_second_deg_zero y f₃ a rfl))

end

end OMA.S_mo_483716

open OMA.S_mo_483716

theorem OMA.solution : type_of% @OMA.S_mo_483716.main := by
  intro Z S hS _ _ _ lin₁ lin₂ lin₃ hf hg g
  let := HasExt.standard Z.X.left.Modules
  let t := translationOfScheme Z.action g⁻¹
  let F := Scheme.Modules.pullback t.hom
  let _ : F.IsEquivalence := modulePullbackEquivalence t
  let source := pullbackStructureModule t
  let τ₁ := (lin₁.atPoint g⁻¹).inv
  let τ₂ := (lin₂.atPoint g⁻¹).inv
  let τ₃ := (lin₃.atPoint g⁻¹).inv
  have h₁₂ : F.map S.f ≫ τ₂ = τ₁ ≫ S.f := equivariant_atPoint hf g⁻¹
  have h₂₃ : F.map S.g ≫ τ₃ = τ₂ ≫ S.g := equivariant_atPoint hg g⁻¹
  let φ : S.map F ⟶ S := ⟨τ₁, τ₂, τ₃, h₁₂.symm, h₂₃.symm⟩
  constructor
  · change cohomAction F source τ₁ 0 = 0
    simp [cohomAction]
  intro n
  refine ⟨?_, ?_, ?_⟩
  · intro x
    exact (cohomAction_arrow F source τ₁ τ₂ S.f h₁₂ x).symm
  · intro x
    exact (cohomAction_arrow F source τ₂ τ₃ S.g h₂₃ x).symm
  · intro x
    exact (cohomAction_δ F source hS φ x).symm
