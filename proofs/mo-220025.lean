import OMAStatements.S_mo_220025

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace OMA.P_mo_220025

open OMA.S_mo_220025

lemma algebraMap_surj (R : CommRingCat.{u}) (n : ℕ) :
    Function.Surjective
      (algebraMap R (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R 0)) := by
  rintro ⟨x, hx⟩
  have hx' : x ∈ (1 : Submodule R (MvPolynomial (Fin (n + 1)) R)) := by
    have := hx
    rwa [MvPolynomial.homogeneousSubmodule_zero] at this
  obtain ⟨r, hr⟩ := Submodule.mem_one.mp hx'
  exact ⟨r, Subtype.ext hr⟩

lemma finiteType_zero (R : CommRingCat.{u}) (n : ℕ) :
    Algebra.FiniteType (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R 0)
      (MvPolynomial (Fin (n + 1)) R) := by
  refine (RingHom.finiteType_algebraMap).mp ?_
  apply RingHom.FiniteType.of_comp_finiteType
    (f := algebraMap R (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R 0))
  have h : (algebraMap (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R 0)
      (MvPolynomial (Fin (n + 1)) R)).comp
      (algebraMap R (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R 0)) =
      algebraMap R (MvPolynomial (Fin (n + 1)) R) := RingHom.ext fun r => rfl
  rw [h, RingHom.finiteType_algebraMap]
  infer_instance

lemma toSpec_lft (R : CommRingCat.{u}) (n : ℕ) :
    LocallyOfFiniteType (ProjectiveSpace.toSpec R n) := by
  have := finiteType_zero R n
  have h1 : LocallyOfFiniteType
      (Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) := inferInstance
  have h2 : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom
      (algebraMap R (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R 0)))) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.FiniteType.of_surjective _ (algebraMap_surj R n)
  unfold ProjectiveSpace.toSpec
  exact MorphismProperty.comp_mem (@LocallyOfFiniteType) _ _ h1 h2

lemma lft_of_projective {R : CommRingCat.{u}} {X : Scheme.{u}} {p : X ⟶ Spec R}
    (hp : IsProjectiveMorphism p) : LocallyOfFiniteType p := by
  obtain ⟨n, i, hi, rfl⟩ := hp
  have := toSpec_lft R n
  infer_instance

end OMA.P_mo_220025

theorem OMA.solution : type_of% @OMA.S_mo_220025.main := by
  intro R _ _ I _ _ _ Ai A hA X p _ hp U f hf
  have : LocallyOfFiniteType p := OMA.P_mo_220025.lft_of_projective hp
  have : IsNoetherianRing R := inferInstance
  have hlfp : LocallyOfFinitePresentation (U.ι ≫ p) := by
    rw [LocallyOfFinitePresentation.iff_locallyOfFiniteType]
    infer_instance
  have : IsConnected I := IsFiltered.isConnected I
  let D : Iᵒᵖ ⥤ Scheme := (Ai ⋙ Under.forget R).op ⋙ Scheme.Spec
  let t : D ⟶ (Functor.const Iᵒᵖ).obj (Spec R) :=
    { app := fun i => Spec.map (Ai.obj i.unop).hom
      naturality := fun i j g => by
        simp only [Functor.const_obj_map]
        show Spec.map (Ai.map g.unop).right ≫ Spec.map (Ai.obj j.unop).hom =
          Spec.map (Ai.obj i.unop).hom
        rw [← Spec.map_comp, Under.w] }
  let c : Cone D := Scheme.Spec.mapCone ((Under.forget R).mapCocone A).op
  have hc : IsLimit c :=
    isLimitOfPreserves Scheme.Spec (isColimitOfPreserves (Under.forget R) hA).op
  have : ∀ {i j : Iᵒᵖ} (g : i ⟶ j), IsAffineHom (D.map g) := fun g => by
    dsimp [D]; infer_instance
  have hDaff : ∀ i, IsAffine (D.obj i) := fun i => by
    dsimp [D]; infer_instance
  have : ∀ i, CompactSpace (D.obj i) := fun i => inferInstance
  have : ∀ i, QuasiSeparatedSpace (D.obj i) := fun i => quasiSeparatedSpace_of_isAffine (D.obj i)
  have ha : c.π ≫ t = (Functor.const Iᵒᵖ).map (f ≫ U.ι ≫ p) := by
    ext i
    show Spec.map (A.ι.app i.unop).right ≫ Spec.map (Ai.obj i.unop).hom = f ≫ U.ι ≫ p
    rw [hf, ← Spec.map_comp, Under.w]
    rfl
  obtain ⟨i₀, g, hg1, hg2⟩ :=
    Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation D t (U.ι ≫ p) c hc f ha
  let g' : Spec (Ai.obj i₀.unop).right ⟶ ↑U := g
  have hg1' : Spec.map (A.ι.app i₀.unop).right ≫ g' = f := hg1
  have hg2' : g' ≫ U.ι ≫ p = Spec.map (Ai.obj i₀.unop).hom := hg2
  refine ⟨i₀.unop, fun i hi => ⟨Spec.map (Ai.map (homOfLE hi)).right ≫ g', ?_, ?_⟩⟩
  · have key : (Ai.map (homOfLE hi)).right ≫ (A.ι.app i).right = (A.ι.app i₀.unop).right := by
      rw [← Under.comp_right, A.w]
    rw [← Category.assoc, ← Spec.map_comp, key]
    exact hg1'
  · rw [Category.assoc, hg2', ← Spec.map_comp, Under.w]
