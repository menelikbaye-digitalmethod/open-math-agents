import OMAReductions.R_LocalUniformization_local_uniformization_of_trdeg_le_three_R1
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.ValuativeCriterion

/-! From a proper regular model to affine local uniformization. -/

-- Reduction LocalUniformization.local_uniformization_of_trdeg_le_three.R1.H2.R2
-- Credit: @joce

open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace LocalUniformizationModel

/-- Transport a regular affine chart into the fraction field by taking the range
of its coordinate-ring embedding. -/
theorem of_chart {k F : Type u} [Field k] [Field F] [Algebra k F]
    (O : ValuationSubring F) {D : Type u} [CommRing D] [Algebra k D] [Algebra.FiniteType k D]
    (f : D →ₐ[k] F) (hO : ∀ x : D, f x ∈ O)
    (hF : letI : Algebra D F := f.toRingHom.toAlgebra; IsFractionRing D F)
    (hreg : IsRegularLocalRing
      (Localization.AtPrime ((maximalIdeal O).comap (f.toRingHom.codRestrict O hO)))) :
    O.HasLocalUniformization k := by
  let : Algebra D F := f.toRingHom.toAlgebra
  have : IsFractionRing D F := hF
  let A := f.range
  let e : D ≃ₐ[k] A := AlgEquiv.ofInjective f (IsFractionRing.injective D F)
  have hA (x : A) : (x : F) ∈ O := by
    obtain ⟨y, rfl⟩ := e.surjective x
    exact hO y
  have finite : Algebra.FiniteType k A := Algebra.FiniteType.of_surjective e.toAlgHom e.surjective
  have fraction : IsFractionRing A F := by
    apply IsFractionRing.of_ringEquiv_left e.symm.toRingEquiv
    intro x
    obtain ⟨y, rfl⟩ := e.surjective x
    change f y = f (e.symm (e y))
    rw [e.symm_apply_apply]
  refine ⟨A, hA, finite, fraction, ?_⟩
  let p := (maximalIdeal O).comap (f.toRingHom.codRestrict O hO)
  let q := O.centerOn A hA
  have : p.IsPrime := Ideal.IsPrime.comap _
  have regular : IsRegularLocalRing (Localization.AtPrime p) := hreg
  have mem (x : D) : x ∈ p.primeCompl ↔ e x ∈ q.primeCompl := Iff.rfl
  have tr : p.primeCompl.map e.toRingEquiv.toMonoidHom = q.primeCompl := by
    ext y
    rw [Submonoid.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (mem x).1 hx
    · intro hy
      obtain ⟨x, rfl⟩ := e.surjective y
      exact ⟨x, (mem x).2 hy, rfl⟩
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime p) (Localization.AtPrime q)
      e.toRingEquiv tr)

/-- Every valuation square over a proper morphism has a lift, and an affine open
containing the image of the closed point contains the image of the whole valuation spectrum. -/
theorem proper_lift_affine {X Y : Scheme.{u}} (π : X ⟶ Y) [IsProper π]
    {F : Type u} [Field F] (O : ValuationSubring F)
    (iF : Spec (.of F) ⟶ X) (iO : Spec (.of O) ⟶ Y)
    (comm : CategoryStruct.comp iF π = CategoryStruct.comp (Spec.map (CommRingCat.ofHom (algebraMap O F))) iO) :
    ∃ (lift : Spec (.of O) ⟶ X),
      CategoryStruct.comp (Spec.map (CommRingCat.ofHom (algebraMap O F))) lift = iF ∧
      CategoryStruct.comp lift π = iO ∧
      ∃ U : X.Opens, IsAffineOpen U ∧ lift ⁻¹ᵁ U = ⊤ := by
  let square : ValuativeCommSq π :=
    { R := O, K := F, i₁ := iF, i₂ := iO, commSq := ⟨comm⟩ }
  have proper : IsProper π := inferInstance
  rw [IsProper.eq_valuativeCriterion] at proper
  obtain ⟨lift, top, bottom⟩ := ((ValuativeCriterion.iff.mp proper.1.1.1).1 square).exists_lift
  have hx : lift (closedPoint O) ∈ (⊤ : X.Opens) := trivial
  obtain ⟨U, hU, hxU, _⟩ := exists_isAffineOpen_mem_and_subset hx
  exact ⟨lift, top, bottom, U, hU, Scheme.preimage_eq_top_of_closedPoint_mem lift hxU⟩

/-- The centre ideal computed using a lifted valuation spectrum is the prime
of the chart corresponding to the image of its closed point. -/
theorem chart_regular_at_center {X : Scheme.{u}} {R : Type u} [CommRing R] [IsLocalRing R]
    (lift : Spec (.of R) ⟶ X) (U : X.Opens) (hU : IsAffineOpen U)
    (hx : lift (closedPoint R) ∈ U)
    (hreg : IsRegularLocalRing (X.presheaf.stalk (lift (closedPoint R)))) :
    IsRegularLocalRing (Localization.AtPrime ((maximalIdeal R).comap
      (CategoryStruct.comp (X.presheaf.germ U _ hx) (Scheme.stalkClosedPointTo lift)).hom)) := by
  let x := lift (closedPoint R)
  let p := (hU.primeIdealOf ⟨x, hx⟩).asIdeal
  have hp : (maximalIdeal R).comap
      (CategoryStruct.comp (X.presheaf.germ U x hx) (Scheme.stalkClosedPointTo lift)).hom = p := by
    change (maximalIdeal R).comap ((Scheme.stalkClosedPointTo lift).hom.comp
      (X.presheaf.germ U x hx).hom) = _
    rw [← Ideal.comap_comap]
    have h := congrArg PrimeSpectrum.asIdeal
      (IsLocalRing.comap_closedPoint (Scheme.stalkClosedPointTo lift).hom)
    change ((maximalIdeal R).comap (Scheme.stalkClosedPointTo lift).hom) =
      maximalIdeal (X.presheaf.stalk x) at h
    rw [h]
    dsimp only [p]
    rw [hU.primeIdealOf_eq_map_closedPoint]
    rfl
  let regularAt (pt : PrimeSpectrum Γ(X, U)) := IsRegularLocalRing (Localization.AtPrime pt.asIdeal)
  let pt : PrimeSpectrum Γ(X, U) := PrimeSpectrum.comap
    (CategoryStruct.comp (X.presheaf.germ U x hx) (Scheme.stalkClosedPointTo lift)).hom (closedPoint R)
  have heq : pt = hU.primeIdealOf ⟨x, hx⟩ := PrimeSpectrum.ext hp
  change regularAt pt
  rw [heq]
  change IsRegularLocalRing (Localization.AtPrime p)
  let : Algebra Γ(X, U) (X.presheaf.stalk x) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨x, hx⟩
  have : IsLocalization.AtPrime (X.presheaf.stalk x) p := hU.isLocalization_stalk ⟨x, hx⟩
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv p.primeCompl (X.presheaf.stalk x) (Localization.AtPrime p)).toRingEquiv

private theorem germ_eq_appLE {X : Scheme.{u}} {R : Type u} [CommRing R] [IsLocalRing R]
    (f : Spec (.of R) ⟶ X) (U : X.Opens)
    (hx : f (closedPoint R) ∈ U) (hV : (⊤ : (Spec (.of R)).Opens) ≤ f ⁻¹ᵁ U) :
    CategoryStruct.comp (X.presheaf.germ U _ hx) (Scheme.stalkClosedPointTo f) =
      CategoryStruct.comp (f.appLE U ⊤ hV) (Scheme.ΓSpecIso (.of R)).hom := by
  rw [Scheme.germ_stalkClosedPointTo]
  simp only [Scheme.Hom.appLE, Iso.trans_hom, Functor.mapIso_hom, Iso.op_hom, eqToIso.hom,
    Category.assoc]
  rfl

private theorem appLE_congr_hom {S X : Scheme.{u}} {f g : S ⟶ X}
    (eq : f = g) (U : X.Opens) (V : S.Opens) (hf : V ≤ f ⁻¹ᵁ U) (hg : V ≤ g ⁻¹ᵁ U) :
    f.appLE U V hf = g.appLE U V hg := by
  subst g
  rfl

/-- A proper integral model with regular stalks and the given generic field
uniformizes every valuation subring containing the ground field. -/
theorem of_proper_regular_model {k F : Type u} [Field k] [Field F] [Algebra k F]
    (O : ValuationSubring F) (hk : ∀ x : k, algebraMap k F x ∈ O)
    {X : Scheme.{u}} [IsIntegral X] (π : X ⟶ Spec (.of k)) [IsProper π]
    (e : X.functionField ≃+* F)
    (compatible : CategoryStruct.comp (CategoryStruct.comp (Spec.map (CommRingCat.ofHom e.toRingHom))
      (X.fromSpecStalk (genericPoint X))) π =
        Spec.map (CommRingCat.ofHom (algebraMap k F)))
    (regular : ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)) :
    O.HasLocalUniformization k := by
  let j : CommRingCat.of O ⟶ CommRingCat.of F := CommRingCat.ofHom (algebraMap O F)
  let iF : Spec (.of F) ⟶ X := CategoryStruct.comp (Spec.map (CommRingCat.ofHom e.toRingHom))
    (X.fromSpecStalk (genericPoint X))
  let iO : Spec (.of O) ⟶ Spec (.of k) :=
    Spec.map (CommRingCat.ofHom ((algebraMap k F).codRestrict O hk))
  have comm : CategoryStruct.comp iF π = CategoryStruct.comp (Spec.map j) iO := by
    rw [compatible]
    change Spec.map (CommRingCat.ofHom (algebraMap k F)) =
      CategoryStruct.comp (Spec.map j) (Spec.map (CommRingCat.ofHom ((algebraMap k F).codRestrict O hk)))
    rw [← Spec.map_comp]
    rfl
  obtain ⟨lift, htop, _, U, hU, hV⟩ := proper_lift_affine π O iF iO comm
  have hxO : lift (closedPoint O) ∈ U := by
    change (closedPoint O : Spec (.of O)) ∈ lift ⁻¹ᵁ U
    rw [hV]
    trivial
  have hpre : (⊤ : (Spec (.of F)).Opens) ≤ iF ⁻¹ᵁ U := by
    rw [← htop]
    change ⊤ ≤ (Spec.map j) ⁻¹ᵁ (lift ⁻¹ᵁ U)
    simp [hV]
  have hxF : iF (closedPoint F) ∈ U := hpre trivial
  let toO : Γ(X, U) ⟶ CommRingCat.of O :=
    CategoryStruct.comp (X.presheaf.germ U _ hxO) (Scheme.stalkClosedPointTo lift)
  let toF : Γ(X, U) ⟶ CommRingCat.of F :=
    CategoryStruct.comp (iF.appLE U ⊤ hpre) (Scheme.ΓSpecIso (.of F)).hom
  have diagram : CategoryStruct.comp toO j = toF := by
    dsimp only [toO, toF]
    rw [germ_eq_appLE lift U hxO hV.ge, Category.assoc, ← Scheme.ΓSpecIso_naturality,
      ← Category.assoc]
    have hfTop : (⊤ : (Spec (.of F)).Opens) ≤ (Spec.map j) ⁻¹ᵁ (⊤ : (Spec (.of O)).Opens) := by simp
    have happ : (Spec.map j).appTop = (Spec.map j).appLE ⊤ ⊤ hfTop :=
      Scheme.Hom.app_eq_appLE (Spec.map j)
    rw [happ, Scheme.Hom.appLE_comp_appLE]
    congr 1
    exact appLE_congr_hom htop U ⊤ _ _
  let fromK : CommRingCat.of k ⟶ Γ(X, U) :=
    CategoryStruct.comp (Scheme.ΓSpecIso (.of k)).inv (π.appLE ⊤ U (by simp))
  have finiteRing : fromK.hom.FiniteType := by
    apply RingHom.FiniteType.comp
    · exact π.finiteType_appLE (isAffineOpen_top _) hU _
    · exact RingHom.FiniteType.of_surjective _ (Iso.commRingCatIsoToRingEquiv
        (Scheme.ΓSpecIso (.of k)).symm).surjective
  let : Algebra k Γ(X, U) := fromK.hom.toAlgebra
  have : Algebra.FiniteType k Γ(X, U) := finiteRing
  have hpreK : U ≤ π ⁻¹ᵁ ⊤ := by simp
  have appComp : CategoryStruct.comp (π.appLE ⊤ U hpreK) (iF.appLE U ⊤ hpre) = (CategoryStruct.comp iF π).appTop := by
    exact (Scheme.Hom.appLE_comp_appLE iF π ⊤ U ⊤ hpreK hpre).trans
      (Scheme.Hom.app_eq_appLE (CategoryStruct.comp iF π)).symm
  have overK : CategoryStruct.comp fromK toF = CommRingCat.ofHom (algebraMap k F) := calc
    CategoryStruct.comp fromK toF = CategoryStruct.comp (Scheme.ΓSpecIso (.of k)).inv
        (CategoryStruct.comp (CategoryStruct.comp (π.appLE ⊤ U hpreK) (iF.appLE U ⊤ hpre))
          (Scheme.ΓSpecIso (.of F)).hom) := by
      simp only [fromK, toF, Category.assoc]
    _ = _ := by
      rw [appComp, compatible, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
  let f : Γ(X, U) →ₐ[k] F :=
    { toF.hom with
      commutes' := fun x => congrArg (fun (g : CommRingCat.of k ⟶ CommRingCat.of F) => g x) overK }
  have contained (x : Γ(X, U)) : f x ∈ O := by
    have ex := congrArg (fun (g : Γ(X, U) ⟶ CommRingCat.of F) => g x) diagram
    exact ex ▸ (toO x).property
  apply of_chart O f contained
  · let _ : Algebra Γ(X, U) F := f.toRingHom.toAlgebra
    have : Nonempty U := ⟨⟨lift (closedPoint O), hxO⟩⟩
    have : IsFractionRing Γ(X, U) X.functionField := functionField_isFractionRing_of_isAffineOpen X U hU
    have hgen : ∀ x : Γ(X, U), toF x = e (X.germToFunctionField U x) := by
      have spec : toF = CategoryStruct.comp (X.germToFunctionField U) (CommRingCat.ofHom e.toRingHom) := by
        change CategoryStruct.comp (iF.appLE U ⊤ hpre) (Scheme.ΓSpecIso (.of F)).hom = _
        rw [← germ_eq_appLE iF U hxF hpre]
        exact Scheme.germ_stalkClosedPointTo_Spec_fromSpecStalk
          (CommRingCat.ofHom e.toRingHom) U hxF
      exact fun x => congrArg (fun (g : Γ(X, U) ⟶ CommRingCat.of F) => g x) spec
    exact IsFractionRing.of_algEquiv
      ({ e with commutes' := fun x => (hgen x).symm } : X.functionField ≃ₐ[Γ(X, U)] F)
  · have he : f.toRingHom.codRestrict O contained = toO.hom := by
      ext x
      exact (congrArg (fun (g : Γ(X, U) ⟶ CommRingCat.of F) => g x) diagram).symm
    have hreg := chart_regular_at_center lift U hU hxO (regular (lift (closedPoint O)))
    let Rg (m : Γ(X, U) →+* O) :=
      IsRegularLocalRing (Localization.AtPrime ((maximalIdeal O).comap m))
    change Rg toO.hom at hreg
    change Rg (f.toRingHom.codRestrict O contained)
    exact he.symm ▸ hreg

end LocalUniformizationModel

namespace OMA.R_LocalUniformization_local_uniformization_of_trdeg_le_three_R1_H2_R2

/-- A finitely generated function field admits a proper integral model of the
corresponding dimension, with its generic field identification over the ground field. -/
def H1 : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [Algebra.EssFiniteType k F]
    (p : ℕ) [Fact p.Prime] [CharP k p], Algebra.trdeg k F ≤ 3 →
    ∃ (X : Scheme) (π : X ⟶ Spec (.of k)) (_ : IsIntegral X) (_ : IsProper π)
      (e : X.functionField ≃+* F),
      topologicalKrullDim X ≤ 3 ∧
      CategoryStruct.comp (CategoryStruct.comp (Spec.map (CommRingCat.ofHom e.toRingHom))
        (X.fromSpecStalk (genericPoint X))) π =
        Spec.map (CommRingCat.ofHom (algebraMap k F))

/-- A proper integral model in dimension at most three has a regular proper
replacement with the same generic field over the base. The proper birational
resolution in Cossart–Piltant, Theorem 1.1, supplies such a replacement. -/
def H2 : Prop :=
  ∀ (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (X : Scheme) (π : X ⟶ Spec (.of k)) [IsIntegral X] [IsProper π],
    topologicalKrullDim X ≤ 3 →
    ∃ (Y : Scheme) (ρ : Y ⟶ Spec (.of k)) (_ : IsIntegral Y) (_ : IsProper ρ)
      (g : Y.functionField ≃+* X.functionField),
      CategoryStruct.comp (CategoryStruct.comp (Spec.map (CommRingCat.ofHom g.toRingHom))
        (Y.fromSpecStalk (genericPoint Y))) ρ =
        CategoryStruct.comp (X.fromSpecStalk (genericPoint X)) π ∧
      ∀ y : Y, IsRegularLocalRing (Y.presheaf.stalk y)

theorem main : H1 → H2 → OMA.R_LocalUniformization_local_uniformization_of_trdeg_le_three_R1.H2 := by
  intro model resolve k F _ _ _ _ p _ _ O hk _ _ dim
  obtain ⟨X, π, _, _, e, hdim, hbase⟩ := model k F p dim
  obtain ⟨Y, ρ, _, _, g, hgeneric, hreg⟩ := resolve k p X π hdim
  apply LocalUniformizationModel.of_proper_regular_model O hk ρ (g.trans e) _ hreg
  rw [show CommRingCat.ofHom (g.trans e).toRingHom =
      CategoryStruct.comp (CommRingCat.ofHom g.toRingHom) (CommRingCat.ofHom e.toRingHom) from rfl, Spec.map_comp]
  calc
    _ = CategoryStruct.comp (Spec.map (CommRingCat.ofHom e.toRingHom))
          (CategoryStruct.comp (CategoryStruct.comp (Spec.map (CommRingCat.ofHom g.toRingHom))
            (Y.fromSpecStalk (genericPoint Y))) ρ) := by
      simp only [Category.assoc]
    _ = _ := by rw [hgeneric, ← Category.assoc, hbase]

end OMA.R_LocalUniformization_local_uniformization_of_trdeg_le_three_R1_H2_R2
