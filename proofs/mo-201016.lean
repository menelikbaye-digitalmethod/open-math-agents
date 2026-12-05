import OMAStatements.S_mo_201016

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousLocalization
open scoped TensorProduct

namespace Counterexample

universe u

/- The two standard affine charts of the projective line. -/

variable (R : Type u) [CommRing R]

abbrev grading := MvPolynomial.homogeneousSubmodule Bool R

local instance : GradedAlgebra (grading R) := MvPolynomial.gradedAlgebra

abbrev P := Proj (grading R)

abbrev chart (i : Bool) := Away (grading R) (MvPolynomial.X i)

lemma var_homogeneous (i : Bool) : (MvPolynomial.X i : MvPolynomial Bool R) ∈ grading R 1 :=
  MvPolynomial.isHomogeneous_X R i

def constOf (r : R) : grading R 0 := ⟨MvPolynomial.C r, MvPolynomial.isHomogeneous_C Bool r⟩

def constEquiv : R ≃+* grading R 0 where
  toFun := constOf R
  invFun a := MvPolynomial.constantCoeff a.1
  left_inv a := MvPolynomial.constantCoeff_C Bool a
  right_inv a := Subtype.ext
    ((MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
      ((MvPolynomial.totalDegree_zero_iff_isHomogeneous (p := a.1)).mpr a.2)).symm)
  map_mul' a b := Subtype.ext (map_mul MvPolynomial.C a b)
  map_add' a b := Subtype.ext (map_add MvPolynomial.C a b)

lemma gen : Algebra.adjoin (grading R 0) (Set.range (MvPolynomial.X : Bool → MvPolynomial Bool R)) =
    ⊤ := by
  have h : Algebra.adjoin R (Set.range (MvPolynomial.X : Bool → MvPolynomial Bool R)) = ⊤ :=
    MvPolynomial.adjoin_range_X
  let B := Algebra.adjoin (grading R 0) (Set.range (MvPolynomial.X : Bool → MvPolynomial Bool R))
  let B' : Subalgebra R (MvPolynomial Bool R) :=
    { B.toSubsemiring with
      algebraMap_mem' := fun r => B.algebraMap_mem (constEquiv R r) }
  have h' : Algebra.adjoin R (Set.range (MvPolynomial.X : Bool → MvPolynomial Bool R)) ≤ B' :=
    Algebra.adjoin_le (fun x hm => show x ∈ B from Algebra.subset_adjoin hm)
  rw [h] at h'
  exact top_unique (fun x _ => h' (show x ∈ (⊤ : Subalgebra R (MvPolynomial Bool R)) from trivial))

local instance : Algebra.FiniteType (grading R 0) (MvPolynomial Bool R) :=
  ⟨Subalgebra.fg_def.mpr ⟨_, Set.finite_range _, gen R⟩⟩

def vfrac (i j : Bool) : chart R i :=
  Away.mk (grading R) (var_homogeneous R i) 1 (MvPolynomial.X j) (var_homogeneous R j)

lemma vfrac_self (i : Bool) : vfrac R i i = 1 := by
  apply val_injective
  simp [vfrac, val_one]

def chartHom (i : Bool) : Polynomial (grading R 0) →ₐ[grading R 0] chart R i :=
  Polynomial.aeval (vfrac R i (!i))

def dehom (i : Bool) : MvPolynomial Bool R →+* Polynomial (grading R 0) :=
  MvPolynomial.eval₂Hom (R := R) (S₁ := Polynomial (grading R 0)) (σ := Bool)
    ((Polynomial.C : grading R 0 →+* Polynomial (grading R 0)).comp (constEquiv R).toRingHom)
    (fun j => if j = i then 1 else Polynomial.X)

lemma dehom_same (i : Bool) : dehom R i (MvPolynomial.X i) = 1 := by
  simp [dehom, MvPolynomial.eval₂Hom_X']

lemma dehom_isUnit (i : Bool) : IsUnit (dehom R i (MvPolynomial.X i)) := by
  rw [dehom_same]
  exact isUnit_one

def chartInv (i : Bool) : chart R i →+* Polynomial (grading R 0) :=
  (Localization.awayLift (R := MvPolynomial Bool R) (P := Polynomial (grading R 0))
    (dehom R i) (MvPolynomial.X i) (dehom_isUnit R i)).comp (algebraMap (chart R i) _)

lemma chartInv_vfrac (i j : Bool) :
    chartInv R i (vfrac R i j) = if j = i then 1 else Polynomial.X := by
  change (Localization.awayLift (R := MvPolynomial Bool R) (P := Polynomial (grading R 0))
    (dehom R i) (MvPolynomial.X i) (dehom_isUnit R i)) (vfrac R i j).val = _
  rw [vfrac, Away.val_mk, Localization.awayLift_mk (R := MvPolynomial Bool R)
    (A := Polynomial (grading R 0)) (dehom R i) (MvPolynomial.X i) _ 1
    (by rw [mul_one, dehom_same])]
  simp [dehom, MvPolynomial.eval₂Hom_X']

lemma chartInv_coeff (i : Bool) (r : grading R 0) :
    chartInv R i (algebraMap (grading R 0) (chart R i) r) = Polynomial.C r := by
  obtain ⟨a, rfl⟩ := (constEquiv R).surjective r
  change (Localization.awayLift (R := MvPolynomial Bool R) (P := Polynomial (grading R 0))
    (dehom R i) (MvPolynomial.X i) (dehom_isUnit R i))
    (Localization.mk (MvPolynomial.C a) ⟨(MvPolynomial.X i) ^ 0, ⟨0, rfl⟩⟩) = _
  rw [Localization.awayLift_mk (R := MvPolynomial Bool R) (A := Polynomial (grading R 0))
    (dehom R i) (MvPolynomial.X i) _ 1 (by rw [mul_one, dehom_same])]
  simp [dehom]

lemma chart_leftInv (i : Bool) : Function.LeftInverse (chartInv R i) (chartHom R i) := by
  have h : (chartInv R i).comp (chartHom R i).toRingHom = RingHom.id _ := by
    apply Polynomial.ringHom_ext
    · intro r
      simp [chartHom, chartInv_coeff]
    · simp [chartHom, chartInv_vfrac]
  intro x
  exact DFunLike.congr_fun h x

lemma frac_prod (i : Bool) (a : ℕ) (e : Bool → ℕ) (h : ∑ j, e j • (1 : ℕ) = a • 1) :
    Away.mk (grading R) (var_homogeneous R i) a (∏ j, MvPolynomial.X j ^ e j)
      (h ▸ SetLike.prod_pow_mem_graded _ _ _ _ fun j _ => var_homogeneous R j) =
      ∏ j, vfrac R i j ^ e j := by
  have ha : a = e false + e true := by simpa [Fintype.sum_bool, add_comm] using h.symm
  apply val_injective
  simp only [Fintype.prod_bool, val_mul, val_pow, Away.val_mk, vfrac,
    Localization.mk_pow, Localization.mk_mul]
  congr 1
  apply Subtype.ext
  simp [ha, pow_add, mul_comm]

lemma chart_surj (i : Bool) : Function.Surjective (chartHom R i) := by
  rw [← AlgHom.range_eq_top, ← top_le_iff]
  change ⊤ ≤ (chartHom R i).range.toSubmodule
  rw [← Away.span_mk_prod_pow_eq_top (var_homogeneous R i) MvPolynomial.X
    (gen R) (fun _ => 1) (var_homogeneous R), Submodule.span_le]
  rintro _ ⟨a, e, h, rfl⟩
  rw [frac_prod R i a e h]
  change (∏ j, vfrac R i j ^ e j) ∈ (chartHom R i).range
  apply prod_mem
  intro j _
  apply pow_mem
  by_cases hij : j = i
  · subst j
    rw [vfrac_self]
    exact one_mem _
  · have hj : j = !i := by cases i <;> cases j <;> simp_all
    rw [hj]
    exact ⟨Polynomial.X, Polynomial.aeval_X _⟩

def chartEquiv (i : Bool) : Polynomial (grading R 0) ≃ₐ[grading R 0] chart R i :=
  AlgEquiv.ofBijective (chartHom R i) ⟨(chart_leftInv R i).injective, chart_surj R i⟩


open TopologicalSpace Topology

/- The charts make the projective-line projection flat and compute its fiber dimension. -/

def projMap : P R ⟶ Spec (.of R) :=
  Proj.toSpecZero (grading R) ≫ Spec.map (CommRingCat.ofHom (constEquiv R).toRingHom)

local instance : IsProper (projMap R) := by
  let e := Scheme.Spec.mapIso ((constEquiv R).toCommRingCatIso.op)
  change IsProper (Proj.toSpecZero (grading R) ≫ e.hom)
  infer_instance

def chartRingEquiv (i : Bool) : Polynomial R ≃+* chart R i :=
  (Polynomial.mapEquiv (constEquiv R)).trans (chartEquiv R i).toRingEquiv

def chartInclusion (i : Bool) : Spec (.of (Polynomial R)) ⟶ P R :=
  Spec.map (CommRingCat.ofHom (chartRingEquiv R i).symm.toRingHom) ≫
    Proj.awayι (grading R) (MvPolynomial.X i) (var_homogeneous R i) Nat.zero_lt_one

local instance (i : Bool) : IsOpenImmersion (chartInclusion R i) := by
  let e := Scheme.Spec.mapIso ((chartRingEquiv R i).toCommRingCatIso.op)
  change IsOpenImmersion (e.inv ≫ Proj.awayι (grading R) (MvPolynomial.X i)
    (var_homogeneous R i) Nat.zero_lt_one)
  infer_instance

lemma chart_comp (i : Bool) : chartInclusion R i ≫ projMap R =
    Spec.map (CommRingCat.ofHom (Polynomial.C : R →+* Polynomial R)) := by
  simp only [chartInclusion, projMap, Category.assoc, Proj.awayι_toSpecZero_assoc,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  apply congrArg Spec.map
  apply congrArg CommRingCat.ofHom
  apply RingHom.ext
  intro r
  apply (chartRingEquiv R i).injective
  change (chartRingEquiv R i) ((chartRingEquiv R i).symm
    (fromZeroRingHom (grading R) _ (constEquiv R r))) = (chartRingEquiv R i) (Polynomial.C r)
  rw [RingEquiv.apply_symm_apply]
  symm
  change (chartHom R i) (Polynomial.map (constEquiv R).toRingHom (Polynomial.C r)) = _
  rw [Polynomial.map_C]
  exact (chartHom R i).commutes (constEquiv R r)

def projCover : (P R).OpenCover where
  I₀ := Bool
  X _ := Spec (.of (Polynomial R))
  f := chartInclusion R
  mem₀ := by
    rw [Scheme.ofArrows_mem_precoverage_iff]
    refine ⟨fun x => ?_, fun i => inferInstance⟩
    have hc := Proj.iSup_basicOpen_eq_top' (grading R) (MvPolynomial.X : Bool → MvPolynomial Bool R)
      (fun i => ⟨1, var_homogeneous R i⟩) (gen R)
    have hm : x ∈ ⨆ i : Bool, Proj.basicOpen (grading R) (MvPolynomial.X i) := by
      rw [hc]
      exact Set.mem_univ x
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hm
    have hrange : (chartInclusion R i).opensRange =
        Proj.basicOpen (grading R) (MvPolynomial.X i) := by
      let e := Scheme.Spec.mapIso ((chartRingEquiv R i).toCommRingCatIso.op)
      change (e.inv ≫ Proj.awayι _ _ (var_homogeneous R i) Nat.zero_lt_one).opensRange = _
      rw [Scheme.Hom.opensRange_comp_of_isIso, Proj.opensRange_awayι]
    rw [← hrange] at hi
    obtain ⟨z, rfl⟩ := hi
    exact ⟨i, z, rfl⟩

local instance : Flat (projMap R) := by
  have (i : (projCover R).I₀) : IsAffine ((projCover R).X i) :=
    inferInstanceAs (IsAffine (Spec (.of (Polynomial R))))
  apply HasRingHomProperty.of_source_openCover (P := @AlgebraicGeometry.Flat) (projCover R)
  intro i
  let j : Bool := i
  change ((chartInclusion R j ≫ projMap R).appTop).hom.Flat
  apply HasRingHomProperty.appTop @AlgebraicGeometry.Flat
  rw [chart_comp, Flat.SpecMap_iff]
  exact (RingHom.flat_algebraMap_iff (R := R) (S := Polynomial R)).2 inferInstance

lemma projMap_surj : Function.Surjective (projMap R) := by
  intro y
  obtain ⟨x, hx⟩ := Polynomial.comap_C_surjective (R := R) y
  refine ⟨chartInclusion R false x, ?_⟩
  exact congrArg (fun (m : Spec (.of (Polynomial R)) ⟶ Spec (.of R)) => m x)
    (chart_comp R false) |>.trans hx

def projBottom [IsDomain R] : P R where
  asHomogeneousIdeal := ⊥
  isPrime := by change (⊥ : Ideal (MvPolynomial Bool R)).IsPrime; infer_instance
  not_irrelevant_le := by
    intro h
    have hx : (MvPolynomial.X false : MvPolynomial Bool R) ∈
        HomogeneousIdeal.irrelevant (grading R) := by
      change _ ∈ (HomogeneousIdeal.irrelevant (grading R)).toIdeal
      rw [HomogeneousIdeal.irrelevant_eq_span]
      apply Ideal.subset_span
      exact Set.mem_iUnion.mpr ⟨1, Set.mem_iUnion.mpr ⟨Nat.zero_lt_one, var_homogeneous R false⟩⟩
    apply MvPolynomial.X_ne_zero (R := R) false
    exact Ideal.mem_bot.mp (show _ ∈ (⊥ : Ideal (MvPolynomial Bool R)) from h hx)

lemma projBottom_generic [IsDomain R] : IsGenericPoint (projBottom R) Set.univ := by
  apply isGenericPoint_iff_specializes.mpr
  intro y
  simp only [Set.mem_univ, iff_true, specializes_iff_mem_closure]
  exact (ProjectiveSpectrum.le_iff_mem_closure (grading R) (projBottom R) y).mp
    (show (⊥ : HomogeneousIdeal (grading R)) ≤ y.asHomogeneousIdeal from bot_le)

lemma irreducible_fiber_of_generic_of_surjective {X Y : Scheme.{u}}
    [IrreducibleSpace Y] (f : X ⟶ Y) (hs : Function.Surjective f)
    (x : X) (hx : IsGenericPoint x Set.univ) :
    IrreducibleSpace (f.fiber (genericPoint Y)) := by
  have hg : IsGenericPoint (f x) Set.univ := by
    change closure {f x} = Set.univ
    rw [← Set.image_singleton, ← closure_image_closure f.continuous, hx.def,
      Set.image_univ, hs.range_eq, closure_univ]
  rw [(f.fiberHomeo (genericPoint Y)).irreducibleSpace_iff]
  let z : f ⁻¹' ({genericPoint Y} : Set Y) := ⟨x, (hg.eq (genericPoint_spec Y))⟩
  have hz : IsGenericPoint z Set.univ := by
    apply isGenericPoint_iff_specializes.mpr
    intro y
    simp only [Set.mem_univ, iff_true, ← IsInducing.subtypeVal.specializes_iff]
    exact hx.specializes (Set.mem_univ _)
  exact { toNonempty := ⟨z⟩, isPreirreducible_univ := hz.isIrreducible.isPreirreducible }

lemma scheme_dim_of_cover {W : Scheme.{u}} (C : W.OpenCover)
    (d : WithBot ℕ∞) (h : ∀ i, topologicalKrullDim (C.X i) ≤ d) :
    topologicalKrullDim W ≤ d := by
  classical
  rw [topologicalKrullDim, Order.krullDim_eq_iSup_coheight]
  refine iSup_le (fun Z => ?_)
  obtain ⟨i, w, hw⟩ := C.exists_eq (irreducibleSetEquivPoints Z)
  let V := irreducibleSetEquivPoints.symm w
  have he : IrreducibleCloseds.map (C.f i) (C.f i).continuous V = Z := by
    rw [← irreducibleSetEquivPoints.symm_apply_apply Z, ← hw]
    ext : 1
    simp [V, IrreducibleCloseds.map, closure_image_closure (C.f i).continuous]
  rw [← he, (C.f i).isOpenEmbedding.coheight_map]
  exact (Order.coheight_le_krullDim V).trans (h i)

lemma affine_line_fiber_dim (y : PrimeSpectrum R) :
    topologicalKrullDim
      ((Spec.map (CommRingCat.ofHom (Polynomial.C : R →+* Polynomial R))).fiber y) = 1 := by
  let e := (Spec.fiberToSpecResidueFieldIso R (Polynomial R) y)
  let e' := Scheme.Spec.mapIso
    ((polyEquivTensor R y.asIdeal.ResidueField).toRingEquiv.toCommRingCatIso).op
  let e'' : (Spec.map (CommRingCat.ofHom (Polynomial.C : R →+* Polynomial R))).fiber y ⟶
      Spec (.of (Polynomial y.asIdeal.ResidueField)) := e.hom.left ≫ e'.hom
  have hi : IsIso e'' := by dsimp [e'']; infer_instance
  exact (e''.homeomorph.isHomeomorph.topologicalKrullDim_eq _).trans
    ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).trans
      (IsPrincipalIdealRing.ringKrullDim_eq_one _ (Polynomial.not_isField _)))

lemma proj_fiber_dim (y : PrimeSpectrum R) :
    topologicalKrullDim ((projMap R).fiber y) = 1 := by
  let C := Scheme.Pullback.openCoverOfLeft (projCover R) (projMap R)
    ((Spec (.of R)).fromSpecResidueField y)
  have hc (i : Bool) : topologicalKrullDim (C.X i) = 1 := by
    change topologicalKrullDim ((chartInclusion R i ≫ projMap R).fiber y) = 1
    rw [chart_comp]
    exact affine_line_fiber_dim R y
  refine le_antisymm (scheme_dim_of_cover C _ (fun i => (hc i).le)) ?_
  rw [← hc false]
  have hopen : IsOpenImmersion (C.f (false : C.I₀)) := C.map_prop _
  exact (Scheme.Hom.isOpenEmbedding (C.f false)).isInducing.topologicalKrullDim_le

/- Real and complex coefficients lifted to the universe of the statement. -/

abbrev Ground := ULift.{u} ℝ
abbrev Extension := ULift.{u} ℂ

local instance : Algebra Ground.{u} Extension.{u} := ULift.algebra' ℝ (ULift.{u} ℂ)

local instance : Module.Finite Ground.{u} Extension.{u} :=
  Module.Finite.of_equiv_equiv
    (ULift.ringEquiv.symm : ℝ ≃+* Ground.{u})
    (ULift.ringEquiv.symm : ℂ ≃+* Extension.{u}) rfl

abbrev imaginary : Extension.{u} := ⟨Complex.I⟩

lemma imaginary_sq : imaginary.{u} ^ 2 = -1 :=
  ULift.down_injective Complex.I_sq

def liftedConj : Extension.{u} ≃ₐ[Ground.{u}] Extension.{u} where
  __ := (ULift.ringEquiv.trans (starRingAut : ℂ ≃+* ℂ)).trans ULift.ringEquiv.symm
  commutes' r := ULift.down_injective (Complex.conj_ofReal r.down)

lemma liftedConj_imaginary : liftedConj.{u} imaginary = -imaginary :=
  ULift.down_injective Complex.conj_I

local instance : Algebra (Polynomial Ground.{u}) (Polynomial Extension.{u}) :=
  Polynomial.algebra Ground Extension

abbrev Y := Spec (.of (Polynomial Ground.{u}))
abbrev Z := Spec (.of (Polynomial Extension.{u}))
abbrev W := P (Polynomial Extension.{u})

def finiteCover : Z.{u} ⟶ Y.{u} :=
  Spec.map (CommRingCat.ofHom (algebraMap (Polynomial Ground) (Polynomial Extension)))

def realStructure : Y.{u} ⟶ Spec (.of Ground.{u}) :=
  Spec.map (CommRingCat.ofHom (algebraMap Ground (Polynomial Ground)))

def complexStructure : Z.{u} ⟶ Spec (.of Extension.{u}) :=
  Spec.map (CommRingCat.ofHom (algebraMap Extension (Polynomial Extension)))

def complexOverReal : Spec (.of Extension.{u}) ⟶ Spec (.of Ground.{u}) :=
  Spec.map (CommRingCat.ofHom (algebraMap Ground Extension))

lemma cover_square : IsPullback complexStructure finiteCover complexOverReal realStructure :=
  isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_of_isPushout Ground Extension (Polynomial Ground) (Polynomial Extension))

local instance : IsFinite finiteCover := by
  apply MorphismProperty.of_isPullback (P := @IsFinite) cover_square
  rw [complexOverReal, IsFinite.SpecMap_iff]
  exact RingHom.finite_algebraMap.mpr inferInstance

local instance : Flat finiteCover := by
  apply MorphismProperty.of_isPullback (P := @Flat) cover_square
  rw [complexOverReal, Flat.SpecMap_iff]
  exact RingHom.flat_algebraMap_iff.mpr inferInstance

lemma cover_ring_integral : (algebraMap (Polynomial Ground) (Polynomial Extension)).IsIntegral :=
  ((IsFinite.SpecMap_iff _).mp (show IsFinite finiteCover from inferInstance)).to_isIntegral

lemma cover_ring_inj : Function.Injective (algebraMap (Polynomial Ground) (Polynomial Extension)) :=
  Polynomial.map_injective (algebraMap Ground Extension) (algebraMap Ground Extension).injective

lemma cover_surj : Function.Surjective finiteCover :=
  cover_ring_integral.comap_surjective cover_ring_inj

def family : W.{u} ⟶ Y.{u} := projMap (Polynomial Extension) ≫ finiteCover

local instance family_proper : IsProper family := by unfold family; infer_instance
local instance family_flat : Flat family := by unfold family; infer_instance

lemma cover_generic_preimage :
    finiteCover ⁻¹' ({genericPoint Y} : Set Y) = {genericPoint Z} := by
  rw [genericPoint_eq_bot_of_affine, genericPoint_eq_bot_of_affine]
  ext z
  change (PrimeSpectrum.comap (algebraMap (Polynomial Ground) (Polynomial Extension)) z = (⊥ : PrimeSpectrum (Polynomial Ground))) ↔
    (z : PrimeSpectrum (Polynomial Extension)) = (⊥ : PrimeSpectrum (Polynomial Extension))
  constructor
  · intro hz
    have h : z.asIdeal.comap (algebraMap (Polynomial Ground) (Polynomial Extension)) = ⊥ :=
      congrArg PrimeSpectrum.asIdeal hz
    have : Algebra.IsIntegral (Polynomial Ground) (Polynomial Extension) := ⟨cover_ring_integral⟩
    exact PrimeSpectrum.ext (Ideal.eq_bot_of_comap_eq_bot h)
  · rintro rfl
    exact PrimeSpectrum.ext (Ideal.comap_bot_of_injective _ cover_ring_inj)

lemma family_generic_irred : IrreducibleSpace (family.fiber (genericPoint Y)) :=
  irreducible_fiber_of_generic_of_surjective family
    (cover_surj.comp (projMap_surj _)) (projBottom _) (projBottom_generic _)

lemma family_generic_dim : topologicalKrullDim (family.fiber (genericPoint Y)) = 1 := by
  have h : family ⁻¹' ({genericPoint Y} : Set Y) =
      projMap (Polynomial Extension) ⁻¹' ({genericPoint Z} : Set Z) := by
    change projMap (Polynomial Extension) ⁻¹' (finiteCover ⁻¹' ({genericPoint Y} : Set Y)) = _
    rw [cover_generic_preimage]
  let e := (family.fiberHomeo (genericPoint Y)).trans
    ((Homeomorph.setCongr h).trans (((projMap (Polynomial Extension)).fiberHomeo (genericPoint Z)).symm))
  exact (e.isHomeomorph.topologicalKrullDim_eq e).trans (proj_fiber_dim _ _)

def evalPoint (z : Extension) : Z :=
  PrimeSpectrum.comap (Polynomial.evalRingHom z) (⊥ : PrimeSpectrum Extension)

lemma evalPoint_max (z : Extension) : (evalPoint z).asIdeal.IsMaximal := by
  change (RingHom.ker (Polynomial.evalRingHom z)).IsMaximal
  exact RingHom.ker_isMaximal_of_surjective _ (fun r => ⟨Polynomial.C r, by simp⟩)

lemma evalPoint_ideal (z : Extension) :
    (evalPoint z).asIdeal = Ideal.span {Polynomial.X - Polynomial.C z} :=
  Polynomial.ker_evalRingHom z

/- The real closed point defined by T² + 1 splits into two complex points. -/

def specialPoint : Y := finiteCover (evalPoint imaginary)

lemma specialPoint_closed : IsClosed ({specialPoint} : Set Y) := by
  apply (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr
  change ((evalPoint imaginary).asIdeal.comap
    (algebraMap (Polynomial Ground) (Polynomial Extension))).IsMaximal
  have := evalPoint_max imaginary
  exact Ideal.isMaximal_comap_of_isIntegral_of_isMaximal' _ cover_ring_integral _

lemma finiteCover_evalPoint_neg :
    finiteCover (evalPoint (-imaginary)) = specialPoint := by
  apply PrimeSpectrum.ext
  ext p
  change ((p.map (algebraMap Ground Extension)).eval (-imaginary) = 0) ↔
    ((p.map (algebraMap Ground Extension)).eval imaginary = 0)
  rw [← Polynomial.eval₂_eq_eval_map, ← Polynomial.eval₂_eq_eval_map,
    ← Polynomial.aeval_def, ← Polynomial.aeval_def, ← liftedConj_imaginary, Polynomial.aeval_algHom_apply]
  simp

lemma evalPoint_ne : evalPoint imaginary ≠ evalPoint (-imaginary) := by
  intro h
  have hplus : Polynomial.X - Polynomial.C imaginary ∈ (evalPoint imaginary).asIdeal := by
    rw [evalPoint_ideal]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hminus : Polynomial.X - Polynomial.C imaginary ∈ (evalPoint (-imaginary)).asIdeal :=
    h ▸ hplus
  change (Polynomial.X - Polynomial.C imaginary).eval (-imaginary) = 0 at hminus
  have he : -imaginary - imaginary = 0 := by simpa using hminus
  have hIm := congrArg (fun z : Extension => z.down.im) he
  change ((-Complex.I) - Complex.I).im = (0 : ℂ).im at hIm
  norm_num [Complex.sub_im, Complex.neg_im] at hIm

lemma factorization :
    algebraMap (Polynomial Ground) (Polynomial Extension) (Polynomial.X ^ 2 + 1) =
      (Polynomial.X - Polynomial.C imaginary) * (Polynomial.X - Polynomial.C (-imaginary)) := by
  change (Polynomial.X ^ 2 + 1 : Polynomial Ground).map (algebraMap Ground Extension) = _
  simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
  calc
    (Polynomial.X : Polynomial Extension) ^ 2 + 1 = Polynomial.X ^ 2 - Polynomial.C (imaginary ^ 2) := by
      rw [imaginary_sq]
      simp
    _ = _ := by rw [map_pow, map_neg]; ring

lemma finiteCover_special_preimage :
    finiteCover ⁻¹' ({specialPoint} : Set Y) =
      {evalPoint imaginary, evalPoint (-imaginary)} := by
  ext z
  constructor
  · intro hz
    have hz' : finiteCover z = specialPoint := hz
    have hp : (Polynomial.X ^ 2 + 1 : Polynomial Ground) ∈ specialPoint.asIdeal := by
      change ((Polynomial.X ^ 2 + 1 : Polynomial Ground).map (algebraMap Ground Extension)).eval imaginary = 0
      simp [imaginary_sq]
    rw [← hz'] at hp
    change algebraMap (Polynomial Ground) (Polynomial Extension) (Polynomial.X ^ 2 + 1) ∈ z.asIdeal at hp
    rw [factorization] at hp
    have key (a : Extension) (ha : Polynomial.X - Polynomial.C a ∈ z.asIdeal) : z = evalPoint a := by
      apply PrimeSpectrum.ext
      symm
      apply (evalPoint_max a).eq_of_le z.isPrime.ne_top
      rw [evalPoint_ideal]
      exact (Ideal.span_singleton_le_iff_mem _).mpr ha
    exact (z.isPrime.mem_or_mem hp).elim
      (fun h => (key _ h).symm ▸ Set.mem_insert (evalPoint imaginary) _)
      (fun h => Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr (key _ h)))
  · change z ∈ insert _ _ → finiteCover z = specialPoint
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (rfl | rfl)
    · rfl
    · exact finiteCover_evalPoint_neg

lemma disconnected_special_fiber : ¬ ConnectedSpace (family.fiber specialPoint) := by
  intro h
  let m : family.fiber specialPoint ⟶ Z :=
    family.fiberι specialPoint ≫ projMap (Polynomial Extension)
  have hr : Set.range m = {evalPoint imaginary, evalPoint (-imaginary)} := by
    rw [← finiteCover_special_preimage]
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      have hx : family.fiberι specialPoint x ∈ family ⁻¹' ({specialPoint} : Set Y) :=
        (family.range_fiberι specialPoint).le ⟨x, rfl⟩
      exact hx
    · intro hz
      obtain ⟨x, rfl⟩ := projMap_surj (Polynomial Extension) z
      have hx : x ∈ family ⁻¹' ({specialPoint} : Set Y) := hz
      obtain ⟨t, ht⟩ := (family.range_fiberι specialPoint).ge hx
      exact ⟨t, congrArg (projMap (Polynomial Extension)) ht⟩
  have hc := isConnected_univ.image m m.continuous.continuousOn
  rw [Set.image_univ, hr] at hc
  have hpos : IsClosed ({evalPoint imaginary} : Set Z) :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr (evalPoint_max _)
  have hneg : IsClosed ({evalPoint (-imaginary)} : Set Z) :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr (evalPoint_max _)
  obtain ⟨z, _, hz₁, hz₂⟩ := isPreconnected_closed_iff.mp hc.isPreconnected
    {evalPoint imaginary} {evalPoint (-imaginary)} hpos hneg
    (by rw [Set.singleton_union]) (by simp) (by simp)
  exact evalPoint_ne ((Set.mem_singleton_iff.mp hz₁).symm.trans (Set.mem_singleton_iff.mp hz₂))

lemma W_noetherian : IsNoetherian W := by
  have : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian (projMap (Polynomial Extension))
  have : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace (projMap (Polynomial Extension))
  exact ⟨⟩

local instance realStructure_finiteType : LocallyOfFiniteType realStructure := by
  rw [realStructure, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  exact RingHom.finiteType_algebraMap.mpr inferInstance

local instance realStructure_quasiCompact : QuasiCompact realStructure := by unfold realStructure; infer_instance


end Counterexample

open AlgebraicGeometry CategoryTheory Counterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_201016.main) := by
  intro claim
  have := family_flat
  have := family_proper
  have := realStructure_finiteType
  have := realStructure_quasiCompact
  exact disconnected_special_fiber
    (@claim Ground inferInstance W Y inferInstance (family ≫ realStructure) realStructure family
      rfl W_noetherian inferInstance inferInstance inferInstance inferInstance inferInstance
      inferInstance inferInstance family_generic_irred family_generic_dim
      specialPoint specialPoint_closed)
