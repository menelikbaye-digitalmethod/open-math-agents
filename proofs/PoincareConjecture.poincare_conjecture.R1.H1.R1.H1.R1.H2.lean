import OMAReductions.R_PoincareConjecture_poincare_conjecture_R1_H1_R1_H1_R1
import Mathlib

/-!
Integral homology of the union of two contractible open sets.
Adapted from the PoincareLib contributors, LehengChen/PoincareConjecture at
60de1a94ca7038d04ed123b490a3229f8aa5fa75, via frenzymath/Poincare-Conjecture at
432c38f2aa5a30efb13871292d17b4a3309a496a and its byte-identical PoincareLib
delivery in frenzymath/PoincareConjecture at 62db01af9388dc1d9b56b66d6674f4c09b2318a2.
Licensed under Apache-2.0. Copyright (c) 2026 The PoincareLib contributors.
The original module names are preserved in section headings. This adaptation makes
category composition explicit, combines the modules, transports the module-valued
homology to abelian groups and transports the degree shift through the homeomorphism of the two descriptions of the intersection.
-/

noncomputable section FzIntegralRelativeChains

/-!
# Actual integral relative singular chains

Relative chains are the cokernel of the actual subspace-chain inclusion.
The coefficient object and all topological spaces retain the same universe.
Homotopies of pairs descend the natural singular prism through these cokernels.
-/


section
open CategoryTheory Limits MonoidalCategory
open scoped Simplicial BigOperators unitInterval

universe u

namespace Poincare.Topology

abbrev coefficient : ModuleCat.{u} Int :=
  ModuleCat.of Int (ULift.{u} Int)

abbrev chainsFunctor :
    TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} Int) Nat :=
  (AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} Int)).obj
    coefficient

abbrev chains (X : Type u) [TopologicalSpace X] :
    ChainComplex (ModuleCat.{u} Int) Nat :=
  chainsFunctor.obj (TopCat.of X)

abbrev homology (X : Type u) [TopologicalSpace X] (n : Nat) :
    ModuleCat.{u} Int :=
  (chains X).homology n

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

def subspaceChains (A : Set X) : chains A ⟶ chains X :=
  chainsFunctor.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)

theorem subspaceChains_mono (A : Set X) : Mono (subspaceChains A) := by
  let i : TopCat.of A ⟶ TopCat.of X :=
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let : Mono i := (TopCat.mono_iff_injective i).mpr Subtype.val_injective
  change Mono (chainsFunctor.map i)
  infer_instance

abbrev relativeChains (A : Set X) : ChainComplex (ModuleCat.{u} Int) Nat :=
  cokernel (subspaceChains A)

abbrev relativeHomology (A : Set X) (n : Nat) : ModuleCat.{u} Int :=
  (relativeChains A).homology n

abbrev relativeProjection (A : Set X) :
    chains X ⟶ relativeChains A :=
  cokernel.π (subspaceChains A)

abbrev toRelativeHomology (A : Set X) (n : Nat) :
    homology X n ⟶ relativeHomology A n :=
  HomologicalComplex.homologyMap (relativeProjection A) n

def relativeMap (f : C(X, Y)) {A : Set X} {B : Set Y}
    (hf : Set.MapsTo f A B) : relativeChains A ⟶ relativeChains B :=
  cokernel.map (subspaceChains A) (subspaceChains B)
    (chainsFunctor.map (TopCat.ofHom
      ⟨fun a : A => ⟨f a, hf a.property⟩,
        (f.continuous.comp continuous_subtype_val).subtype_mk _⟩))
    (chainsFunctor.map (TopCat.ofHom f)) (by
      simp only [subspaceChains, ← Functor.map_comp]
      rfl)

theorem relativeMap_projection (f : C(X, Y)) {A : Set X} {B : Set Y}
    (hf : Set.MapsTo f A B) :
    (CategoryStruct.comp (relativeProjection A ) ( relativeMap f hf)) =
      (CategoryStruct.comp (chainsFunctor.map (TopCat.ofHom f) ) ( relativeProjection B)) :=
  cokernel.π_desc _ _ _

abbrev pairSequence (A : Set X) :
    ShortComplex (ChainComplex (ModuleCat.{u} Int) Nat) :=
  ShortComplex.cokernelSequence (subspaceChains A)

theorem pairSequence_shortExact (A : Set X) :
    (pairSequence A).ShortExact where
  exact := ShortComplex.cokernelSequence_exact (subspaceChains A)
  mono_f := subspaceChains_mono A

theorem _contractible_homology_isZero
    (X : Type u) [TopologicalSpace X] [ContractibleSpace X]
    (n : Nat) (hn : n ≠ 0) : IsZero (homology X n) := by
  obtain ⟨x, ⟨H⟩⟩ := id_nullhomotopic X
  let a : TopCat.of X ⟶ TopCat.of (ULift.{u} Unit) :=
    TopCat.ofHom (ContinuousMap.const X (ULift.up ()))
  let b : TopCat.of (ULift.{u} Unit) ⟶ TopCat.of X :=
    TopCat.ofHom (ContinuousMap.const (ULift.{u} Unit) x)
  have hz : IsZero (homology (ULift.{u} Unit) n) :=
    AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      (ModuleCat.{u} Int) n coefficient (TopCat.of (ULift.{u} Unit)) hn
  have H' : TopCat.Homotopy (𝟙 (TopCat.of X)) ((CategoryStruct.comp (a ) ( b))) := H
  have heq := H'.congr_homologyMap_singularChainComplexFunctor coefficient n
  rw [IsZero.iff_id_eq_zero]
  have hmap : HomologicalComplex.homologyMap (chainsFunctor.map ((CategoryStruct.comp (a ) ( b)))) n = 0 := by
    rw [Functor.map_comp, HomologicalComplex.homologyMap_comp]
    rw [hz.eq_of_tgt (HomologicalComplex.homologyMap (chainsFunctor.map a) n) 0,
      zero_comp]
  have hid : HomologicalComplex.homologyMap
      (chainsFunctor.map (𝟙 (TopCat.of X))) n = 0 := heq.trans hmap
  rw [CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id] at hid
  exact hid

end Poincare.Topology
end 

end FzIntegralRelativeChains

noncomputable section FzIntegralChainCoordinates

/-!
# Coordinates of actual integral singular chains

The coproduct coordinates are indexed by continuous maps from the standard
simplex. Subspace chains correspond to the coordinates whose entire simplex
image lies in the subspace. The resulting splitting is degreewise.
-/


section
open CategoryTheory Limits
open scoped Simplicial BigOperators

universe u

namespace Poincare.Topology

abbrev simplex (n : Nat) := stdSimplex Real (Fin (n + 1))

def simplexFace (n : Nat) (i : Fin (n + 2)) :
    C(simplex n, simplex (n + 1)) :=
  ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map i.succAbove⟩

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

def singularGenerator {n : Nat} (s : C(simplex n, X)) :
    coefficient.{u} ⟶ (chains X).X n :=
  (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex
    (((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)).symm s)

def chainCoordinates (X : Type u) [TopologicalSpace X] (n : Nat) :
    (chains X).X n ≃ₗ[Int]
      (C(simplex n, X) →₀ ULift.{u} Int) :=
  let S := TopCat.toSSet.obj (TopCat.of X)
  let e := (S.isColimitChainComplexXCofan coefficient n).coconePointUniqueUpToIso
    (ModuleCat.finsuppCoconeIsColimit Int (ULift.{u} Int) (S.obj (Opposite.op ⦋n⦌)))
  e.toLinearEquiv.trans
    (Finsupp.domLCongr ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)))

theorem chainCoordinates_generator {n : Nat}
    (s : C(simplex n, X)) (a : ULift.{u} Int) :
    chainCoordinates X n (singularGenerator s a) = Finsupp.single s a := by
  let S := TopCat.toSSet.obj (TopCat.of X)
  let E := (TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)
  let e := (S.isColimitChainComplexXCofan coefficient n).coconePointUniqueUpToIso
    (ModuleCat.finsuppCoconeIsColimit Int (ULift.{u} Int) (S.obj (Opposite.op ⦋n⦌)))
  have hι := IsColimit.comp_coconePointUniqueUpToIso_hom
    (S.isColimitChainComplexXCofan coefficient n)
    (ModuleCat.finsuppCoconeIsColimit Int (ULift.{u} Int) (S.obj (Opposite.op ⦋n⦌)))
    (Discrete.mk (E.symm s))
  have he : e.hom (singularGenerator s a) = Finsupp.single (E.symm s) a :=
    congrArg (fun f => f a) hι
  change Finsupp.domLCongr (R := Int) (M := ULift.{u} Int) E
    (e.hom (singularGenerator s a)) = Finsupp.single s a
  rw [he, Finsupp.domLCongr_single, E.apply_symm_apply]

theorem singularGenerator_boundary {n : Nat}
    (s : C(simplex (n + 1), X)) :
    (CategoryStruct.comp (singularGenerator s ) ( (chains X).d (n + 1) n)) =
      ∑ i : Fin (n + 2), ((-1 : Int) ^ i.val) •
        singularGenerator (s.comp (simplexFace n i)) := by
  let S := TopCat.toSSet.obj (TopCat.of X)
  let E := (TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)
  let E' := (TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n + 1⦌)
  change (CategoryStruct.comp (S.ιChainComplex (E'.symm s) ) ( (S.chainComplex coefficient).d (n + 1) n)) =
    ∑ i : Fin (n + 2), ((-1 : Int) ^ i.val) •
      S.ιChainComplex (E.symm (s.comp (simplexFace n i)))
  rw [SSet.ιChainComplex_d]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (fun x : S.obj (Opposite.op ⦋n⦌) =>
    ((-1 : Int) ^ i.val) • S.ιChainComplex (R := coefficient) x)
  apply E.injective
  ext z
  change (TopCat.of X).toSSetObjEquiv _ (S.δ i (E'.symm s)) z =
    (E (E.symm (s.comp (simplexFace n i)))) z
  rw [TopCat.toSSetObjEquiv_δ_apply, E'.apply_symm_apply, E.apply_symm_apply]
  rfl

theorem singularGenerator_map {n : Nat}
    (s : C(simplex n, X)) (f : C(X, Y)) :
    (CategoryStruct.comp (singularGenerator s ) (
      (chainsFunctor.map (TopCat.ofHom f)).f n)) =
        singularGenerator (f.comp s) := by
  change (CategoryStruct.comp ((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex
      (((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)).symm s) ) (
      (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) coefficient).f n)) =
    (TopCat.toSSet.obj (TopCat.of Y)).ιChainComplex
      (((TopCat.of Y).toSSetObjEquiv (Opposite.op ⦋n⦌)).symm (f.comp s))
  rw [SSet.ι_chainComplexMap_f]
  rfl

theorem _subspace_range_iff (A : Set X) (n : Nat)
    (c : (chains X).X n) :
    c ∈ LinearMap.range ((subspaceChains A).f n).hom ↔
      ∀ s ∈ (chainCoordinates X n c).support, Set.range s ⊆ A := by
  classical
  let v : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let f : C(simplex n, A) → C(simplex n, X) := fun s => v.comp s
  let i := (subspaceChains A).f n
  let EA := chainCoordinates A n
  let EX := chainCoordinates X n
  have hf : Function.Injective f := by
    intro s t h
    ext z
    exact congrArg (fun k : C(simplex n, X) => k z) h
  have hgen (s : C(simplex n, A)) :
      (CategoryStruct.comp (singularGenerator s ) ( i)) = singularGenerator (f s) :=
    singularGenerator_map s v
  have hcoord : EX.toLinearMap.comp (i.hom.comp EA.symm.toLinearMap) =
      Finsupp.lmapDomain (ULift.{u} Int) Int f := by
    apply Finsupp.lhom_ext
    intro s a
    change EX (i (EA.symm (Finsupp.single s a))) =
      Finsupp.mapDomain f (Finsupp.single s a)
    have hs : EA.symm (Finsupp.single s a) = singularGenerator s a := by
      apply EA.injective
      rw [EA.apply_symm_apply]
      exact (chainCoordinates_generator s a).symm
    have hg : i (singularGenerator s a) = singularGenerator (f s) a :=
      congrArg (fun k => k a) (hgen s)
    rw [hs, hg, chainCoordinates_generator, Finsupp.mapDomain_single]
  have happ (a : (chains A).X n) :
      EX (i a) = Finsupp.mapDomain f (EA a) := by
    have h := LinearMap.congr_fun hcoord (EA a)
    change EX (i (EA.symm (EA a))) = Finsupp.mapDomain f (EA a) at h
    simpa only [EA.symm_apply_apply] using h
  have hfrange (s : C(simplex n, X)) :
      s ∈ Set.range f ↔ Set.range s ⊆ A := by
    constructor
    · rintro ⟨t, rfl⟩ y ⟨z, rfl⟩
      exact (t z).property
    · intro hs
      refine ⟨⟨fun z => ⟨s z, hs ⟨z, rfl⟩⟩, s.continuous.subtype_mk _⟩, ?_⟩
      ext z
      rfl
  have hrange : c ∈ LinearMap.range i.hom ↔ EX c ∈ Set.range (Finsupp.mapDomain f) := by
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨EA a, (happ a).symm⟩
    · rintro ⟨a, ha⟩
      refine ⟨EA.symm a, EX.injective ?_⟩
      rw [happ, EA.apply_symm_apply, ha]
  change c ∈ LinearMap.range i.hom ↔ ∀ s ∈ (EX c).support, Set.range s ⊆ A
  rw [hrange, Finsupp.mem_range_mapDomain_iff f hf]
  constructor
  · intro h s hs
    apply (hfrange s).mp
    by_contra hn
    exact (Finsupp.mem_support_iff.mp hs) (h s hn)
  · intro h s hs
    by_contra hn
    exact hs ((hfrange s).mpr (h s (Finsupp.mem_support_iff.mpr hn)))

theorem _chain_finite_representation (n : Nat)
    (c : (chains X).X n) :
    c = ∑ s ∈ (chainCoordinates X n c).support,
      singularGenerator s (chainCoordinates X n c s) := by
  apply (chainCoordinates X n).injective
  simp only [map_sum]
  calc
    chainCoordinates X n c =
        ∑ s ∈ (chainCoordinates X n c).support,
          Finsupp.single s (chainCoordinates X n c s) :=
      (Finsupp.sum_single (chainCoordinates X n c)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s _
      exact (chainCoordinates_generator s _).symm

end Poincare.Topology
end 

end FzIntegralChainCoordinates

noncomputable section FzIntegralSmallChains

/-!
# Small integral singular chains

Small chains are the integer span of singular simplices whose entire image
lies in one member of the supplied family. The differential and inclusion
are restrictions of the actual singular-chain maps.
-/


section
open CategoryTheory
open scoped BigOperators

universe u v

namespace Poincare.Topology

variable {X : Type u} [TopologicalSpace X] {I : Type v}

def IntegralSmallSimplex (U : I → Set X) {n : Nat}
    (s : C(simplex n, X)) : Prop :=
  ∃ i, Set.range s ⊆ U i

def smallChains (U : I → Set X) (n : Nat) :
    Submodule Int ((chains X).X n) :=
  Submodule.span Int (Set.range (fun s : {s : C(simplex n, X) //
    IntegralSmallSimplex U s} => singularGenerator s.val (ULift.up 1)))

def smallChainComplex (U : I → Set X) :
    ChainComplex (ModuleCat.{u} Int) Nat := by
  have hpres (i j : Nat) (c : smallChains U i) :
      (chains X).d i j c.val ∈ smallChains U j := by
    by_cases hij : (ComplexShape.down Nat).Rel i j
    · change j + 1 = i at hij
      subst i
      have hle : smallChains U (j + 1) ≤
          (smallChains U j).comap ((chains X).d (j + 1) j).hom := by
        apply Submodule.span_le.mpr
        rintro _ ⟨s, rfl⟩
        change (chains X).d (j + 1) j
          (singularGenerator s.val (ULift.up 1)) ∈ smallChains U j
        let ev : (coefficient.{u} ⟶ (chains X).X j) →+
            (chains X).X j :=
          { toFun := fun f => f (ULift.up 1)
            map_zero' := rfl
            map_add' := fun _ _ => rfl }
        have he := congrArg ev (singularGenerator_boundary s.val)
        rw [map_sum] at he
        change (chains X).d (j + 1) j
          (singularGenerator s.val (ULift.up 1)) = _ at he
        rw [he]
        apply Submodule.sum_mem
        intro k _
        rw [map_zsmul]
        apply (smallChains U j).toAddSubgroup.zsmul_mem
        change singularGenerator (s.val.comp (simplexFace j k))
          (ULift.up 1) ∈ smallChains U j
        apply Submodule.subset_span
        refine ⟨⟨s.val.comp (simplexFace j k), ?_⟩, rfl⟩
        rcases s.property with ⟨a, ha⟩
        refine ⟨a, ?_⟩
        rintro _ ⟨z, rfl⟩
        exact ha ⟨simplexFace j k z, rfl⟩
      exact hle c.property
    · rw [(chains X).shape i j hij]
      exact (smallChains U j).zero_mem
  let C : Nat → ModuleCat.{u} Int := fun n =>
    letI : Module Int (smallChains U n) := (smallChains U n).module
    ModuleCat.of Int (smallChains U n)
  let d (i j : Nat) : C i ⟶ C j := by
    letI : Module Int (smallChains U i) := (smallChains U i).module
    letI : Module Int (smallChains U j) := (smallChains U j).module
    exact ModuleCat.ofHom (LinearMap.codRestrict (smallChains U j)
      (((chains X).d i j).hom.domRestrict (smallChains U i)) (hpres i j))
  refine { X := C, d := d, shape := ?_, d_comp_d' := ?_ }
  · intro i j hij
    apply ConcreteCategory.hom_ext
    intro c
    apply Subtype.ext
    change (chains X).d i j c.val = 0
    rw [(chains X).shape i j hij]
    rfl
  · intro i j k _ _
    apply ConcreteCategory.hom_ext
    intro c
    apply Subtype.ext
    change (chains X).d j k ((chains X).d i j c.val) = 0
    exact congrArg (fun f : (chains X).X i ⟶ (chains X).X k =>
      f c.val) ((chains X).d_comp_d i j k)

def smallChainInclusion (U : I → Set X) :
    smallChainComplex U ⟶ chains X where
  f n := by
    letI : Module Int (smallChains U n) := (smallChains U n).module
    exact ModuleCat.ofHom (smallChains U n).subtype
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    rfl

theorem smallChainInclusion_mono (U : I → Set X) :
    Mono (smallChainInclusion U) := by
  apply HomologicalComplex.mono_of_mono_f
  intro n
  apply (ModuleCat.mono_iff_injective _).mpr
  intro a b h
  exact Subtype.ext h

end Poincare.Topology
end 

end FzIntegralSmallChains

noncomputable section FzIntegralChainSupport

/-!
# Support of integral singular chains

These identities express the sum and intersection used in singular excision
in the actual free modules on continuous singular simplices.
-/


section
open CategoryTheory
open scoped BigOperators

universe u v

namespace Poincare.Topology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {I : Type v}

theorem chainCoordinates_map (f : C(X, Y)) (n : Nat)
    (c : (chains X).X n) :
    chainCoordinates Y n ((chainsFunctor.map (TopCat.ofHom f)).f n c) =
      Finsupp.mapDomain (fun s => f.comp s) (chainCoordinates X n c) := by
  let EX := chainCoordinates X n
  let EY := chainCoordinates Y n
  let q := (chainsFunctor.map (TopCat.ofHom f)).f n
  have he : EY.toLinearMap.comp (q.hom.comp EX.symm.toLinearMap) =
      Finsupp.lmapDomain (ULift.{u} Int) Int (fun s => f.comp s) := by
    apply Finsupp.lhom_ext
    intro s a
    have hs : EX.symm (Finsupp.single s a) = singularGenerator s a := by
      apply EX.injective
      rw [EX.apply_symm_apply]
      exact (chainCoordinates_generator s a).symm
    change EY (q (EX.symm (Finsupp.single s a))) =
      Finsupp.mapDomain (fun s => f.comp s) (Finsupp.single s a)
    rw [hs]
    have hq : q (singularGenerator s a) = singularGenerator (f.comp s) a :=
      congrArg (fun k => k a) (singularGenerator_map s f)
    rw [hq, chainCoordinates_generator, Finsupp.mapDomain_single]
  have hec := LinearMap.congr_fun he (EX c)
  change EY (q (EX.symm (EX c))) = Finsupp.mapDomain (fun s => f.comp s) (EX c) at hec
  simpa only [EX.symm_apply_apply] using hec

theorem singularGenerator_mem_small (U : I → Set X) {n : Nat}
    (s : C(simplex n, X)) (hs : IntegralSmallSimplex U s)
    (a : ULift.{u} Int) : singularGenerator s a ∈ smallChains U n := by
  have ha : a = a.down • (ULift.up 1 : ULift.{u} Int) := by
    apply ULift.ext
    simp
  rw [ha, map_zsmul]
  apply (smallChains U n).toAddSubgroup.zsmul_mem
  exact Submodule.subset_span ⟨⟨s, hs⟩, rfl⟩

theorem smallChains_of_support (U : I → Set X) (n : Nat)
    (c : (chains X).X n)
    (hc : ∀ s ∈ (chainCoordinates X n c).support, IntegralSmallSimplex U s) :
    c ∈ smallChains U n := by
  rw [_chain_finite_representation n c]
  apply Submodule.sum_mem
  intro s hs
  exact singularGenerator_mem_small U s (hc s hs) _

theorem smallChains_eq_top_of_univ (U : I → Set X) (i : I)
    (hi : U i = Set.univ) (n : Nat) : smallChains U n = ⊤ := by
  apply top_unique
  intro c _
  apply smallChains_of_support U n c
  intro s _
  exact ⟨i, by rw [hi]; exact Set.subset_univ _⟩

theorem smallChainInclusion_isIso_of_univ (U : I → Set X) (i : I)
    (hi : U i = Set.univ) : IsIso (smallChainInclusion U) := by
  have hdeg (n : Nat) : IsIso ((smallChainInclusion U).f n) := by
    let : Mono ((smallChainInclusion U).f n) :=
      (ModuleCat.mono_iff_injective _).mpr (fun _ _ h => Subtype.ext h)
    let : Epi ((smallChainInclusion U).f n) :=
      (ModuleCat.epi_iff_surjective _).mpr (by
        intro c
        refine ⟨⟨c, ?_⟩, rfl⟩
        rw [smallChains_eq_top_of_univ U i hi n]
        exact Submodule.mem_top)
    exact isIso_of_mono_of_epi _
  let := hdeg
  exact HomologicalComplex.Hom.isIso_of_components _

theorem subspaceChains_range_le_small (U : I → Set X) (A : Set X)
    (i : I) (hi : A ⊆ U i) (n : Nat) :
    LinearMap.range ((subspaceChains A).f n).hom ≤ smallChains U n := by
  rintro _ ⟨c, rfl⟩
  apply smallChains_of_support
  intro s hs
  let v : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hcoord := chainCoordinates_map v n c
  change chainCoordinates X n ((subspaceChains A).f n c) = _ at hcoord
  rw [hcoord] at hs
  obtain ⟨t, rfl⟩ := Finsupp.mem_range_of_mapDomain_ne_zero (Finsupp.mem_support_iff.mp hs)
  refine ⟨i, ?_⟩
  rintro _ ⟨z, rfl⟩
  exact hi (t z).property

theorem singularGenerator_mem_subspace (A : Set X) {n : Nat}
    (s : C(simplex n, X)) (hs : Set.range s ⊆ A) (a : ULift.{u} Int) :
    singularGenerator s a ∈ LinearMap.range ((subspaceChains A).f n).hom := by
  classical
  apply (_subspace_range_iff A n _).mpr
  rw [chainCoordinates_generator]
  intro t ht
  have hts : t = s := by
    by_contra hne
    exact (Finsupp.mem_support_iff.mp ht) (Finsupp.single_eq_of_ne hne)
  exact hts ▸ hs

theorem subspaceChains_range_preimage (A B : Set X) (n : Nat)
    (c : (chains B).X n) :
    (subspaceChains B).f n c ∈ LinearMap.range ((subspaceChains A).f n).hom ↔
      c ∈ LinearMap.range
        ((subspaceChains ((Subtype.val : B → X) ⁻¹' A)).f n).hom := by
  let v : C(B, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let g : C(simplex n, B) → C(simplex n, X) := fun s => v.comp s
  have hg : Function.Injective g := by
    intro s t h
    ext z
    exact congrArg (fun q : C(simplex n, X) => q z) h
  rw [_subspace_range_iff, _subspace_range_iff]
  have hcoord := chainCoordinates_map v n c
  change chainCoordinates X n ((subspaceChains B).f n c) =
    Finsupp.mapDomain g (chainCoordinates B n c) at hcoord
  rw [hcoord]
  constructor
  · intro h s hs x hx
    have hmem : g s ∈ (Finsupp.mapDomain g (chainCoordinates B n c)).support := by
      rw [Finsupp.mem_support_iff, Finsupp.mapDomain_apply hg]
      exact Finsupp.mem_support_iff.mp hs
    obtain ⟨z, rfl⟩ := hx
    exact h (g s) hmem ⟨z, rfl⟩
  · intro h s hs x hx
    obtain ⟨t, rfl⟩ := Finsupp.mem_range_of_mapDomain_ne_zero (Finsupp.mem_support_iff.mp hs)
    have ht : t ∈ (chainCoordinates B n c).support := by
      rw [Finsupp.mem_support_iff, Finsupp.mapDomain_apply hg] at hs
      exact Finsupp.mem_support_iff.mpr hs
    obtain ⟨z, rfl⟩ := hx
    exact h t ht ⟨z, rfl⟩

theorem smallChains_two_eq_sup (A B : Set X) (n : Nat) :
    smallChains (fun b : Bool => if b then A else B) n =
      LinearMap.range ((subspaceChains A).f n).hom ⊔
        LinearMap.range ((subspaceChains B).f n).hom := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨s, rfl⟩
    obtain ⟨b, hb⟩ := s.property
    cases b with
    | false =>
        exact Submodule.mem_sup_right (singularGenerator_mem_subspace B s.val hb _)
    | true =>
        exact Submodule.mem_sup_left (singularGenerator_mem_subspace A s.val hb _)
  · apply sup_le
    · exact subspaceChains_range_le_small _ A true (fun _ h => h) n
    · exact subspaceChains_range_le_small _ B false (fun _ h => h) n

end Poincare.Topology
end 

end FzIntegralChainSupport

noncomputable section FzIntegralOrderedChains

/-!
# Integral chains on ordered vertex tuples

The index counts vertices. The empty tuple supplies the auxiliary
augmentation used by the cone formula and the finite subdivision recursion.
-/


section
open scoped BigOperators

universe u v w

namespace Poincare.Topology

abbrev orderedChains (V : Type u) (k : Nat) :=
  (Fin k → V) →₀ Int

def orderedBoundary (V : Type u) (k : Nat) :
    orderedChains V (k + 1) →ₗ[Int] orderedChains V k :=
  ∑ i : Fin (k + 1), ((-1 : Int) ^ i.val) •
    Finsupp.lmapDomain Int Int (fun v : Fin (k + 1) → V => v ∘ i.succAbove)

def orderedCone {V : Type u} (k : Nat) (b : V) :
    orderedChains V k →ₗ[Int] orderedChains V (k + 1) :=
  Finsupp.lmapDomain Int Int
    (fun v : Fin k → V => Fin.cons (α := fun _ : Fin (k + 1) => V) b v)

def orderedMap {V : Type u} {W : Type v} (k : Nat) (f : V → W) :
    orderedChains V k →ₗ[Int] orderedChains W k :=
  Finsupp.lmapDomain Int Int (fun v : Fin k → V => f ∘ v)

theorem orderedBoundary_single {V : Type u} (k : Nat)
    (v : Fin (k + 1) → V) (a : Int) :
    orderedBoundary V k (Finsupp.single v a) =
      ∑ i : Fin (k + 1), ((-1 : Int) ^ i.val) •
        Finsupp.single (v ∘ i.succAbove) a := by
  simp [orderedBoundary, Finsupp.lmapDomain_apply]

theorem orderedCone_single {V : Type u} (k : Nat) (b : V)
    (v : Fin k → V) (a : Int) :
    orderedCone k b (Finsupp.single v a) =
      Finsupp.single (Fin.cons (α := fun _ : Fin (k + 1) => V) b v) a := by
  simp [orderedCone, Finsupp.lmapDomain_apply]

theorem orderedMap_single {V : Type u} {W : Type v} (k : Nat)
    (f : V → W) (v : Fin k → V) (a : Int) :
    orderedMap k f (Finsupp.single v a) = Finsupp.single (f ∘ v) a := by
  simp [orderedMap, Finsupp.lmapDomain_apply]

theorem orderedBoundary_cone_zero {V : Type u} (b : V)
    (c : orderedChains V 0) :
    orderedBoundary V 0 (orderedCone 0 b c) = c := by
  have h : (orderedBoundary V 0).comp (orderedCone 0 b) =
      LinearMap.id := by
    apply Finsupp.lhom_ext
    intro v a
    change orderedBoundary V 0 (orderedCone 0 b (Finsupp.single v a)) =
      Finsupp.single v a
    rw [orderedCone_single, orderedBoundary_single, Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_smul]
    exact congrArg (fun t : Fin 0 → V => Finsupp.single t a) (Subsingleton.elim _ _)
  exact LinearMap.congr_fun h c

theorem orderedBoundary_cone_succ {V : Type u} (k : Nat) (b : V)
    (c : orderedChains V (k + 1)) :
    orderedBoundary V (k + 1) (orderedCone (k + 1) b c) =
      c - orderedCone k b (orderedBoundary V k c) := by
  have h : (orderedBoundary V (k + 1)).comp (orderedCone (k + 1) b) =
      LinearMap.id - (orderedCone k b).comp (orderedBoundary V k) := by
    apply Finsupp.lhom_ext
    intro v a
    change orderedBoundary V (k + 1)
        (orderedCone (k + 1) b (Finsupp.single v a)) =
      Finsupp.single v a - orderedCone k b
        (orderedBoundary V k (Finsupp.single v a))
    have hzero :
        Fin.cons (α := fun _ : Fin (k + 2) => V) b v ∘
          (0 : Fin (k + 2)).succAbove = v := by
      funext i
      rfl
    have hremove (i : Fin (k + 1)) : i.removeNth v = v ∘ i.succAbove := by
      funext j
      rfl
    rw [orderedCone_single, orderedBoundary_single,
      orderedBoundary_single, map_sum, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_smul, hzero, Fin.val_succ, pow_succ,
      mul_neg, mul_one, neg_smul, map_smul, orderedCone_single,
      Fin.cons_comp_succ_succAbove, hremove, ← Finset.sum_neg_distrib,
      sub_eq_add_neg]
  exact LinearMap.congr_fun h c

theorem orderedBoundary_boundary {V : Type u} (k : Nat)
    (c : orderedChains V (k + 2)) :
    orderedBoundary V k (orderedBoundary V (k + 1) c) = 0 := by
  induction k with
  | zero =>
      have h : (orderedBoundary V 0).comp (orderedBoundary V 1) = 0 := by
        apply Finsupp.lhom_ext
        intro v a
        change orderedBoundary V 0
          (orderedBoundary V 1 (Finsupp.single v a)) = 0
        have hv : Finsupp.single v a =
            orderedCone 1 (v 0) (Finsupp.single (Fin.tail v) a) := by
          rw [orderedCone_single, Fin.cons_self_tail]
        rw [hv, orderedBoundary_cone_succ, map_sub,
          orderedBoundary_cone_zero, sub_self]
      exact LinearMap.congr_fun h c
  | succ k ih =>
      have h : (orderedBoundary V (k + 1)).comp
          (orderedBoundary V (k + 2)) = 0 := by
        apply Finsupp.lhom_ext
        intro v a
        change orderedBoundary V (k + 1)
          (orderedBoundary V (k + 2) (Finsupp.single v a)) = 0
        have hv : Finsupp.single v a =
            orderedCone (k + 2) (v 0) (Finsupp.single (Fin.tail v) a) := by
          rw [orderedCone_single, Fin.cons_self_tail]
        rw [hv, orderedBoundary_cone_succ, map_sub,
          orderedBoundary_cone_succ, ih, map_zero, sub_zero, sub_self]
      exact LinearMap.congr_fun h c

theorem orderedMap_boundary {V : Type u} {W : Type v} (k : Nat)
    (f : V → W) (c : orderedChains V (k + 1)) :
    orderedMap k f (orderedBoundary V k c) =
      orderedBoundary W k (orderedMap (k + 1) f c) := by
  have h : (orderedMap k f).comp (orderedBoundary V k) =
      (orderedBoundary W k).comp (orderedMap (k + 1) f) := by
    apply Finsupp.lhom_ext
    intro v a
    change orderedMap k f (orderedBoundary V k (Finsupp.single v a)) =
      orderedBoundary W k (orderedMap (k + 1) f (Finsupp.single v a))
    rw [orderedBoundary_single, map_sum, orderedMap_single,
      orderedBoundary_single]
    simp only [map_smul, orderedMap_single, Function.comp_assoc]
  exact LinearMap.congr_fun h c

theorem orderedMap_cone {V : Type u} {W : Type v} (k : Nat)
    (f : V → W) (b : V) (c : orderedChains V k) :
    orderedMap (k + 1) f (orderedCone k b c) =
      orderedCone k (f b) (orderedMap k f c) := by
  have h : (orderedMap (k + 1) f).comp (orderedCone k b) =
      (orderedCone k (f b)).comp (orderedMap k f) := by
    apply Finsupp.lhom_ext
    intro v a
    change orderedMap (k + 1) f (orderedCone k b (Finsupp.single v a)) =
      orderedCone k (f b) (orderedMap k f (Finsupp.single v a))
    rw [orderedCone_single, orderedMap_single,
      orderedMap_single, orderedCone_single]
    apply congrArg (fun t : Fin (k + 1) → W => Finsupp.single t a)
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  exact LinearMap.congr_fun h c

end Poincare.Topology
end 

end FzIntegralOrderedChains

noncomputable section FzIntegralOrderedSubdivision

/-!
# Subdivision and prism on ordered integral chains

Both maps use the augmented vertex-count grading. Their recursions require
only a center of each nonempty tuple; geometric properties of the center
are explicit hypotheses of the naturality and support statements.
-/


section
open scoped BigOperators

universe u v

namespace Poincare.Topology

def orderedSubdivision {V : Type u}
    (b : ∀ n : Nat, (Fin (n + 1) → V) → V) (k : Nat) :
    orderedChains V k →ₗ[Int] orderedChains V k :=
  Nat.rec (motive := fun k => orderedChains V k →ₗ[Int] orderedChains V k)
    LinearMap.id
    (fun k S => Finsupp.lsum Int (fun v : Fin (k + 1) → V =>
      (LinearMap.id : Int →ₗ[Int] Int).smulRight
        (orderedCone k (b k v)
          (S (orderedBoundary V k (Finsupp.single v 1)))))) k

def orderedPrism {V : Type u}
    (b : ∀ n : Nat, (Fin (n + 1) → V) → V) (k : Nat) :
    orderedChains V k →ₗ[Int] orderedChains V (k + 1) :=
  Nat.rec (motive := fun k =>
      orderedChains V k →ₗ[Int] orderedChains V (k + 1))
    0
    (fun k T => Finsupp.lsum Int (fun v : Fin (k + 1) → V =>
      (LinearMap.id : Int →ₗ[Int] Int).smulRight
        (orderedCone (k + 1) (b k v)
          (Finsupp.single v 1 -
            orderedSubdivision b (k + 1) (Finsupp.single v 1) -
            T (orderedBoundary V k (Finsupp.single v 1)))))) k

variable {V : Type u}
variable (b : ∀ n : Nat, (Fin (n + 1) → V) → V)

theorem orderedSubdivision_zero :
    orderedSubdivision b 0 = LinearMap.id := rfl

theorem orderedSubdivision_single_succ (k : Nat)
    (v : Fin (k + 1) → V) :
    orderedSubdivision b (k + 1) (Finsupp.single v 1) =
      orderedCone k (b k v)
        (orderedSubdivision b k
          (orderedBoundary V k (Finsupp.single v 1))) := by
  simp [orderedSubdivision, Finsupp.lsum_single, LinearMap.smulRight_apply]

theorem orderedPrism_zero : orderedPrism b 0 = 0 := rfl

theorem orderedPrism_single_succ (k : Nat)
    (v : Fin (k + 1) → V) :
    orderedPrism b (k + 1) (Finsupp.single v 1) =
      orderedCone (k + 1) (b k v)
        (Finsupp.single v 1 -
          orderedSubdivision b (k + 1) (Finsupp.single v 1) -
          orderedPrism b k
            (orderedBoundary V k (Finsupp.single v 1))) := by
  simp [orderedPrism, Finsupp.lsum_single, LinearMap.smulRight_apply]

theorem orderedSubdivision_one
    (hb : ∀ v : Fin 1 → V, b 0 v = v 0) :
    orderedSubdivision b 1 = LinearMap.id := by
  apply Finsupp.lhom_ext'
  intro v
  apply LinearMap.ext_ring
  change orderedSubdivision b 1 (Finsupp.single v 1) = Finsupp.single v 1
  rw [orderedSubdivision_single_succ, orderedSubdivision_zero]
  change orderedCone 0 (b 0 v)
    (orderedBoundary V 0 (Finsupp.single v 1)) = Finsupp.single v 1
  rw [orderedBoundary_single, Fin.sum_univ_one]
  simp only [Fin.val_zero, pow_zero, one_smul, orderedCone_single, hb]
  apply congrArg (fun t : Fin 1 → V => Finsupp.single t (1 : Int))
  funext i
  have hi : i = 0 := Fin.eq_zero i
  subst i
  rfl

theorem orderedPrism_one
    (hb : ∀ v : Fin 1 → V, b 0 v = v 0) :
    orderedPrism b 1 = 0 := by
  apply Finsupp.lhom_ext'
  intro v
  apply LinearMap.ext_ring
  change orderedPrism b 1 (Finsupp.single v 1) = 0
  rw [orderedPrism_single_succ, orderedSubdivision_one b hb,
    orderedPrism_zero]
  simp

theorem orderedSubdivision_boundary (k : Nat)
    (c : orderedChains V (k + 1)) :
    orderedBoundary V k (orderedSubdivision b (k + 1) c) =
      orderedSubdivision b k (orderedBoundary V k c) := by
  induction k with
  | zero =>
      have h : (orderedBoundary V 0).comp (orderedSubdivision b 1) =
          (orderedSubdivision b 0).comp (orderedBoundary V 0) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change orderedBoundary V 0
          (orderedSubdivision b 1 (Finsupp.single v 1)) =
            orderedSubdivision b 0
              (orderedBoundary V 0 (Finsupp.single v 1))
        rw [orderedSubdivision_single_succ, orderedBoundary_cone_zero]
      exact LinearMap.congr_fun h c
  | succ k ih =>
      have h : (orderedBoundary V (k + 1)).comp
          (orderedSubdivision b (k + 2)) =
          (orderedSubdivision b (k + 1)).comp
            (orderedBoundary V (k + 1)) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change orderedBoundary V (k + 1)
          (orderedSubdivision b (k + 2) (Finsupp.single v 1)) =
            orderedSubdivision b (k + 1)
              (orderedBoundary V (k + 1) (Finsupp.single v 1))
        rw [orderedSubdivision_single_succ, orderedBoundary_cone_succ,
          ih, orderedBoundary_boundary, map_zero, map_zero, sub_zero]
      exact LinearMap.congr_fun h c

theorem orderedPrism_boundary (k : Nat)
    (c : orderedChains V (k + 1)) :
    orderedBoundary V (k + 1) (orderedPrism b (k + 1) c) +
      orderedPrism b k (orderedBoundary V k c) =
        c - orderedSubdivision b (k + 1) c := by
  induction k with
  | zero =>
      have h : (orderedBoundary V 1).comp (orderedPrism b 1) +
          (orderedPrism b 0).comp (orderedBoundary V 0) =
          LinearMap.id - orderedSubdivision b 1 := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change orderedBoundary V 1
            (orderedPrism b 1 (Finsupp.single v 1)) +
          orderedPrism b 0 (orderedBoundary V 0 (Finsupp.single v 1)) =
            Finsupp.single v 1 - orderedSubdivision b 1 (Finsupp.single v 1)
        rw [orderedPrism_single_succ, orderedPrism_zero]
        simp only [LinearMap.zero_apply, sub_zero, add_zero]
        have hz : orderedBoundary V 0
            (Finsupp.single v 1 - orderedSubdivision b 1 (Finsupp.single v 1)) =
            0 := by
          rw [map_sub, orderedSubdivision_boundary, orderedSubdivision_zero]
          exact sub_self _
        rw [orderedBoundary_cone_succ, hz, map_zero, sub_zero]
      exact LinearMap.congr_fun h c
  | succ k ih =>
      have h : (orderedBoundary V (k + 2)).comp
          (orderedPrism b (k + 2)) +
          (orderedPrism b (k + 1)).comp (orderedBoundary V (k + 1)) =
          LinearMap.id - orderedSubdivision b (k + 2) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change orderedBoundary V (k + 2)
            (orderedPrism b (k + 2) (Finsupp.single v 1)) +
          orderedPrism b (k + 1)
            (orderedBoundary V (k + 1) (Finsupp.single v 1)) =
          Finsupp.single v 1 - orderedSubdivision b (k + 2) (Finsupp.single v 1)
        have ht := ih (orderedBoundary V (k + 1) (Finsupp.single v 1))
        rw [orderedBoundary_boundary, map_zero, add_zero] at ht
        have hz : orderedBoundary V (k + 1)
            (Finsupp.single v 1 - orderedSubdivision b (k + 2) (Finsupp.single v 1) -
              orderedPrism b (k + 1)
                (orderedBoundary V (k + 1) (Finsupp.single v 1))) = 0 := by
          rw [map_sub, map_sub, orderedSubdivision_boundary, ht, sub_self]
        rw [orderedPrism_single_succ, orderedBoundary_cone_succ,
          hz, map_zero, sub_zero, sub_add_cancel]
      exact LinearMap.congr_fun h c

theorem orderedSubdivision_map {W : Type v}
    (bW : ∀ n : Nat, (Fin (n + 1) → W) → W) (f : V → W)
    (hb : ∀ (n : Nat) (v : Fin (n + 1) → V), f (b n v) = bW n (f ∘ v))
    (k : Nat) (c : orderedChains V k) :
    orderedMap k f (orderedSubdivision b k c) =
      orderedSubdivision bW k (orderedMap k f c) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have h : (orderedMap (k + 1) f).comp (orderedSubdivision b (k + 1)) =
          (orderedSubdivision bW (k + 1)).comp (orderedMap (k + 1) f) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change orderedMap (k + 1) f
            (orderedSubdivision b (k + 1) (Finsupp.single v 1)) =
          orderedSubdivision bW (k + 1)
            (orderedMap (k + 1) f (Finsupp.single v 1))
        rw [orderedSubdivision_single_succ, orderedMap_cone, ih,
          orderedMap_boundary, orderedMap_single,
          orderedSubdivision_single_succ, hb]
      exact LinearMap.congr_fun h c

theorem orderedPrism_map {W : Type v}
    (bW : ∀ n : Nat, (Fin (n + 1) → W) → W) (f : V → W)
    (hb : ∀ (n : Nat) (v : Fin (n + 1) → V), f (b n v) = bW n (f ∘ v))
    (k : Nat) (c : orderedChains V k) :
    orderedMap (k + 1) f (orderedPrism b k c) =
      orderedPrism bW k (orderedMap k f c) := by
  induction k with
  | zero => simp only [orderedPrism_zero, LinearMap.zero_apply, map_zero]
  | succ k ih =>
      have h : (orderedMap (k + 2) f).comp (orderedPrism b (k + 1)) =
          (orderedPrism bW (k + 1)).comp (orderedMap (k + 1) f) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change orderedMap (k + 2) f
            (orderedPrism b (k + 1) (Finsupp.single v 1)) =
          orderedPrism bW (k + 1)
            (orderedMap (k + 1) f (Finsupp.single v 1))
        rw [orderedPrism_single_succ, orderedMap_cone,
          (orderedMap (k + 1) f).map_sub,
          (orderedMap (k + 1) f).map_sub,
          orderedMap_single, orderedSubdivision_map b bW f hb,
          ih, orderedMap_boundary, orderedMap_single,
          orderedPrism_single_succ, hb]
      exact LinearMap.congr_fun h c

theorem orderedSubdivision_support (A : Set V)
    (hA : ∀ (n : Nat) (v : Fin (n + 1) → V), Set.range v ⊆ A → b n v ∈ A)
    (k : Nat) (c : orderedChains V k)
    (hc : ∀ v ∈ c.support, Set.range v ⊆ A) :
    ∀ v ∈ (orderedSubdivision b k c).support, Set.range v ⊆ A := by
  classical
  induction k with
  | zero => exact hc
  | succ k ih =>
      have hfaces (v : Fin (k + 1) → V) (hv : Set.range v ⊆ A) :
          ∀ w ∈ (orderedBoundary V k (Finsupp.single v 1)).support,
            Set.range w ⊆ A := by
        intro w hw
        rw [orderedBoundary_single] at hw
        obtain ⟨i, _, hwi⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hw)
        have heq : w = v ∘ i.succAbove :=
          ((Finsupp.mem_support_single _ _ _).mp (Finsupp.support_smul hwi)).1
        subst w
        rintro _ ⟨j, rfl⟩
        exact hv ⟨i.succAbove j, rfl⟩
      intro w hw
      change w ∈ (c.sum (fun v a => a • orderedCone k (b k v)
        (orderedSubdivision b k
          (orderedBoundary V k (Finsupp.single v 1))))).support at hw
      obtain ⟨v, hvc, hw⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum hw)
      have hwcone := Finsupp.support_smul hw
      change w ∈ (Finsupp.mapDomain
        (fun t : Fin k → V => Fin.cons (α := fun _ : Fin (k + 1) => V) (b k v) t)
        (orderedSubdivision b k
          (orderedBoundary V k (Finsupp.single v 1)))).support at hwcone
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hwcone)
      have htA : Set.range t ⊆ A :=
        ih _ (hfaces v (hc v hvc)) t ht
      rintro _ ⟨j, rfl⟩
      refine Fin.cases ?_ (fun i => ?_) j
      · exact hA k v (hc v hvc)
      · exact htA ⟨i, rfl⟩

end Poincare.Topology
end 

end FzIntegralOrderedSubdivision

noncomputable section FzIntegralSimplexSubdivisionGeometry

/-!
# Geometry of integral simplex subdivision

The mean and affine maps use the ambient real coordinates of the actual
standard simplex. The mesh estimates concern every supported ordered tuple,
including repeated vertices and zero-dimensional simplices.
-/


section
open scoped BigOperators

namespace Poincare.Topology

def simplexVertices (n : Nat) : Fin (n + 1) → simplex n :=
  fun i => stdSimplex.vertex (S := Real) i

def simplexBarycenter (d n : Nat)
    (v : Fin (n + 1) → simplex d) : simplex d := by
  refine ⟨((n + 1 : Real)⁻¹) • ∑ i, (v i).val, ?_⟩
  rw [Finset.smul_sum]
  apply (convex_stdSimplex Real (Fin (d + 1))).sum_mem
  · intro i _
    positivity
  · have hn : (n + 1 : Real) ≠ 0 := by positivity
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    exact mul_inv_cancel₀ hn
  · intro i _
    exact (v i).property

def simplexAffine {d n : Nat}
    (v : Fin (n + 1) → simplex d) :
    C(simplex n, simplex d) where
  toFun x := ⟨∑ i, x.val i • (v i).val,
    (convex_stdSimplex Real (Fin (d + 1))).sum_mem
      (fun i _ => x.property.1 i) x.property.2 (fun i _ => (v i).property)⟩
  continuous_toFun := Continuous.subtype_mk
    (continuous_finsetSum Finset.univ (fun i _ =>
      ((continuous_apply i).comp continuous_subtype_val).smul continuous_const)) _

theorem simplexBarycenter_val (d n : Nat)
    (v : Fin (n + 1) → simplex d) :
    (simplexBarycenter d n v).val =
      ((n + 1 : Real)⁻¹) • ∑ i, (v i).val := rfl

theorem simplexBarycenter_one (d : Nat) (v : Fin 1 → simplex d) :
    simplexBarycenter d 0 v = v 0 := by
  apply Subtype.ext
  simp [simplexBarycenter_val]

theorem simplexAffine_apply {d n : Nat}
    (v : Fin (n + 1) → simplex d) (x : simplex n) :
    (simplexAffine v x).val = ∑ i, x.val i • (v i).val := rfl

theorem simplexAffine_vertex {d n : Nat}
    (v : Fin (n + 1) → simplex d) (i : Fin (n + 1)) :
    simplexAffine v (simplexVertices n i) = v i := by
  apply Subtype.ext
  funext j
  simp [simplexAffine, simplexVertices, stdSimplex.vertex,
    Pi.single_apply]

theorem simplexAffine_vertices (n : Nat) :
    simplexAffine (simplexVertices n) = ContinuousMap.id _ := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  funext j
  simp [simplexAffine, simplexVertices, stdSimplex.vertex,
    Pi.single_apply]

theorem simplexAffine_comp {d n k : Nat}
    (v : Fin (n + 1) → simplex d)
    (w : Fin (k + 1) → simplex n) :
    (simplexAffine v).comp (simplexAffine w) =
      simplexAffine (fun i => simplexAffine v (w i)) := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  simp only [ContinuousMap.comp_apply, simplexAffine_apply]
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem simplexAffine_barycenter {d n k : Nat}
    (v : Fin (n + 1) → simplex d)
    (w : Fin (k + 1) → simplex n) :
    simplexAffine v (simplexBarycenter n k w) =
      simplexBarycenter d k (fun i => simplexAffine v (w i)) := by
  apply Subtype.ext
  simp only [simplexAffine_apply, simplexBarycenter_val]
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem simplexAffine_face {d n : Nat}
    (v : Fin (n + 2) → simplex d) (i : Fin (n + 2)) :
    (simplexAffine v).comp (simplexFace n i) =
      simplexAffine (v ∘ i.succAbove) := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  simp only [ContinuousMap.comp_apply, simplexAffine_apply]
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  change (∑ k : Fin (n + 2),
      FunOnFinite.linearMap Real Real i.succAbove x.val k * (v k).val j) =
    ∑ k : Fin (n + 1), x.val k * (v (i.succAbove k)).val j
  simp only [FunOnFinite.linearMap_apply_apply, Finset.sum_mul,
    Finset.sum_filter, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  simp

theorem simplexBarycenter_dist_le {d n : Nat}
    (v : Fin (n + 1) → simplex d) (D : Real) (hD : 0 ≤ D)
    (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (z : simplex d)
    (hz : z.val ∈ convexHull Real (Set.range (fun i => (v i).val))) :
    dist (simplexBarycenter d n v) z ≤ (n : Real) / (n + 1) * D := by
  have _ := hD
  have hn : (n + 1 : Real) ≠ 0 := by positivity
  have hmean (j : Fin (n + 1)) :
      (simplexBarycenter d n v).val - (v j).val =
        (n + 1 : Real)⁻¹ • ∑ i, ((v i).val - (v j).val) := by
    rw [simplexBarycenter_val]
    funext l
    simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_sub, Pi.mul_apply,
      Pi.add_apply, Pi.natCast_apply, Pi.one_apply, ← mul_assoc,
      inv_mul_cancel₀ hn, one_mul]
  have hvertex (j : Fin (n + 1)) :
      dist (simplexBarycenter d n v).val (v j).val ≤
        (n : Real) / (n + 1) * D := by
    have hsum : ‖∑ i : Fin (n + 1), ((v i).val - (v j).val)‖ ≤ (n : Real) * D := by
      rw [Fin.sum_univ_succAbove (fun i => (v i).val - (v j).val) j]
      simp only [sub_self, zero_add]
      calc
        ‖∑ i : Fin n, ((v (j.succAbove i)).val - (v j).val)‖ ≤
            ∑ i : Fin n, ‖(v (j.succAbove i)).val - (v j).val‖ := norm_sum_le _ _
        _ ≤ ∑ _ : Fin n, D := Finset.sum_le_sum (fun i _ => by
          simpa only [Subtype.dist_eq, dist_eq_norm] using hv (j.succAbove i) j)
        _ = (n : Real) * D := by simp
    rw [dist_eq_norm, hmean, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc
      (n + 1 : Real)⁻¹ * ‖∑ i : Fin (n + 1), ((v i).val - (v j).val)‖ ≤
          (n + 1 : Real)⁻¹ * ((n : Real) * D) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (n : Real) / (n + 1) * D := by rw [div_eq_mul_inv]; ring
  have hball : convexHull Real (Set.range (fun i => (v i).val)) ⊆
      Metric.closedBall (simplexBarycenter d n v).val
        ((n : Real) / (n + 1) * D) := by
    apply convexHull_min _ (convex_closedBall _ _)
    rintro _ ⟨j, rfl⟩
    simpa only [Metric.mem_closedBall, dist_comm] using hvertex j
  change dist (simplexBarycenter d n v).val z.val ≤ _
  rw [dist_comm]
  exact hball hz

theorem simplexAffine_dist_le {d n : Nat}
    (v : Fin (n + 1) → simplex d) (D : Real) (hD : 0 ≤ D)
    (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (x y : simplex n) : dist (simplexAffine v x)
      (simplexAffine v y) ≤ D := by
  have _ := hD
  have hmem (z : simplex n) :
      (simplexAffine v z).val ∈
        convexHull Real (Set.range (fun i => (v i).val)) := by
    rw [simplexAffine_apply]
    apply (convex_convexHull Real _).sum_mem
    · intro i _
      exact z.property.1 i
    · exact z.property.2
    · intro i _
      exact subset_convexHull Real _ ⟨i, rfl⟩
  obtain ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, h⟩ :=
    convexHull_exists_dist_ge2 (hmem x) (hmem y)
  exact h.trans (hv i j)

theorem simplexSubdivision_mesh {d n : Nat}
    (v : Fin (n + 1) → simplex d) (D : Real) (hD : 0 ≤ D)
    (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (w : Fin (n + 1) → simplex d)
    (hw : w ∈ (orderedSubdivision (simplexBarycenter d)
      (n + 1) (Finsupp.single v 1)).support) :
    ∀ i j, dist (w i) (w j) ≤ (n : Real) / (n + 1) * D := by
  classical
  induction n generalizing D with
  | zero =>
      intro i j
      have hi : i = 0 := Fin.eq_zero i
      have hj : j = 0 := Fin.eq_zero j
      subst i
      subst j
      simp
  | succ n ih =>
      rw [orderedSubdivision_single_succ] at hw
      change w ∈ (Finsupp.mapDomain
        (fun t : Fin (n + 1) → simplex d =>
          Fin.cons (α := fun _ : Fin (n + 2) => simplex d)
            (simplexBarycenter d (n + 1) v) t)
        (orderedSubdivision (simplexBarycenter d) (n + 1)
          (orderedBoundary (simplex d) (n + 1)
            (Finsupp.single v 1)))).support at hw
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hw)
      rw [orderedBoundary_single, map_sum] at ht
      simp only [map_smul] at ht
      obtain ⟨a, _, hta⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum ht)
      have hta' := Finsupp.support_smul hta
      have hface (i j : Fin (n + 1)) :
          dist ((v ∘ a.succAbove) i) ((v ∘ a.succAbove) j) ≤ D :=
        hv (a.succAbove i) (a.succAbove j)
      have htail := ih (v ∘ a.succAbove) D hD hface t hta'
      let A : Set (simplex d) :=
        {p | p.val ∈ convexHull Real (Set.range (fun i => (v i).val))}
      have hA (m : Nat) (u : Fin (m + 1) → simplex d)
          (hu : Set.range u ⊆ A) : simplexBarycenter d m u ∈ A := by
        change (simplexBarycenter d m u).val ∈
          convexHull Real (Set.range (fun i => (v i).val))
        rw [simplexBarycenter_val, Finset.smul_sum]
        apply (convex_convexHull Real _).sum_mem
        · intro i _
          positivity
        · have hm : (m + 1 : Real) ≠ 0 := by positivity
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
          exact mul_inv_cancel₀ hm
        · intro i _
          exact hu ⟨i, rfl⟩
      have hunit : ∀ u ∈ (Finsupp.single (v ∘ a.succAbove) (1 : Int)).support,
          Set.range u ⊆ A := by
        intro u hu
        have he : u = v ∘ a.succAbove := ((Finsupp.mem_support_single _ _ _).mp hu).1
        subst u
        rintro _ ⟨j, rfl⟩
        exact subset_convexHull Real _ ⟨a.succAbove j, rfl⟩
      have htA : Set.range t ⊆ A :=
        orderedSubdivision_support (simplexBarycenter d)
          A hA (n + 1) _ hunit t hta'
      have hcenter (j : Fin (n + 1)) :
          dist (simplexBarycenter d (n + 1) v) (t j) ≤
            ((n + 1 : Nat) : Real) / (((n + 1 : Nat) : Real) + 1) * D :=
        simplexBarycenter_dist_le v D hD hv (t j) (htA ⟨j, rfl⟩)
      have hfactor : (n : Real) / (n + 1) ≤
          ((n + 1 : Nat) : Real) / (((n + 1 : Nat) : Real) + 1) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        push_cast
        nlinarith
      have hR : 0 ≤ ((n + 1 : Nat) : Real) /
          (((n + 1 : Nat) : Real) + 1) * D := by positivity
      intro i j
      refine Fin.cases ?_ (fun i => ?_) i
      · refine Fin.cases ?_ (fun j => ?_) j
        · simpa only [dist_self] using hR
        · exact hcenter j
      · refine Fin.cases ?_ (fun j => ?_) j
        · simpa only [Fin.cons_succ, Fin.cons_zero, dist_comm] using hcenter i
        · exact (htail i j).trans (mul_le_mul_of_nonneg_right hfactor hD)

theorem simplexSubdivision_iterate_mesh {d n : Nat}
    (r : Nat) (v : Fin (n + 1) → simplex d)
    (D : Real) (hD : 0 ≤ D) (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (w : Fin (n + 1) → simplex d)
    (hw : w ∈ (((orderedSubdivision (simplexBarycenter d)
      (n + 1)) ^ r) (Finsupp.single v 1)).support) :
    ∀ i j, dist (w i) (w j) ≤ ((n : Real) / (n + 1)) ^ r * D := by
  classical
  induction r generalizing w with
  | zero =>
      simp only [pow_zero, Module.End.one_apply, Finsupp.mem_support_single] at hw
      obtain ⟨rfl, _⟩ := hw
      simpa only [pow_zero, one_mul] using hv
  | succ r ih =>
      rw [pow_succ', Module.End.mul_apply] at hw
      let c := ((orderedSubdivision (simplexBarycenter d)
        (n + 1)) ^ r) (Finsupp.single v 1)
      change w ∈ (c.sum (fun u a => a • orderedCone n
        (simplexBarycenter d n u)
        (orderedSubdivision (simplexBarycenter d) n
          (orderedBoundary (simplex d) n
            (Finsupp.single u 1))))).support at hw
      obtain ⟨u, hu, hwu⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum hw)
      have hwu' : w ∈ (orderedSubdivision (simplexBarycenter d)
          (n + 1) (Finsupp.single u 1)).support := by
        rw [orderedSubdivision_single_succ]
        exact Finsupp.support_smul hwu
      have huD := ih u hu
      have hbound := simplexSubdivision_mesh u
        (((n : Real) / (n + 1)) ^ r * D) (by positivity) huD w hwu'
      simpa only [pow_succ', mul_assoc] using hbound

end Poincare.Topology
end 

end FzIntegralSimplexSubdivisionGeometry

noncomputable section FzIntegralTupleRealization

/-!
# Realization of ordered tuples in actual integral singular chains

Each tuple realizes as its affine singular simplex. Integer linear
extension preserves boundaries, affine changes of model and small support.
-/


section
open CategoryTheory
open scoped BigOperators

universe u v

namespace Poincare.Topology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {I : Type v}

def tupleRealization (d n : Nat) (s : C(simplex d, X)) :
    orderedChains (simplex d) (n + 1) →ₗ[Int]
      (chains X).X n :=
  letI : MulAction Int ((chains X).X n) :=
    ((chains X).X n).isModule.toDistribMulAction.toMulAction
  Finsupp.lsum (N := (chains X).X n) Int
    (fun v : Fin (n + 1) → simplex d =>
      (LinearMap.id : Int →ₗ[Int] Int).smulRight (M := (chains X).X n)
        (singularGenerator (s.comp (simplexAffine v)) (ULift.up 1)))

theorem tupleRealization_single (d n : Nat)
    (s : C(simplex d, X))
    (v : Fin (n + 1) → simplex d) (a : Int) :
    tupleRealization d n s (Finsupp.single v a) =
      a • singularGenerator (s.comp (simplexAffine v)) (ULift.up 1) := by
  simp only [tupleRealization, Finsupp.lsum_single,
    LinearMap.smulRight_apply, LinearMap.id_apply]
  exact int_smul_eq_zsmul ((chains X).X n).isModule a _

theorem tupleRealization_boundary (d n : Nat)
    (s : C(simplex d, X))
    (c : orderedChains (simplex d) (n + 2)) :
    (chains X).d (n + 1) n (tupleRealization d (n + 1) s c) =
      tupleRealization d n s
        (orderedBoundary (simplex d) (n + 1) c) := by
  have h : ((chains X).d (n + 1) n).hom.comp
        (tupleRealization d (n + 1) s) =
      (tupleRealization d n s).comp
        (orderedBoundary (simplex d) (n + 1)) := by
    apply Finsupp.lhom_ext'
    intro v
    apply LinearMap.ext_ring
    change (chains X).d (n + 1) n
        (tupleRealization d (n + 1) s (Finsupp.single v 1)) =
      tupleRealization d n s
        (orderedBoundary (simplex d) (n + 1) (Finsupp.single v 1))
    rw [tupleRealization_single, one_smul,
      orderedBoundary_single, map_sum]
    simp only [map_zsmul, tupleRealization_single, one_smul]
    let ev : (coefficient.{u} ⟶ (chains X).X n) →+
        (chains X).X n :=
      { toFun := fun f => f (ULift.up 1)
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hg := congrArg ev
      (singularGenerator_boundary (s.comp (simplexAffine v)))
    rw [map_sum] at hg
    change (chains X).d (n + 1) n
      (singularGenerator (s.comp (simplexAffine v)) (ULift.up 1)) = _ at hg
    rw [hg]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul]
    apply congrArg (fun x : (chains X).X n => ((-1 : Int) ^ i.val) • x)
    change singularGenerator
        (s.comp ((simplexAffine v).comp (simplexFace n i)))
          (ULift.up 1) =
      singularGenerator (s.comp (simplexAffine (v ∘ i.succAbove)))
        (ULift.up 1)
    rw [simplexAffine_face]
  exact LinearMap.congr_fun h c

theorem tupleRealization_affine {d e : Nat} (n : Nat)
    (v : Fin (d + 1) → simplex e) (s : C(simplex e, X))
    (c : orderedChains (simplex d) (n + 1)) :
    tupleRealization d n (s.comp (simplexAffine v)) c =
      tupleRealization e n s
        (orderedMap (n + 1) (simplexAffine v) c) := by
  have h : tupleRealization d n (s.comp (simplexAffine v)) =
      (tupleRealization e n s).comp
        (orderedMap (n + 1) (simplexAffine v)) := by
    apply Finsupp.lhom_ext
    intro w a
    change tupleRealization d n (s.comp (simplexAffine v))
        (Finsupp.single w a) =
      tupleRealization e n s
        (orderedMap (n + 1) (simplexAffine v) (Finsupp.single w a))
    rw [orderedMap_single, tupleRealization_single,
      tupleRealization_single]
    apply congrArg (fun x : (chains X).X n => a • x)
    change singularGenerator
        (s.comp ((simplexAffine v).comp (simplexAffine w)))
          (ULift.up 1) =
      singularGenerator
        (s.comp (simplexAffine ((simplexAffine v) ∘ w))) (ULift.up 1)
    rw [simplexAffine_comp]
    rfl
  exact LinearMap.congr_fun h c

theorem tupleRealization_small (U : I → Set X) (d n : Nat)
    (s : C(simplex d, X)) (hs : IntegralSmallSimplex U s)
    (c : orderedChains (simplex d) (n + 1)) :
    tupleRealization d n s c ∈ smallChains U n := by
  classical
  have hgen (v : Fin (n + 1) → simplex d) (a : Int) :
      tupleRealization d n s (Finsupp.single v a) ∈
        smallChains U n := by
    rw [tupleRealization_single]
    apply (smallChains U n).toAddSubgroup.zsmul_mem
    apply Submodule.subset_span
    refine ⟨⟨s.comp (simplexAffine v), ?_⟩, rfl⟩
    rcases hs with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact hi ⟨simplexAffine v z, rfl⟩
  rw [← Finsupp.sum_single c]
  change tupleRealization d n s
    (∑ v ∈ c.support, Finsupp.single v (c v)) ∈ smallChains U n
  rw [map_sum]
  apply Submodule.sum_mem
  intro v _
  exact hgen v (c v)

end Poincare.Topology
end 

end FzIntegralTupleRealization

noncomputable section FzIntegralSubdivision

/-!
# Barycentric subdivision of actual integral singular chains

The signed ordered operators are realized on each singular simplex.
Their prism, support bounds and geometric mesh control the actual iterates.
-/


section
open CategoryTheory
open scoped BigOperators Simplicial

universe u v

namespace Poincare.Topology

def barycentricSubdivision (X : Type u) [TopologicalSpace X] :
    chains X ⟶ chains X := by
  classical
  let R (n : Nat) (s : C(simplex n, X)) :=
    tupleRealization n n s
      (orderedSubdivision (simplexBarycenter n) (n + 1)
        (Finsupp.single (simplexVertices n) 1))
  let F (n : Nat) : (chains X).X n ⟶ (chains X).X n :=
    letI : MulAction Int ((chains X).X n) :=
      ((chains X).X n).isModule.toDistribMulAction.toMulAction
    ModuleCat.ofHom
      ((Finsupp.lsum (N := (chains X).X n) Int
        (fun s : C(simplex n, X) =>
          (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
            (M := (chains X).X n) (R n s))).comp
        (chainCoordinates X n).toLinearMap)
  have hF (n : Nat) (s : C(simplex n, X)) (a : ULift.{u} Int) :
      F n (singularGenerator s a) = a.down • R n s := by
    let : MulAction Int ((chains X).X n) :=
      ((chains X).X n).isModule.toDistribMulAction.toMulAction
    change (Finsupp.lsum (N := (chains X).X n) Int
      (fun t : C(simplex n, X) =>
        (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
          (M := (chains X).X n) (R n t)))
      (chainCoordinates X n (singularGenerator s a)) = _
    rw [chainCoordinates_generator, Finsupp.lsum_single,
      LinearMap.smulRight_apply]
    exact int_smul_eq_zsmul ((chains X).X n).isModule a.down _
  have hface (n : Nat) (s : C(simplex (n + 1), X)) (i : Fin (n + 2)) :
      R n (s.comp (simplexFace n i)) =
        tupleRealization (n + 1) n s
          (orderedSubdivision (simplexBarycenter (n + 1)) (n + 1)
            (Finsupp.single (simplexVertices (n + 1) ∘ i.succAbove) 1)) := by
    let w := simplexVertices (n + 1) ∘ i.succAbove
    have hw : simplexAffine w = simplexFace n i := by
      simpa only [w, simplexAffine_vertices, ContinuousMap.id_comp] using
        (simplexAffine_face (simplexVertices (n + 1)) i).symm
    have hb (k : Nat) (v : Fin (k + 1) → simplex n) :
        simplexAffine w (simplexBarycenter n k v) =
          simplexBarycenter (n + 1) k (simplexAffine w ∘ v) :=
      simplexAffine_barycenter w v
    have hvertex : simplexAffine w ∘ simplexVertices n = w := by
      funext j
      exact simplexAffine_vertex w j
    dsimp only [R]
    rw [← hw, tupleRealization_affine,
      orderedSubdivision_map (simplexBarycenter n)
        (simplexBarycenter (n + 1)) (simplexAffine w) hb,
      orderedMap_single, hvertex]
  have hunit (n : Nat) (s : C(simplex (n + 1), X)) :
      (chains X).d (n + 1) n
          (F (n + 1) (singularGenerator s (ULift.up 1))) =
        F n ((chains X).d (n + 1) n
          (singularGenerator s (ULift.up 1))) := by
    let ev : (coefficient.{u} ⟶ (chains X).X n) →+
        (chains X).X n :=
      { toFun := fun f => f (ULift.up 1)
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hd := congrArg ev (singularGenerator_boundary s)
    rw [map_sum] at hd
    change (chains X).d (n + 1) n
      (singularGenerator s (ULift.up 1)) = _ at hd
    rw [hF, one_smul, hd, map_sum]
    dsimp only [R]
    rw [tupleRealization_boundary, orderedSubdivision_boundary,
      orderedBoundary_single, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [map_zsmul]
    have hFi : F n (ev (singularGenerator (s.comp (simplexFace n i)))) =
        R n (s.comp (simplexFace n i)) := by
      change F n (singularGenerator (s.comp (simplexFace n i)) (ULift.up 1)) = _
      exact (hF n _ (ULift.up 1)).trans (one_zsmul _)
    exact congrArg (fun c : (chains X).X n => ((-1 : Int) ^ i.val) • c)
      ((hface n s i).symm.trans hFi.symm)
  refine { f := F, comm' := ?_ }
  intro i j hij
  change j + 1 = i at hij
  subst i
  apply SSet.chainComplex_hom_ext
  intro x
  obtain ⟨s, rfl⟩ :=
    ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋j + 1⦌)).symm.surjective x
  change (CategoryStruct.comp (singularGenerator s ) ( ((CategoryStruct.comp (F (j + 1) ) ( (chains X).d (j + 1) j))))) =
    (CategoryStruct.comp (singularGenerator s ) ( ((CategoryStruct.comp ((chains X).d (j + 1) j ) ( F j)))))
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  have ha : a = a.down • (ULift.up 1 : ULift.{u} Int) := by
    apply ULift.ext
    simp
  change (chains X).d (j + 1) j (F (j + 1) (singularGenerator s a)) =
    F j ((chains X).d (j + 1) j (singularGenerator s a))
  rw [ha]
  simp only [map_zsmul]
  exact congrArg (fun c : (chains X).X j => a.down • c) (hunit j s)

def subdivisionPrism (X : Type u) [TopologicalSpace X] :
    Homotopy (𝟙 (chains X)) (barycentricSubdivision X) := by
  classical
  let R (n : Nat) (s : C(simplex n, X)) :=
    tupleRealization n (n + 1) s
      (orderedPrism (simplexBarycenter n) (n + 1)
        (Finsupp.single (simplexVertices n) 1))
  let T (n : Nat) : (chains X).X n ⟶ (chains X).X (n + 1) :=
    letI : MulAction Int ((chains X).X (n + 1)) :=
      ((chains X).X (n + 1)).isModule.toDistribMulAction.toMulAction
    ModuleCat.ofHom
      ((Finsupp.lsum (N := (chains X).X (n + 1)) Int
        (fun s : C(simplex n, X) =>
          (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
            (M := (chains X).X (n + 1)) (R n s))).comp
        (chainCoordinates X n).toLinearMap)
  let P (i j : Nat) : (chains X).X i ⟶ (chains X).X j :=
    if h : i + 1 = j then (CategoryStruct.comp (T i ) ( eqToHom (congrArg (fun k => (chains X).X k) h)))
    else 0
  have hT (n : Nat) (s : C(simplex n, X)) (a : ULift.{u} Int) :
      T n (singularGenerator s a) = a.down • R n s := by
    let : MulAction Int ((chains X).X (n + 1)) :=
      ((chains X).X (n + 1)).isModule.toDistribMulAction.toMulAction
    change (Finsupp.lsum (N := (chains X).X (n + 1)) Int
      (fun t : C(simplex n, X) =>
        (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
          (M := (chains X).X (n + 1)) (R n t)))
      (chainCoordinates X n (singularGenerator s a)) = _
    rw [chainCoordinates_generator, Finsupp.lsum_single,
      LinearMap.smulRight_apply]
    exact int_smul_eq_zsmul ((chains X).X (n + 1)).isModule a.down _
  have hS (n : Nat) (s : C(simplex n, X)) :
      (barycentricSubdivision X).f n (singularGenerator s (ULift.up 1)) =
        tupleRealization n n s
          (orderedSubdivision (simplexBarycenter n) (n + 1)
            (Finsupp.single (simplexVertices n) 1)) := by
    let Q (t : C(simplex n, X)) :=
      tupleRealization n n t
        (orderedSubdivision (simplexBarycenter n) (n + 1)
          (Finsupp.single (simplexVertices n) 1))
    let : MulAction Int ((chains X).X n) :=
      ((chains X).X n).isModule.toDistribMulAction.toMulAction
    change (Finsupp.lsum (N := (chains X).X n) Int
      (fun t : C(simplex n, X) =>
        (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
          (M := (chains X).X n) (Q t)))
      (chainCoordinates X n (singularGenerator s (ULift.up 1))) = Q s
    rw [chainCoordinates_generator, Finsupp.lsum_single,
      LinearMap.smulRight_apply]
    exact (int_smul_eq_zsmul ((chains X).X n).isModule 1 _).trans (one_zsmul _)
  have hface (n : Nat) (s : C(simplex (n + 1), X)) (i : Fin (n + 2)) :
      R n (s.comp (simplexFace n i)) =
        tupleRealization (n + 1) (n + 1) s
          (orderedPrism (simplexBarycenter (n + 1)) (n + 1)
            (Finsupp.single (simplexVertices (n + 1) ∘ i.succAbove) 1)) := by
    let w := simplexVertices (n + 1) ∘ i.succAbove
    have hw : simplexAffine w = simplexFace n i := by
      simpa only [w, simplexAffine_vertices, ContinuousMap.id_comp] using
        (simplexAffine_face (simplexVertices (n + 1)) i).symm
    have hb (k : Nat) (v : Fin (k + 1) → simplex n) :
        simplexAffine w (simplexBarycenter n k v) =
          simplexBarycenter (n + 1) k (simplexAffine w ∘ v) :=
      simplexAffine_barycenter w v
    have hvertex : simplexAffine w ∘ simplexVertices n = w := by
      funext j
      exact simplexAffine_vertex w j
    dsimp only [R]
    rw [← hw, tupleRealization_affine,
      orderedPrism_map (simplexBarycenter n)
        (simplexBarycenter (n + 1)) (simplexAffine w) hb,
      orderedMap_single, hvertex]
  have hunit (n : Nat) (s : C(simplex n, X)) :
      singularGenerator s (ULift.up 1) =
        (dNext n P + prevD n P + (barycentricSubdivision X).f n)
          (singularGenerator s (ULift.up 1)) := by
    cases n with
    | zero =>
        have hzero : T 0 (singularGenerator s (ULift.up 1)) = 0 := by
          rw [hT]
          dsimp only [R]
          rw [orderedPrism_one _ (simplexBarycenter_one 0),
            LinearMap.zero_apply, map_zero]
          exact one_zsmul _
        rw [dNext_eq_zero P 0 (by simp),
          prevD_eq P (show (ComplexShape.down Nat).Rel 1 0 from rfl)]
        simp only [P, dif_pos rfl, eqToHom_refl, Category.comp_id]
        change singularGenerator s (ULift.up 1) =
          0 + (chains X).d 1 0 (T 0 (singularGenerator s (ULift.up 1))) +
            (barycentricSubdivision X).f 0 (singularGenerator s (ULift.up 1))
        rw [hzero, map_zero, zero_add, zero_add, hS]
        rw [orderedSubdivision_one _ (simplexBarycenter_one 0)]
        simp only [LinearMap.id_apply, tupleRealization_single,
          one_smul, simplexAffine_vertices, ContinuousMap.comp_id]
    | succ n =>
        let ev : (coefficient.{u} ⟶ (chains X).X n) →+
            (chains X).X n :=
          { toFun := fun f => f (ULift.up 1)
            map_zero' := rfl
            map_add' := fun _ _ => rfl }
        have hd := congrArg ev (singularGenerator_boundary s)
        rw [map_sum] at hd
        change (chains X).d (n + 1) n
          (singularGenerator s (ULift.up 1)) = _ at hd
        have htd : T n ((chains X).d (n + 1) n
            (singularGenerator s (ULift.up 1))) =
          tupleRealization (n + 1) (n + 1) s
            (orderedPrism (simplexBarycenter (n + 1)) (n + 1)
              (orderedBoundary (simplex (n + 1)) (n + 1)
                (Finsupp.single (simplexVertices (n + 1)) 1))) := by
          rw [hd, map_sum, orderedBoundary_single, map_sum, map_sum]
          apply Finset.sum_congr rfl
          intro i _
          simp only [map_zsmul]
          have hTi : T n (ev (singularGenerator (s.comp (simplexFace n i)))) =
              R n (s.comp (simplexFace n i)) := by
            change T n
              (singularGenerator (s.comp (simplexFace n i)) (ULift.up 1)) = _
            exact (hT n _ (ULift.up 1)).trans (one_zsmul _)
          exact congrArg (fun c : (chains X).X (n + 1) =>
            ((-1 : Int) ^ i.val) • c) (hTi.trans (hface n s i))
        have hpr := congrArg (tupleRealization (n + 1) (n + 1) s)
          (orderedPrism_boundary (simplexBarycenter (n + 1))
            (n + 1) (Finsupp.single (simplexVertices (n + 1)) 1))
        rw [map_add, map_sub, tupleRealization_single, one_smul,
          simplexAffine_vertices, ContinuousMap.comp_id] at hpr
        rw [dNext_eq P (show (ComplexShape.down Nat).Rel (n + 1) n from rfl),
          prevD_eq P (show (ComplexShape.down Nat).Rel (n + 2) (n + 1) from rfl)]
        simp only [P, dif_pos rfl, eqToHom_refl, Category.comp_id]
        change singularGenerator s (ULift.up 1) =
          T n ((chains X).d (n + 1) n (singularGenerator s (ULift.up 1))) +
            (chains X).d (n + 2) (n + 1)
              (T (n + 1) (singularGenerator s (ULift.up 1))) +
            (barycentricSubdivision X).f (n + 1)
              (singularGenerator s (ULift.up 1))
        rw [htd, hT, one_smul, hS]
        dsimp only [R]
        rw [tupleRealization_boundary]
        calc
          _ = _ := sub_eq_iff_eq_add.mp hpr.symm
          _ = _ := by abel
  refine { hom := P, zero := ?_, comm := ?_ }
  · intro i j hij
    exact dif_neg hij
  · intro n
    apply SSet.chainComplex_hom_ext
    intro x
    obtain ⟨s, rfl⟩ :=
      ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)).symm.surjective x
    change (CategoryStruct.comp (singularGenerator s ) ( 𝟙 ((chains X).X n))) =
      (CategoryStruct.comp (singularGenerator s ) (
        (dNext n P + prevD n P + (barycentricSubdivision X).f n)))
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    have ha : a = a.down • (ULift.up 1 : ULift.{u} Int) := by
      apply ULift.ext
      simp
    change singularGenerator s a =
      (dNext n P + prevD n P + (barycentricSubdivision X).f n)
        (singularGenerator s a)
    rw [ha]
    simp only [map_zsmul]
    exact congrArg (fun c : (chains X).X n => a.down • c) (hunit n s)

def subdivisionIterate (X : Type u) [TopologicalSpace X] (k : Nat) :
    chains X ⟶ chains X :=
  let S : CategoryTheory.End (chains X) :=
    CategoryTheory.End.of (barycentricSubdivision X)
  CategoryTheory.End.asHom (S ^ k)

def iteratedSubdivisionPrism (X : Type u) [TopologicalSpace X]
    (k : Nat) : Homotopy (𝟙 (chains X)) (subdivisionIterate X k) := by
  classical
  let S : CategoryTheory.End (chains X) :=
    CategoryTheory.End.of (barycentricSubdivision X)
  let T := subdivisionPrism X
  let P (k i j : Nat) :=
    ∑ r ∈ Finset.range k, (CategoryStruct.comp ((CategoryTheory.End.asHom (S ^ r)).f i ) ( T.hom i j))
  have hstep (r i : Nat) :
      (CategoryTheory.End.asHom (S ^ r)).f i =
        dNext i (fun a b => (CategoryStruct.comp ((CategoryTheory.End.asHom (S ^ r)).f a ) ( T.hom a b))) +
        prevD i (fun a b => (CategoryStruct.comp ((CategoryTheory.End.asHom (S ^ r)).f a ) ( T.hom a b))) +
        (CategoryTheory.End.asHom (S ^ (r + 1))).f i := by
    have h := (T.compLeft (CategoryTheory.End.asHom (S ^ r))).comm i
    dsimp only [Homotopy.compLeft] at h
    simpa only [Category.comp_id, pow_succ',
      CategoryTheory.End.mul_def, S, CategoryTheory.End.of, CategoryTheory.End.asHom] using h
  have hc (r i : Nat) : 𝟙 ((chains X).X i) =
      dNext i (P r) + prevD i (P r) + (CategoryTheory.End.asHom (S ^ r)).f i := by
    induction r with
    | zero =>
        have hP : P 0 = 0 := by
          funext a b
          exact Finset.sum_range_zero _
        rw [hP, map_zero, map_zero, zero_add, zero_add]
        rfl
    | succ r ih =>
        have hP : P (r + 1) = P r +
            (fun a b => (CategoryStruct.comp ((CategoryTheory.End.asHom (S ^ r)).f a ) ( T.hom a b))) := by
          funext a b
          exact Finset.sum_range_succ _ r
        rw [hP, map_add, map_add]
        calc
          _ = _ := ih
          _ = _ := by rw [hstep r i]; abel
  refine { hom := P k, zero := ?_, comm := hc k }
  intro i j hij
  dsimp only [P]
  apply Finset.sum_eq_zero
  intro r _
  rw [T.zero i j hij, CategoryTheory.Limits.comp_zero]

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {I : Type v}

theorem subdivision_small (U : I → Set X) (n : Nat)
    (c : (chains X).X n) (hc : c ∈ smallChains U n) :
    (barycentricSubdivision X).f n c ∈ smallChains U n := by
  have hle : smallChains U n ≤
      (smallChains U n).comap ((barycentricSubdivision X).f n).hom := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s, rfl⟩
    change (barycentricSubdivision X).f n
      (singularGenerator s.val (ULift.up 1)) ∈ smallChains U n
    have hS : (barycentricSubdivision X).f n
        (singularGenerator s.val (ULift.up 1)) =
      tupleRealization n n s.val
        (orderedSubdivision (simplexBarycenter n) (n + 1)
          (Finsupp.single (simplexVertices n) 1)) := by
      let Q (t : C(simplex n, X)) :=
        tupleRealization n n t
          (orderedSubdivision (simplexBarycenter n) (n + 1)
            (Finsupp.single (simplexVertices n) 1))
      let : MulAction Int ((chains X).X n) :=
        ((chains X).X n).isModule.toDistribMulAction.toMulAction
      change (Finsupp.lsum (N := (chains X).X n) Int
        (fun t : C(simplex n, X) =>
          (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
            (M := (chains X).X n) (Q t)))
        (chainCoordinates X n (singularGenerator s.val (ULift.up 1))) = Q s.val
      rw [chainCoordinates_generator, Finsupp.lsum_single,
        LinearMap.smulRight_apply]
      exact (int_smul_eq_zsmul ((chains X).X n).isModule 1 _).trans (one_zsmul _)
    rw [hS]
    exact tupleRealization_small U n n s.val s.property _
  exact hle hc

theorem iteratedSubdivisionPrism_small (U : I → Set X) (k i j : Nat)
    (c : (chains X).X i) (hc : c ∈ smallChains U i) :
    (iteratedSubdivisionPrism X k).hom i j c ∈ smallChains U j := by
  let S : CategoryTheory.End (chains X) :=
    CategoryTheory.End.of (barycentricSubdivision X)
  have hpow (r n : Nat) (c : (chains X).X n)
      (hc : c ∈ smallChains U n) :
      (CategoryTheory.End.asHom (S ^ r)).f n c ∈ smallChains U n := by
    induction r with
    | zero => simpa using hc
    | succ r ih =>
        rw [pow_succ', CategoryTheory.End.mul_def]
        exact subdivision_small U n _ ih
  have hT (a b : Nat) (c : (chains X).X a)
      (hc : c ∈ smallChains U a) :
      (subdivisionPrism X).hom a b c ∈ smallChains U b := by
    by_cases hab : a + 1 = b
    · subst b
      have hle : smallChains U a ≤ (smallChains U (a + 1)).comap
          ((subdivisionPrism X).hom a (a + 1)).hom := by
        apply Submodule.span_le.mpr
        rintro _ ⟨s, rfl⟩
        change (subdivisionPrism X).hom a (a + 1)
          (singularGenerator s.val (ULift.up 1)) ∈ smallChains U (a + 1)
        have hgen : (subdivisionPrism X).hom a (a + 1)
            (singularGenerator s.val (ULift.up 1)) =
          tupleRealization a (a + 1) s.val
            (orderedPrism (simplexBarycenter a) (a + 1)
              (Finsupp.single (simplexVertices a) 1)) := by
          let Q (t : C(simplex a, X)) :=
            tupleRealization a (a + 1) t
              (orderedPrism (simplexBarycenter a) (a + 1)
                (Finsupp.single (simplexVertices a) 1))
          let : MulAction Int ((chains X).X (a + 1)) :=
            ((chains X).X (a + 1)).isModule.toDistribMulAction.toMulAction
          simp only [subdivisionPrism, dif_pos rfl, eqToHom_refl]
          change (Finsupp.lsum (N := (chains X).X (a + 1)) Int
            (fun t : C(simplex a, X) =>
              (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
                (M := (chains X).X (a + 1)) (Q t)))
            (chainCoordinates X a (singularGenerator s.val (ULift.up 1))) = Q s.val
          rw [chainCoordinates_generator, Finsupp.lsum_single,
            LinearMap.smulRight_apply]
          exact (int_smul_eq_zsmul ((chains X).X (a + 1)).isModule 1 _).trans (one_zsmul _)
        rw [hgen]
        exact tupleRealization_small U a (a + 1) s.val s.property _
      exact hle hc
    · rw [(subdivisionPrism X).zero a b hab]
      exact (smallChains U b).zero_mem
  change ((∑ r ∈ Finset.range k,
    (CategoryStruct.comp ((CategoryTheory.End.asHom (S ^ r)).f i ) ( (subdivisionPrism X).hom i j))).hom) c ∈ _
  rw [ModuleCat.hom_sum, LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro r _
  exact hT i j _ (hpow r i c hc)

theorem _subdivision_eventually_small (U : I → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcover : (⋃ i, U i) = Set.univ)
    (n : Nat) (c : (chains X).X n) :
    ∃ k : Nat, (subdivisionIterate X k).f n c ∈ smallChains U n := by
  let S : CategoryTheory.End (chains X) :=
    CategoryTheory.End.of (barycentricSubdivision X)
  have hS (m : Nat) (s : C(simplex m, X)) :
      (barycentricSubdivision X).f m (singularGenerator s (ULift.up 1)) =
        tupleRealization m m s
          (orderedSubdivision (simplexBarycenter m) (m + 1)
            (Finsupp.single (simplexVertices m) 1)) := by
    let Q (t : C(simplex m, X)) :=
      tupleRealization m m t
        (orderedSubdivision (simplexBarycenter m) (m + 1)
          (Finsupp.single (simplexVertices m) 1))
    let : MulAction Int ((chains X).X m) :=
      ((chains X).X m).isModule.toDistribMulAction.toMulAction
    change (Finsupp.lsum (N := (chains X).X m) Int
      (fun t : C(simplex m, X) =>
        (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
          (M := (chains X).X m) (Q t)))
      (chainCoordinates X m (singularGenerator s (ULift.up 1))) = Q s
    rw [chainCoordinates_generator, Finsupp.lsum_single,
      LinearMap.smulRight_apply]
    exact (int_smul_eq_zsmul ((chains X).X m).isModule 1 _).trans (one_zsmul _)
  -- This identifies the actual chain-map iterate with the geometric ordered iterate.
  have hreal (d m : Nat) (s : C(simplex d, X))
      (b : orderedChains (simplex d) (m + 1)) :
      (barycentricSubdivision X).f m (tupleRealization d m s b) =
        tupleRealization d m s
          (orderedSubdivision (simplexBarycenter d) (m + 1) b) := by
    have he : ((barycentricSubdivision X).f m).hom.comp
          (tupleRealization d m s) =
        (tupleRealization d m s).comp
          (orderedSubdivision (simplexBarycenter d) (m + 1)) := by
      apply Finsupp.lhom_ext'
      intro w
      apply LinearMap.ext_ring
      change (barycentricSubdivision X).f m
          (tupleRealization d m s (Finsupp.single w 1)) =
        tupleRealization d m s
          (orderedSubdivision (simplexBarycenter d) (m + 1)
            (Finsupp.single w 1))
      have hb (k : Nat) (v : Fin (k + 1) → simplex m) :
          simplexAffine w (simplexBarycenter m k v) =
            simplexBarycenter d k (simplexAffine w ∘ v) :=
        simplexAffine_barycenter w v
      have hvertex : simplexAffine w ∘ simplexVertices m = w := by
        funext i
        exact simplexAffine_vertex w i
      rw [tupleRealization_single, one_smul, hS,
        tupleRealization_affine,
        orderedSubdivision_map (simplexBarycenter m)
          (simplexBarycenter d) (simplexAffine w) hb,
        orderedMap_single, hvertex]
    exact LinearMap.congr_fun he b
  have hiter (r d m : Nat) (s : C(simplex d, X))
      (b : orderedChains (simplex d) (m + 1)) :
      (CategoryTheory.End.asHom (S ^ r)).f m (tupleRealization d m s b) =
        tupleRealization d m s
          ((orderedSubdivision (simplexBarycenter d) (m + 1) ^ r) b) := by
    induction r with
    | zero => rfl
    | succ r ih =>
        rw [pow_succ', CategoryTheory.End.mul_def]
        change (barycentricSubdivision X).f m
            ((CategoryTheory.End.asHom (S ^ r)).f m (tupleRealization d m s b)) = _
        rw [ih, hreal, pow_succ', Module.End.mul_apply]
  have hpow (r m : Nat) (b : (chains X).X m)
      (hb : b ∈ smallChains U m) :
      (CategoryTheory.End.asHom (S ^ r)).f m b ∈ smallChains U m := by
    induction r with
    | zero => simpa using hb
    | succ r ih =>
        rw [pow_succ', CategoryTheory.End.mul_def]
        exact subdivision_small U m _ ih
  have hgen (s : C(simplex n, X)) :
      ∃ r : Nat, (CategoryTheory.End.asHom (S ^ r)).f n
        (singularGenerator s (ULift.up 1)) ∈ smallChains U n := by
    cases n with
    | zero =>
        have hx : s (simplexVertices 0 0) ∈ ⋃ i, U i := by
          rw [hcover]
          exact Set.mem_univ _
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
        have hs : IntegralSmallSimplex U s := by
          refine ⟨i, ?_⟩
          rintro _ ⟨z, rfl⟩
          simpa only [Subsingleton.elim z (simplexVertices 0 0)] using hi
        refine ⟨0, ?_⟩
        change singularGenerator s (ULift.up 1) ∈ smallChains U 0
        exact Submodule.subset_span ⟨⟨s, hs⟩, rfl⟩
    | succ m =>
        let V : I → Set (simplex (m + 1)) := fun i => s ⁻¹' U i
        have hV : ∀ i, IsOpen (V i) := fun i => (hU i).preimage s.continuous
        have hVc : Set.univ ⊆ ⋃ i, V i := by
          intro z _
          have hz : s z ∈ ⋃ i, U i := by rw [hcover]; exact Set.mem_univ _
          obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
          exact Set.mem_iUnion.mpr ⟨i, hi⟩
        obtain ⟨δ, hδ, hball⟩ :=
          lebesgue_number_lemma_of_metric (s := Set.univ) isCompact_univ hV hVc
        let q : Real := ((m + 1 : Nat) : Real) / (((m + 1 : Nat) : Real) + 1)
        have hq0 : 0 ≤ q := by dsimp only [q]; positivity
        have hq1 : q < 1 := by
          dsimp only [q]
          rw [div_lt_one (by positivity)]
          exact lt_add_one _
        have hlim : ∀ᶠ r in Filter.atTop, q ^ r < δ :=
          (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).eventually (gt_mem_nhds hδ)
        obtain ⟨r, hr⟩ := hlim.exists
        let b := (orderedSubdivision (simplexBarycenter (m + 1))
          (m + 2) ^ r) (Finsupp.single (simplexVertices (m + 1)) 1)
        have hvertices (i j : Fin (m + 2)) :
            dist (simplexVertices (m + 1) i)
              (simplexVertices (m + 1) j) ≤ 1 := by
          exact (Metric.dist_le_diam_of_mem
            (isCompact_stdSimplex Real (Fin (m + 2))).isBounded
            (simplexVertices (m + 1) i).property
            (simplexVertices (m + 1) j).property).trans diam_stdSimplex_le
        have hsmall (w : Fin (m + 2) → simplex (m + 1)) (hw : w ∈ b.support) :
            IntegralSmallSimplex U (s.comp (simplexAffine w)) := by
          have hmesh : ∀ i j, dist (w i) (w j) ≤ q ^ r := by
            simpa only [q, mul_one] using
              simplexSubdivision_iterate_mesh r (simplexVertices (m + 1))
                1 zero_le_one hvertices w hw
          obtain ⟨i, hi⟩ := hball (w 0) (Set.mem_univ _)
          refine ⟨i, ?_⟩
          rintro _ ⟨z, rfl⟩
          apply hi
          change dist (simplexAffine w z) (w 0) < δ
          have hd := simplexAffine_dist_le w (q ^ r) (pow_nonneg hq0 r)
            hmesh z (simplexVertices (m + 1) 0)
          rw [simplexAffine_vertex] at hd
          exact hd.trans_lt hr
        have hbase : tupleRealization (m + 1) (m + 1) s
            (Finsupp.single (simplexVertices (m + 1)) 1) =
              singularGenerator s (ULift.up 1) := by
          rw [tupleRealization_single, one_smul,
            simplexAffine_vertices, ContinuousMap.comp_id]
        refine ⟨r, ?_⟩
        rw [← hbase, hiter]
        change tupleRealization (m + 1) (m + 1) s b ∈ smallChains U (m + 1)
        rw [← Finsupp.sum_single b]
        change tupleRealization (m + 1) (m + 1) s
          (∑ w ∈ b.support, Finsupp.single w (b w)) ∈ smallChains U (m + 1)
        rw [map_sum]
        apply Submodule.sum_mem
        intro w hw
        rw [tupleRealization_single]
        apply (smallChains U (m + 1)).toAddSubgroup.zsmul_mem
        exact Submodule.subset_span ⟨⟨_, hsmall w hw⟩, rfl⟩
  choose count hcount using hgen
  let k := (chainCoordinates X n c).support.sup count
  refine ⟨k, ?_⟩
  change (CategoryTheory.End.asHom (S ^ k)).f n c ∈ smallChains U n
  rw [_chain_finite_representation n c, map_sum]
  apply Submodule.sum_mem
  intro s hs
  let a := chainCoordinates X n c s
  have ha : a = a.down • (ULift.up 1 : ULift.{u} Int) := by
    apply ULift.ext
    simp
  change (CategoryTheory.End.asHom (S ^ k)).f n (singularGenerator s a) ∈ _
  rw [ha]
  simp only [map_zsmul]
  apply (smallChains U n).toAddSubgroup.zsmul_mem
  have hle : count s ≤ k := Finset.le_sup hs
  have hk : k = (k - count s) + count s := (Nat.sub_add_cancel hle).symm
  rw [hk, pow_add, CategoryTheory.End.mul_def]
  exact hpow (k - count s) n _ (hcount s)

end Poincare.Topology
end 

end FzIntegralSubdivision

noncomputable section FzIntegralSmallHomology

/-!
# Small chains compute integral singular homology

The proof works with elements of the actual cycle and homology modules.
Subdivision provides small representatives, and the subdivision prism turns
an ambient bounding chain into a small bounding chain. This includes degree zero.
-/


section
open CategoryTheory Limits

universe u v

namespace Poincare.Topology

private theorem homologyπ_eq_zero_iff
    (K : ChainComplex (ModuleCat.{u} Int) Nat) (n : Nat) (z : K.cycles n) :
    K.homologyπ n z = 0 ↔
      ∃ b : K.X (n + 1), K.d (n + 1) n b = K.iCycles n z := by
  let T := ShortComplex.mk (K.toCycles (n + 1) n) (K.homologyπ n)
    (K.toCycles_comp_homologyπ (n + 1) n)
  have hT : T.Exact := T.exact_of_g_is_cokernel
    (K.homologyIsCokernel (n + 1) n (by simp))
  constructor
  · intro hz
    obtain ⟨b, hb⟩ := (ShortComplex.moduleCat_exact_iff T).mp hT z hz
    refine ⟨b, ?_⟩
    have he := congrArg (K.iCycles n) hb
    simpa only [T, ← ConcreteCategory.comp_apply, HomologicalComplex.toCycles_i] using he
  · rintro ⟨b, hb⟩
    have hb' : K.toCycles (n + 1) n b = z := by
      apply (ModuleCat.mono_iff_injective (K.iCycles n)).mp inferInstance
      simpa only [← ConcreteCategory.comp_apply, HomologicalComplex.toCycles_i] using hb
    rw [← hb']
    exact congrArg (fun q => q b) (K.toCycles_comp_homologyπ (n + 1) n)

private theorem small_boundary
    {X : Type u} [TopologicalSpace X] {I : Type v}
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = Set.univ) (n : Nat)
    (c : (chains X).X n)
    (hc : (chains X).d n (n - 1) c = 0)
    (hsmall : c ∈ smallChains U n)
    (b : (chains X).X (n + 1))
    (hb : (chains X).d (n + 1) n b = c) :
    ∃ b' : (chains X).X (n + 1),
      b' ∈ smallChains U (n + 1) ∧
      (chains X).d (n + 1) n b' = c := by
  obtain ⟨k, hk⟩ := _subdivision_eventually_small U hU hcover (n + 1) b
  let K := chains X
  let S := subdivisionIterate X k
  let H := iteratedSubdivisionPrism X k
  refine ⟨S.f (n + 1) b + H.hom n (n + 1) c,
    (smallChains U (n + 1)).add_mem hk
      (iteratedSubdivisionPrism_small U k n (n + 1) c hsmall), ?_⟩
  have hbS : K.d (n + 1) n (S.f (n + 1) b) = S.f n c := by
    have he := congrArg (fun q => q b) (S.comm (n + 1) n)
    change K.d (n + 1) n (S.f (n + 1) b) = S.f n (K.d (n + 1) n b) at he
    rw [hb] at he
    exact he
  rw [map_add, hbS]
  have he := congrArg (fun q => q c) (H.comm n)
  rw [HomologicalComplex.id_f] at he
  cases n with
  | zero =>
      rw [dNext_eq_zero H.hom 0 (by simp),
        prevD_eq H.hom (show (ComplexShape.down Nat).Rel 1 0 from rfl)] at he
      change c = 0 + K.d 1 0 (H.hom 0 1 c) + S.f 0 c at he
      rw [zero_add] at he
      exact (add_comm _ _).trans he.symm
  | succ m =>
      rw [dNext_eq H.hom (show (ComplexShape.down Nat).Rel (m + 1) m from rfl),
        prevD_eq H.hom (show (ComplexShape.down Nat).Rel (m + 2) (m + 1) from rfl)] at he
      change c = H.hom m (m + 1) (K.d (m + 1) m c) +
        K.d (m + 2) (m + 1) (H.hom (m + 1) (m + 2) c) + S.f (m + 1) c at he
      have hc' : K.d (m + 1) m c = 0 := by simpa using hc
      rw [hc', map_zero, zero_add] at he
      exact (add_comm _ _).trans he.symm

variable {X : Type u} [TopologicalSpace X] {I : Type v}

/-- The inclusion of small integral chains induces an isomorphism in every degree. -/
theorem smallChainInclusion_homology_isIso
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = Set.univ) (n : Nat) :
    IsIso (HomologicalComplex.homologyMap (smallChainInclusion U) n) := by
  let K := chains X
  let L := smallChainComplex U
  let f := smallChainInclusion U
  have hi (z : L.cycles n) :
      K.iCycles n (HomologicalComplex.cyclesMap f n z) =
        f.f n (L.iCycles n z) := by
    exact congrArg (fun q => q z) (HomologicalComplex.cyclesMap_i f n)
  have hπ (z : L.cycles n) :
      K.homologyπ n (HomologicalComplex.cyclesMap f n z) =
        HomologicalComplex.homologyMap f n (L.homologyπ n z) := by
    exact (congrArg (fun q => q z)
      (HomologicalComplex.homologyπ_naturality (φ := f) (i := n))).symm
  have hinj : Function.Injective (HomologicalComplex.homologyMap f n) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro y hy
    obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective (L.homologyπ n)).mp inferInstance y
    have hz0 : K.homologyπ n (HomologicalComplex.cyclesMap f n z) = 0 := by
      rw [hπ, hz, hy]
    obtain ⟨b, hb⟩ := (homologyπ_eq_zero_iff K n _).mp hz0
    rw [hi] at hb
    let c := L.iCycles n z
    have hc : K.d n (n - 1) (f.f n c) = 0 := by
      have he := congrArg (fun q => q c) (f.comm n (n - 1))
      change K.d n (n - 1) (f.f n c) = f.f (n - 1) (L.d n (n - 1) c) at he
      have hcz : L.d n (n - 1) c = 0 :=
        congrArg (fun q => q z) (L.iCycles_d n (n - 1))
      rw [hcz, map_zero] at he
      exact he
    obtain ⟨b', hb'small, hb'⟩ := small_boundary U hU hcover n
      (f.f n c) hc c.property b hb
    have hzsmall : L.homologyπ n z = 0 := by
      apply (homologyπ_eq_zero_iff L n z).mpr
      refine ⟨⟨b', hb'small⟩, ?_⟩
      apply Subtype.ext
      exact hb'
    exact hz.symm.trans hzsmall
  have hsurj : Function.Surjective (HomologicalComplex.homologyMap f n) := by
    intro y
    obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ n)).mp inferInstance y
    obtain ⟨k, hk⟩ := _subdivision_eventually_small U hU hcover n (K.iCycles n z)
    let S := subdivisionIterate X k
    let z' := HomologicalComplex.cyclesMap S n z
    have hi' : K.iCycles n z' = S.f n (K.iCycles n z) :=
      congrArg (fun q => q z) (HomologicalComplex.cyclesMap_i S n)
    let c : L.X n := ⟨K.iCycles n z', by rw [hi']; exact hk⟩
    have hc : (L.sc n).g c = 0 := by
      apply Subtype.ext
      exact congrArg (fun q => q z') (K.iCycles_d n ((ComplexShape.down Nat).next n))
    let w : L.cycles n := (L.sc n).cyclesMk c hc
    have hw : L.iCycles n w = c := (L.sc n).i_cyclesMk c hc
    have hwmap : HomologicalComplex.cyclesMap f n w = z' := by
      apply (ModuleCat.mono_iff_injective (K.iCycles n)).mp inferInstance
      rw [hi, hw]
      rfl
    refine ⟨L.homologyπ n w, ?_⟩
    rw [← hπ, hwmap]
    have hS : HomologicalComplex.homologyMap S n = 𝟙 _ := by
      simpa only [HomologicalComplex.homologyMap_id] using
        (iteratedSubdivisionPrism X k).homologyMap_eq n |>.symm
    have he := congrArg (fun q => q z)
      (HomologicalComplex.homologyπ_naturality (φ := S) (i := n))
    rw [hS] at he
    exact he.symm.trans hz
  let : Mono (HomologicalComplex.homologyMap f n) :=
    (ModuleCat.mono_iff_injective _).mpr hinj
  let : Epi (HomologicalComplex.homologyMap f n) :=
    (ModuleCat.epi_iff_surjective _).mpr hsurj
  exact isIso_of_mono_of_epi _

/-- Small chains and all singular chains have the same integral homology. -/
theorem smallChainInclusion_quasiIso
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = Set.univ) :
    QuasiIso (smallChainInclusion U) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact smallChainInclusion_homology_isIso U hU hcover n

end Poincare.Topology
end 

end FzIntegralSmallHomology

noncomputable section FzIntegralSmallRelativeChains

/-!
# Small relative integral chains

The small chains of a pair are the cokernel of the restricted-cover subspace
inclusion. The canonical map to relative singular chains is a quasi-isomorphism.
-/


section
open CategoryTheory Limits

universe u v

namespace Poincare.Topology

variable {X : Type u} [TopologicalSpace X] {I : Type v}

private theorem subspaceChains_small (U : I → Set X) (A : Set X)
    (n : Nat) (c : (chains A).X n)
    (hc : c ∈ smallChains (fun i => (Subtype.val : A → X) ⁻¹' U i) n) :
    (subspaceChains A).f n c ∈ smallChains U n := by
  let V : I → Set A := fun i => (Subtype.val : A → X) ⁻¹' U i
  have hle : smallChains V n ≤
      (smallChains U n).comap ((subspaceChains A).f n).hom := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s, rfl⟩
    let v : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
    have he := congrArg (fun q => q (ULift.up 1)) (singularGenerator_map s.val v)
    change (subspaceChains A).f n (singularGenerator s.val (ULift.up 1)) =
      singularGenerator (v.comp s.val) (ULift.up 1) at he
    change (subspaceChains A).f n (singularGenerator s.val (ULift.up 1))
      ∈ smallChains U n
    rw [he]
    apply Submodule.subset_span
    refine ⟨⟨v.comp s.val, ?_⟩, rfl⟩
    obtain ⟨i, hi⟩ := s.property
    refine ⟨i, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact hi ⟨z, rfl⟩
  exact hle hc

/-- The subspace-chain inclusion restricted to small chains. -/
def smallSubspaceChains (U : I → Set X) (A : Set X) :
    smallChainComplex (fun i => (Subtype.val : A → X) ⁻¹' U i) ⟶
      smallChainComplex U where
  f n := by
    let V : I → Set A := fun i => (Subtype.val : A → X) ⁻¹' U i
    letI : Module Int (smallChains V n) := (smallChains V n).module
    letI : Module Int (smallChains U n) := (smallChains U n).module
    exact ModuleCat.ofHom (LinearMap.codRestrict (smallChains U n)
      (((subspaceChains A).f n).hom.domRestrict (smallChains V n))
      (fun c => subspaceChains_small U A n c.val c.property))
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    apply Subtype.ext
    exact congrArg (fun q => q c.val) ((subspaceChains A).comm i j)

theorem smallSubspaceChains_inclusion (U : I → Set X) (A : Set X) :
    (CategoryStruct.comp (smallSubspaceChains U A ) ( smallChainInclusion U)) =
      (CategoryStruct.comp (smallChainInclusion (fun i => (Subtype.val : A → X) ⁻¹' U i) ) (
        subspaceChains A)) := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  rfl

theorem smallSubspaceChains_mono (U : I → Set X) (A : Set X) :
    Mono (smallSubspaceChains U A) := by
  let : Mono (subspaceChains A) := subspaceChains_mono A
  apply HomologicalComplex.mono_of_mono_f
  intro n
  apply (ModuleCat.mono_iff_injective _).mpr
  intro a b h
  apply Subtype.ext
  apply (ModuleCat.mono_iff_injective ((subspaceChains A).f n)).mp inferInstance
  exact congrArg Subtype.val h

/-- The actual cokernel complex of small chains of the subspace. -/
abbrev smallRelativeChains (U : I → Set X) (A : Set X) :
    ChainComplex (ModuleCat.{u} Int) Nat :=
  cokernel (smallSubspaceChains U A)

abbrev smallRelativeProjection (U : I → Set X) (A : Set X) :
    smallChainComplex U ⟶ smallRelativeChains U A :=
  cokernel.π (smallSubspaceChains U A)

/-- The canonical relative comparison induced by the two small-chain inclusions. -/
def smallRelativeComparison (U : I → Set X) (A : Set X) :
    smallRelativeChains U A ⟶ relativeChains A :=
  cokernel.map (smallSubspaceChains U A) (subspaceChains A)
    (smallChainInclusion (fun i => (Subtype.val : A → X) ⁻¹' U i))
    (smallChainInclusion U) (smallSubspaceChains_inclusion U A)

theorem smallRelativeComparison_projection (U : I → Set X) (A : Set X) :
    (CategoryStruct.comp (smallRelativeProjection U A ) ( smallRelativeComparison U A)) =
      (CategoryStruct.comp (smallChainInclusion U ) ( relativeProjection A)) :=
  cokernel.π_desc _ _ _

/-- Small relative chains compute relative integral homology for every open cover. -/
theorem smallRelativeComparison_quasiIso
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = Set.univ) (A : Set X) :
    QuasiIso (smallRelativeComparison U A) := by
  let V : I → Set A := fun i => (Subtype.val : A → X) ⁻¹' U i
  have hV : ∀ i, IsOpen (V i) := fun i => (hU i).preimage continuous_subtype_val
  have hcoverV : (⋃ i, V i) = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro a
    have ha : a.val ∈ ⋃ i, U i := by rw [hcover]; exact Set.mem_univ _
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  let S := ShortComplex.cokernelSequence (smallSubspaceChains U A)
  have hS : S.ShortExact :=
    { exact := ShortComplex.cokernelSequence_exact _
      mono_f := smallSubspaceChains_mono U A }
  let φ : S ⟶ pairSequence A :=
    { τ₁ := smallChainInclusion V
      τ₂ := smallChainInclusion U
      τ₃ := smallRelativeComparison U A
      comm₁₂ := smallSubspaceChains_inclusion U A
      comm₂₃ := (smallRelativeComparison_projection U A).symm }
  exact HomologicalComplex.HomologySequence.quasiIso_τ₃ φ hS
    (pairSequence_shortExact A)
    (smallChainInclusion_quasiIso V hV hcoverV)
    (smallChainInclusion_quasiIso U hU hcover)

theorem smallRelativeComparison_homology_isIso
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = Set.univ) (A : Set X) (n : Nat) :
    IsIso (HomologicalComplex.homologyMap (smallRelativeComparison U A) n) := by
  let := smallRelativeComparison_quasiIso U hU hcover A
  infer_instance

end Poincare.Topology
end 

end FzIntegralSmallRelativeChains

noncomputable section FzIntegralExcision

/-!
# Integral singular excision for an open cover

The map of pairs `(B, A intersect B) -> (X, A)` induces an isomorphism when
the two open subspaces cover `X`. The proof identifies its small-chain factor
as a degreewise cokernel isomorphism using singular-simplex support.
-/


section
open CategoryTheory Limits

universe u

namespace Poincare.Topology

private theorem cokernelMap_isIso
    {K₁ K₂ L₁ L₂ : ChainComplex (ModuleCat.{u} Int) Nat}
    (f : K₁ ⟶ K₂) (g : L₁ ⟶ L₂) (p : K₁ ⟶ L₁) (q : K₂ ⟶ L₂)
    (w : (CategoryStruct.comp (f ) ( q)) = (CategoryStruct.comp (p ) ( g)))
    (hspan : ∀ (n : Nat) (d : L₂.X n),
      ∃ (b : K₂.X n) (c : L₁.X n), q.f n b + g.f n c = d)
    (hinter : ∀ (n : Nat) (b : K₂.X n),
      q.f n b ∈ LinearMap.range (g.f n).hom → b ∈ LinearMap.range (f.f n).hom) :
    IsIso (cokernel.map f g p q w) := by
  let r := cokernel.map f g p q w
  let πf := cokernel.π f
  let πg := cokernel.π g
  have hπ (n : Nat) : (CategoryStruct.comp (πf.f n ) ( r.f n)) = (CategoryStruct.comp (q.f n ) ( πg.f n)) :=
    congrArg (fun k => k.f n) (cokernel.π_desc f ((CategoryStruct.comp (q ) ( cokernel.π g))) _)
  have hker {C D : ChainComplex (ModuleCat.{u} Int) Nat} (k : C ⟶ D)
      (n : Nat) (d : D.X n) :
      (cokernel.π k).f n d = 0 ↔ d ∈ LinearMap.range (k.f n).hom := by
    constructor
    · intro hd
      exact (ShortComplex.moduleCat_exact_iff _).mp
        ((ShortComplex.cokernelSequence_exact k).map
          (HomologicalComplex.eval (ModuleCat.{u} Int) (ComplexShape.down Nat) n)) d hd
    · rintro ⟨c, rfl⟩
      exact congrArg (fun h => h.f n c) (cokernel.condition k)
  have hdeg (n : Nat) : IsIso (r.f n) := by
    have hinj : Function.Injective (r.f n) := by
      apply (injective_iff_map_eq_zero _).mpr
      intro y hy
      obtain ⟨b, hb⟩ := (ModuleCat.epi_iff_surjective (πf.f n)).mp inferInstance y
      have hqb : πg.f n (q.f n b) = 0 := by
        have he := congrArg (fun k => k b) (hπ n)
        change r.f n (πf.f n b) = πg.f n (q.f n b) at he
        exact he.symm.trans (by rw [hb]; exact hy)
      exact hb.symm.trans ((hker f n b).mpr (hinter n b ((hker g n _).mp hqb)))
    have hsurj : Function.Surjective (r.f n) := by
      intro y
      obtain ⟨d, hd⟩ := (ModuleCat.epi_iff_surjective (πg.f n)).mp inferInstance y
      obtain ⟨b, c, hbc⟩ := hspan n d
      refine ⟨πf.f n b, ?_⟩
      calc
        r.f n (πf.f n b) = πg.f n (q.f n b) :=
          congrArg (fun k => k b) (hπ n)
        _ = πg.f n (q.f n b + g.f n c) := by
          rw [map_add, (hker g n _).mpr ⟨c, rfl⟩, add_zero]
        _ = y := by rw [hbc, hd]
    let : Mono (r.f n) := (ModuleCat.mono_iff_injective _).mpr hinj
    let : Epi (r.f n) := (ModuleCat.epi_iff_surjective _).mpr hsurj
    exact isIso_of_mono_of_epi _
  let := hdeg
  exact HomologicalComplex.Hom.isIso_of_components _

variable {X : Type u} [TopologicalSpace X]

/-- The canonical excision map for a two-member open cover is an integral
homology isomorphism, including degree zero. -/
theorem _open_cover_excision
    (A B : Set X) (hA : IsOpen A) (hB : IsOpen B)
    (hcover : A ∪ B = Set.univ) (n : Nat) :
    IsIso (HomologicalComplex.homologyMap
      (relativeMap (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
        (A := (Subtype.val : B → X) ⁻¹' A) (B := A) (fun _ hb => hb)) n) := by
  let U : Bool → Set X := fun b => if b then A else B
  let UA : Bool → Set A := fun b => (Subtype.val : A → X) ⁻¹' U b
  let UB : Bool → Set B := fun b => (Subtype.val : B → X) ⁻¹' U b
  let AB : Set B := (Subtype.val : B → X) ⁻¹' A
  have hUA : UA true = Set.univ := by
    ext a
    exact ⟨fun _ => Set.mem_univ _, fun _ => a.property⟩
  have hUB : UB false = Set.univ := by
    ext b
    exact ⟨fun _ => Set.mem_univ _, fun _ => b.property⟩
  let jA := smallChainInclusion UA
  let jB := smallChainInclusion UB
  let j := smallChainInclusion U
  let : IsIso jA := smallChainInclusion_isIso_of_univ UA true hUA
  let : IsIso jB := smallChainInclusion_isIso_of_univ UB false hUB
  let f := subspaceChains AB
  let g := smallSubspaceChains U A
  let q := (CategoryStruct.comp (inv jB ) ( smallSubspaceChains U B))
  let a : C(AB, A) := ⟨fun x => ⟨x.val.val, x.property⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  let t := chainsFunctor.map (TopCat.ofHom a)
  let p := (CategoryStruct.comp (t ) ( inv jA))
  have hg : (CategoryStruct.comp (g ) ( j)) = (CategoryStruct.comp (jA ) ( subspaceChains A)) :=
    smallSubspaceChains_inclusion U A
  have hq : (CategoryStruct.comp (q ) ( j)) = subspaceChains B := by
    dsimp only [q]
    rw [Category.assoc, smallSubspaceChains_inclusion U B,
      ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
  have ht : (CategoryStruct.comp (f ) ( subspaceChains B)) = (CategoryStruct.comp (t ) ( subspaceChains A)) := by
    change (CategoryStruct.comp (chainsFunctor.map _ ) ( chainsFunctor.map _)) =
      (CategoryStruct.comp (chainsFunctor.map _ ) ( chainsFunctor.map _))
    rw [← Functor.map_comp, ← Functor.map_comp]
    rfl
  have w : (CategoryStruct.comp (f ) ( q)) = (CategoryStruct.comp (p ) ( g)) := by
    let : Mono j := smallChainInclusion_mono U
    apply (cancel_mono j).mp
    rw [Category.assoc, hq, Category.assoc, hg]
    dsimp only [p]
    rw [Category.assoc, ← Category.assoc (inv jA), IsIso.inv_hom_id,
      Category.id_comp, ht]
  let r := cokernel.map f g p q w
  have hqval (m : Nat) (b : (chains B).X m) :
      j.f m (q.f m b) = (subspaceChains B).f m b :=
    congrArg (fun k => k.f m b) hq
  have hgval (m : Nat) (a' : (smallChainComplex UA).X m) :
      j.f m (g.f m a') = (subspaceChains A).f m (jA.f m a') :=
    congrArg (fun k => k.f m a') hg
  have hspan (m : Nat) (d : (smallChainComplex U).X m) :
      ∃ (b : (chains B).X m) (c : (smallChainComplex UA).X m),
        q.f m b + g.f m c = d := by
    have hd : d.val ∈ LinearMap.range ((subspaceChains A).f m).hom ⊔
        LinearMap.range ((subspaceChains B).f m).hom := by
      rw [← smallChains_two_eq_sup A B m]
      exact d.property
    obtain ⟨x, ⟨a', rfl⟩, y, ⟨b, rfl⟩, hab⟩ := Submodule.mem_sup.mp hd
    refine ⟨b, (inv jA).f m a', ?_⟩
    apply Subtype.ext
    change j.f m (q.f m b) + j.f m (g.f m ((inv jA).f m a')) = d.val
    rw [hqval, hgval]
    have hja : jA.f m ((inv jA).f m a') = a' :=
      congrArg (fun k => k.f m a') (IsIso.inv_hom_id jA)
    rw [hja]
    exact (add_comm _ _).trans hab
  have hinter (m : Nat) (b : (chains B).X m)
      (hb : q.f m b ∈ LinearMap.range (g.f m).hom) :
      b ∈ LinearMap.range (f.f m).hom := by
    apply (subspaceChains_range_preimage A B m b).mp
    obtain ⟨a', ha'⟩ := hb
    refine ⟨jA.f m a', ?_⟩
    have he := congrArg (j.f m) ha'
    rw [hgval, hqval] at he
    exact he
  let : IsIso r := cokernelMap_isIso f g p q w hspan hinter
  have hU : ∀ b, IsOpen (U b) := by
    intro b
    cases b
    · exact hB
    · exact hA
  have hcoverU : (⋃ b, U b) = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro x
    have hx : x ∈ A ∪ B := by rw [hcover]; exact Set.mem_univ _
    rcases hx with hx | hx
    · exact Set.mem_iUnion.mpr ⟨true, hx⟩
    · exact Set.mem_iUnion.mpr ⟨false, hx⟩
  let c := smallRelativeComparison U A
  have hr : (CategoryStruct.comp (relativeProjection AB ) ( r)) = (CategoryStruct.comp (q ) ( smallRelativeProjection U A)) :=
    cokernel.π_desc _ _ _
  have hfactor : (CategoryStruct.comp (r ) ( c)) = relativeMap
      (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
      (A := AB) (B := A) (fun _ hb => hb) := by
    apply (cancel_epi (relativeProjection AB)).mp
    rw [← Category.assoc, hr, Category.assoc,
      smallRelativeComparison_projection, ← Category.assoc, hq]
    exact (relativeMap_projection
      (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
      (A := AB) (B := A) (fun _ hb => hb)).symm
  let : IsIso (HomologicalComplex.homologyMap c n) :=
    smallRelativeComparison_homology_isIso U hU hcoverU A n
  rw [← hfactor, HomologicalComplex.homologyMap_comp]
  infer_instance

end Poincare.Topology
end 

end FzIntegralExcision

noncomputable section FzIntegralCoverHomology

/-!
# Integral homology of a cover by two contractible subspaces

Excision and the homology sequence give the positive-degree suspension
isomorphism. In degree one the result is the actual kernel of the inclusion
on degree-zero homology, so disconnected overlaps remain visible.
-/


section
open CategoryTheory Limits

universe u

namespace Poincare.Topology

variable {X : Type u} [TopologicalSpace X]

theorem subspaceChains_homology_mono_of_contractible
    (A : Set X) [ContractibleSpace A] (n : Nat) :
    Mono (HomologicalComplex.homologyMap (subspaceChains A) n) := by
  obtain ⟨a, ⟨H⟩⟩ := id_nullhomotopic A
  let i : TopCat.of A ⟶ TopCat.of X :=
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let q : TopCat.of X ⟶ TopCat.of A := TopCat.ofHom (ContinuousMap.const X a)
  let HT : TopCat.Homotopy (𝟙 (TopCat.of A)) ((CategoryStruct.comp (i ) ( q))) := H
  have he := HT.congr_homologyMap_singularChainComplexFunctor coefficient n
  change HomologicalComplex.homologyMap (chainsFunctor.map (𝟙 _)) n =
    HomologicalComplex.homologyMap (chainsFunctor.map ((CategoryStruct.comp (i ) ( q)))) n at he
  rw [CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id,
    CategoryTheory.Functor.map_comp, HomologicalComplex.homologyMap_comp] at he
  exact mono_of_mono_fac he.symm

/-- Collapsing a contractible subspace preserves all positive integral homology. -/
theorem toRelativeHomology_isIso_of_contractible
    (A : Set X) [ContractibleSpace A] (n : Nat) :
    IsIso (toRelativeHomology A (n + 1)) := by
  let S := pairSequence_shortExact A
  have hA := _contractible_homology_isZero A (n + 1) (by omega)
  let : Mono (toRelativeHomology A (n + 1)) :=
    (S.homology_exact₂ (n + 1)).mono_g (hA.eq_of_src _ _)
  let : Mono (HomologicalComplex.homologyMap (subspaceChains A) n) :=
    subspaceChains_homology_mono_of_contractible A n
  have hδ : S.δ (n + 1) n rfl = 0 := by
    apply (cancel_mono (HomologicalComplex.homologyMap (subspaceChains A) n)).mp
    exact (S.δ_comp (n + 1) n rfl).trans zero_comp.symm
  let : Epi (toRelativeHomology A (n + 1)) :=
    (S.homology_exact₃ (n + 1) n rfl).epi_f hδ
  exact isIso_of_mono_of_epi _

/-- The degree shift associated to an open cover by two contractible subspaces. -/
def contractibleCoverHomologyIso
    (A B : Set X) [ContractibleSpace A] [ContractibleSpace B]
    (hA : IsOpen A) (hB : IsOpen B) (hcover : A ∪ B = Set.univ) (n : Nat) :
    homology X (n + 2) ≅
      homology ((Subtype.val : B → X) ⁻¹' A) (n + 1) := by
  let AB : Set B := (Subtype.val : B → X) ⁻¹' A
  let e := relativeMap (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
    (A := AB) (B := A) (fun _ hb => hb)
  let : IsIso (toRelativeHomology A (n + 2)) :=
    toRelativeHomology_isIso_of_contractible A (n + 1)
  let : IsIso (HomologicalComplex.homologyMap e (n + 2)) :=
    _open_cover_excision A B hA hB hcover (n + 2)
  exact asIso (toRelativeHomology A (n + 2)) ≪≫
    (asIso (HomologicalComplex.homologyMap e (n + 2))).symm ≪≫
    (pairSequence_shortExact AB).δIso (n + 2) (n + 1) rfl
      (_contractible_homology_isZero B (n + 2) (by omega))
      (_contractible_homology_isZero B (n + 1) (by omega))

end Poincare.Topology
end 

end FzIntegralCoverHomology

noncomputable section FzIntegralHomologyEquiv

/-!
# Integral homology of homotopy equivalent spaces

The isomorphism consists of the actual maps on homology induced by the
two continuous maps of the equivalence.
-/


section
open CategoryTheory
open scoped ContinuousMap

universe u

namespace Poincare.Topology

def homologyIsoOfHomotopyEquiv
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₕ Y) (n : Nat) : homology X n ≅ homology Y n where
  hom := HomologicalComplex.homologyMap
    (chainsFunctor.map (TopCat.ofHom h.toFun)) n
  inv := HomologicalComplex.homologyMap
    (chainsFunctor.map (TopCat.ofHom h.invFun)) n
  hom_inv_id := by
    rw [← HomologicalComplex.homologyMap_comp, ← CategoryTheory.Functor.map_comp]
    let H : TopCat.Homotopy ((CategoryStruct.comp (TopCat.ofHom h.toFun ) ( TopCat.ofHom h.invFun)))
        (𝟙 (TopCat.of X)) := Classical.choice h.left_inv
    simpa only [CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id] using
      H.congr_homologyMap_singularChainComplexFunctor coefficient n
  inv_hom_id := by
    rw [← HomologicalComplex.homologyMap_comp, ← CategoryTheory.Functor.map_comp]
    let H : TopCat.Homotopy ((CategoryStruct.comp (TopCat.ofHom h.invFun ) ( TopCat.ofHom h.toFun)))
        (𝟙 (TopCat.of Y)) := Classical.choice h.right_inv
    simpa only [CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id] using
      H.congr_homologyMap_singularChainComplexFunctor coefficient n

end Poincare.Topology
end 

end FzIntegralHomologyEquiv

noncomputable section CoeffBridge

open CategoryTheory Limits AlgebraicTopology
section
namespace IntegralComparison
abbrev U := forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}
abbrev R := ModuleCat.of ℤ (ULift.{0} ℤ)
abbrev coeff : U.obj R ≅ AddCommGrpCat.of ℤ := (AddEquiv.ulift : ULift.{0} ℤ ≃+ ℤ).toAddCommGrpIso

def freeIso : sigmaConst.{0}.obj (U.obj R) ≅ sigmaConst.obj R ⋙ U := by
  refine NatIso.ofComponents (fun I => (PreservesCoproduct.iso U (fun _ : I => R)).symm) ?_
  intro I J f
  apply Sigma.hom_ext
  intro i
  change (CategoryStruct.comp (Sigma.ι _ i) (CategoryStruct.comp (Sigma.map' f (fun _ => 𝟙 _))
    (sigmaComparison U (fun _ : J => R)))) = CategoryStruct.comp (Sigma.ι _ i)
    (CategoryStruct.comp (sigmaComparison U (fun _ : I => R)) (U.map (Sigma.map' f (fun _ => 𝟙 _))))
  rw [Sigma.ι_comp_map'_assoc, Category.id_comp, ι_comp_sigmaComparison, ι_comp_sigmaComparison_assoc,
    ← U.map_comp, Sigma.ι_comp_map', Category.id_comp]

def chainIso (X : TopCat.{0}) :
    ((singularChainComplexFunctor AddCommGrpCat).obj (U.obj R)).obj X ≅
    (U.mapHomologicalComplex (ComplexShape.down ℕ)).obj
      (((singularChainComplexFunctor (ModuleCat ℤ)).obj R).obj X) := by
  let S := TopCat.toSSet.obj X
  let A := S ⋙ sigmaConst.obj R
  let e := (alternatingFaceMapComplex AddCommGrpCat).mapIso (Functor.isoWhiskerLeft S freeIso)
  have q := Functor.congr_obj (map_alternatingFaceMapComplex U) A
  exact e ≪≫ (eqToIso q).symm

def homologyIso (X : TopCat.{0}) (n : ℕ) :
    ((singularHomologyFunctor AddCommGrpCat n).obj (AddCommGrpCat.of ℤ)).obj X ≅
    U.obj (((singularHomologyFunctor (ModuleCat ℤ) n).obj R).obj X) := by
  let C := ((singularChainComplexFunctor (ModuleCat ℤ)).obj R).obj X
  let e := ((singularHomologyFunctor AddCommGrpCat n).mapIso coeff.symm).app X
  let q := (HomologicalComplex.homologyFunctor AddCommGrpCat _ n).mapIso (chainIso X)
  exact e ≪≫ q ≪≫ (C.sc n).mapHomologyIso U

end IntegralComparison
end 

end CoeffBridge

open CategoryTheory Limits AlgebraicTopology Poincare.Topology
noncomputable section
namespace Poincare.Topology
def intersectionPreimageHomeomorph
    {X : Type} [TopologicalSpace X] (A B : Set X) :
    ↥(A ∩ B) ≃ₜ ((Subtype.val : B → X) ⁻¹' A) where
  toFun x := ⟨⟨x.val, x.property.2⟩, x.property.1⟩
  invFun x := ⟨x.val.val, x.property, x.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

end Poincare.Topology
end

theorem OMA.solution : OMA.R_PoincareConjecture_poincare_conjecture_R1_H1_R1_H1_R1.H2 := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  intro X _ A B hA hB hcover _ _
  let e := contractibleCoverHomologyIso A B hA hB hcover k ≪≫
    homologyIsoOfHomotopyEquiv (intersectionPreimageHomeomorph A B).symm.toHomotopyEquiv (k + 1)
  exact ⟨IntegralComparison.homologyIso (TopCat.of X) (k + 2) ≪≫ IntegralComparison.U.mapIso e ≪≫
    (IntegralComparison.homologyIso (TopCat.of ↥(A ∩ B)) (k + 1)).symm⟩
