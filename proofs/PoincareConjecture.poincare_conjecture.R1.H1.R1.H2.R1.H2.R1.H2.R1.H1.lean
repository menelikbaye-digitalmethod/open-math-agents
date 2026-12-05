import OMAReductions.R_PoincareConjecture_poincare_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Port of proofs/PoincareConjecture.poincare_conjecture.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.lean by @marcusbuffett (PR #5817) onto the identical hypothesis statement of this step.

/-!
The chain pushout associated to an open cover computes the homology of the union.
Adapted from the PoincareLib contributors, LehengChen/PoincareConjecture at
60de1a94ca7038d04ed123b490a3229f8aa5fa75, via frenzymath/Poincare-Conjecture at
432c38f2aa5a30efb13871292d17b4a3309a496a and its byte-identical PoincareLib
delivery in frenzymath/PoincareConjecture at 62db01af9388dc1d9b56b66d6674f4c09b2318a2.
Licensed under Apache-2.0. Copyright (c) 2026 The PoincareLib contributors.
The original module names are preserved in section headings. This adaptation makes
category composition explicit, combines the modules, transports the module-valued
homology to abelian groups and obtains the pushout comparison from relative excision and the long exact sequence.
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

abbrev ar : ModuleCat.{u} Int :=
  ModuleCat.of Int (ULift.{u} Int)

abbrev al :
    TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} Int) Nat :=
  (AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} Int)).obj
    ar

abbrev a1 (X : Type u) [TopologicalSpace X] :
    ChainComplex (ModuleCat.{u} Int) Nat :=
  al.obj (TopCat.of X)

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

def a9 (A : Set X) : a1 A ⟶ a1 X :=
  al.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)

theorem integralSubspaceChains_mono (A : Set X) : Mono (a9 A) := by
  let i : TopCat.of A ⟶ TopCat.of X :=
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let : Mono i := (TopCat.mono_iff_injective i).mpr Subtype.val_injective
  change Mono (al.map i)
  infer_instance

abbrev b8 (A : Set X) : ChainComplex (ModuleCat.{u} Int) Nat :=
  cokernel (a9 A)

abbrev aq (A : Set X) :
    a1 X ⟶ b8 A :=
  cokernel.π (a9 A)

def bi (f : C(X, Y)) {A : Set X} {B : Set Y}
    (hf : Set.MapsTo f A B) : b8 A ⟶ b8 B :=
  cokernel.map (a9 A) (a9 B)
    (al.map (TopCat.ofHom
      ⟨fun a : A => ⟨f a, hf a.property⟩,
        (f.continuous.comp continuous_subtype_val).subtype_mk _⟩))
    (al.map (TopCat.ofHom f)) (by
      simp only [a9, ← Functor.map_comp]
      rfl)

theorem integralRelativeMap_projection (f : C(X, Y)) {A : Set X} {B : Set Y}
    (hf : Set.MapsTo f A B) :
    (CategoryStruct.comp (aq A ) ( bi f hf)) =
      (CategoryStruct.comp (al.map (TopCat.ofHom f) ) ( aq B)) :=
  cokernel.π_desc _ _ _

abbrev integralPairSequence (A : Set X) :
    ShortComplex (ChainComplex (ModuleCat.{u} Int) Nat) :=
  ShortComplex.cokernelSequence (a9 A)

theorem integralPairSequence_shortExact (A : Set X) :
    (integralPairSequence A).ShortExact where
  exact := ShortComplex.cokernelSequence_exact (a9 A)
  mono_f := integralSubspaceChains_mono A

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

abbrev a5 (n : Nat) := stdSimplex Real (Fin (n + 1))

def ak (n : Nat) (i : Fin (n + 2)) :
    C(a5 n, a5 (n + 1)) :=
  ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map i.succAbove⟩

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

def a0 {n : Nat} (s : C(a5 n, X)) :
    ar.{u} ⟶ (a1 X).X n :=
  (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex
    (((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)).symm s)

def ab (X : Type u) [TopologicalSpace X] (n : Nat) :
    (a1 X).X n ≃ₗ[Int]
      (C(a5 n, X) →₀ ULift.{u} Int) :=
  let S := TopCat.toSSet.obj (TopCat.of X)
  let e := (S.isColimitChainComplexXCofan ar n).coconePointUniqueUpToIso
    (ModuleCat.finsuppCoconeIsColimit Int (ULift.{u} Int) (S.obj (Opposite.op ⦋n⦌)))
  e.toLinearEquiv.trans
    (Finsupp.domLCongr ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)))

theorem ai {n : Nat}
    (s : C(a5 n, X)) (a : ULift.{u} Int) :
    ab X n (a0 s a) = Finsupp.single s a := by
  let S := TopCat.toSSet.obj (TopCat.of X)
  let E := (TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)
  let e := (S.isColimitChainComplexXCofan ar n).coconePointUniqueUpToIso
    (ModuleCat.finsuppCoconeIsColimit Int (ULift.{u} Int) (S.obj (Opposite.op ⦋n⦌)))
  have hι := IsColimit.comp_coconePointUniqueUpToIso_hom
    (S.isColimitChainComplexXCofan ar n)
    (ModuleCat.finsuppCoconeIsColimit Int (ULift.{u} Int) (S.obj (Opposite.op ⦋n⦌)))
    (Discrete.mk (E.symm s))
  have he : e.hom (a0 s a) = Finsupp.single (E.symm s) a :=
    congrArg (fun f => f a) hι
  change Finsupp.domLCongr (R := Int) (M := ULift.{u} Int) E
    (e.hom (a0 s a)) = Finsupp.single s a
  rw [he, Finsupp.domLCongr_single, E.apply_symm_apply]

theorem b3 {n : Nat}
    (s : C(a5 (n + 1), X)) :
    (CategoryStruct.comp (a0 s ) ( (a1 X).d (n + 1) n)) =
      ∑ i : Fin (n + 2), ((-1 : Int) ^ i.val) •
        a0 (s.comp (ak n i)) := by
  let S := TopCat.toSSet.obj (TopCat.of X)
  let E := (TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)
  let E' := (TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n + 1⦌)
  change (CategoryStruct.comp (S.ιChainComplex (E'.symm s) ) ( (S.chainComplex ar).d (n + 1) n)) =
    ∑ i : Fin (n + 2), ((-1 : Int) ^ i.val) •
      S.ιChainComplex (E.symm (s.comp (ak n i)))
  rw [SSet.ιChainComplex_d]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (fun x : S.obj (Opposite.op ⦋n⦌) =>
    ((-1 : Int) ^ i.val) • S.ιChainComplex (R := ar) x)
  apply E.injective
  ext z
  change (TopCat.of X).toSSetObjEquiv _ (S.δ i (E'.symm s)) z =
    (E (E.symm (s.comp (ak n i)))) z
  rw [TopCat.toSSetObjEquiv_δ_apply, E'.apply_symm_apply, E.apply_symm_apply]
  rfl

theorem bf {n : Nat}
    (s : C(a5 n, X)) (f : C(X, Y)) :
    (CategoryStruct.comp (a0 s ) (
      (al.map (TopCat.ofHom f)).f n)) =
        a0 (f.comp s) := by
  change (CategoryStruct.comp ((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex
      (((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)).symm s) ) (
      (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) ar).f n)) =
    (TopCat.toSSet.obj (TopCat.of Y)).ιChainComplex
      (((TopCat.of Y).toSSetObjEquiv (Opposite.op ⦋n⦌)).symm (f.comp s))
  rw [SSet.ι_chainComplexMap_f]
  rfl

theorem integral_subspace_range_iff (A : Set X) (n : Nat)
    (c : (a1 X).X n) :
    c ∈ LinearMap.range ((a9 A).f n).hom ↔
      ∀ s ∈ (ab X n c).support, Set.range s ⊆ A := by
  classical
  let v : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let f : C(a5 n, A) → C(a5 n, X) := fun s => v.comp s
  let i := (a9 A).f n
  let EA := ab A n
  let EX := ab X n
  have hf : Function.Injective f := by
    intro s t h
    ext z
    exact congrArg (fun k : C(a5 n, X) => k z) h
  have hgen (s : C(a5 n, A)) :
      (CategoryStruct.comp (a0 s ) ( i)) = a0 (f s) :=
    bf s v
  have hcoord : EX.toLinearMap.comp (i.hom.comp EA.symm.toLinearMap) =
      Finsupp.lmapDomain (ULift.{u} Int) Int f := by
    apply Finsupp.lhom_ext
    intro s a
    change EX (i (EA.symm (Finsupp.single s a))) =
      Finsupp.mapDomain f (Finsupp.single s a)
    have hs : EA.symm (Finsupp.single s a) = a0 s a := by
      apply EA.injective
      rw [EA.apply_symm_apply]
      exact (ai s a).symm
    have hg : i (a0 s a) = a0 (f s) a :=
      congrArg (fun k => k a) (hgen s)
    rw [hs, hg, ai, Finsupp.mapDomain_single]
  have happ (a : (a1 A).X n) :
      EX (i a) = Finsupp.mapDomain f (EA a) := by
    have h := LinearMap.congr_fun hcoord (EA a)
    change EX (i (EA.symm (EA a))) = Finsupp.mapDomain f (EA a) at h
    simpa only [EA.symm_apply_apply] using h
  have hfrange (s : C(a5 n, X)) :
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

theorem integral_chain_finite_representation (n : Nat)
    (c : (a1 X).X n) :
    c = ∑ s ∈ (ab X n c).support,
      a0 s (ab X n c s) := by
  apply (ab X n).injective
  simp only [map_sum]
  calc
    ab X n c =
        ∑ s ∈ (ab X n c).support,
          Finsupp.single s (ab X n c s) :=
      (Finsupp.sum_single (ab X n c)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s _
      exact (ai s _).symm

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

def b5 (U : I → Set X) {n : Nat}
    (s : C(a5 n, X)) : Prop :=
  ∃ i, Set.range s ⊆ U i

def a6 (U : I → Set X) (n : Nat) :
    Submodule Int ((a1 X).X n) :=
  Submodule.span Int (Set.range (fun s : {s : C(a5 n, X) //
    b5 U s} => a0 s.val (ULift.up 1)))

def ax (U : I → Set X) :
    ChainComplex (ModuleCat.{u} Int) Nat := by
  have hpres (i j : Nat) (c : a6 U i) :
      (a1 X).d i j c.val ∈ a6 U j := by
    by_cases hij : (ComplexShape.down Nat).Rel i j
    · change j + 1 = i at hij
      subst i
      have hle : a6 U (j + 1) ≤
          (a6 U j).comap ((a1 X).d (j + 1) j).hom := by
        apply Submodule.span_le.mpr
        rintro _ ⟨s, rfl⟩
        change (a1 X).d (j + 1) j
          (a0 s.val (ULift.up 1)) ∈ a6 U j
        let ev : (ar.{u} ⟶ (a1 X).X j) →+
            (a1 X).X j :=
          { toFun := fun f => f (ULift.up 1)
            map_zero' := rfl
            map_add' := fun _ _ => rfl }
        have he := congrArg ev (b3 s.val)
        rw [map_sum] at he
        change (a1 X).d (j + 1) j
          (a0 s.val (ULift.up 1)) = _ at he
        rw [he]
        apply Submodule.sum_mem
        intro k _
        rw [map_zsmul]
        apply (a6 U j).toAddSubgroup.zsmul_mem
        change a0 (s.val.comp (ak j k))
          (ULift.up 1) ∈ a6 U j
        apply Submodule.subset_span
        refine ⟨⟨s.val.comp (ak j k), ?_⟩, rfl⟩
        rcases s.property with ⟨a, ha⟩
        refine ⟨a, ?_⟩
        rintro _ ⟨z, rfl⟩
        exact ha ⟨ak j k z, rfl⟩
      exact hle c.property
    · rw [(a1 X).shape i j hij]
      exact (a6 U j).zero_mem
  let C : Nat → ModuleCat.{u} Int := fun n =>
    letI : Module Int (a6 U n) := (a6 U n).module
    ModuleCat.of Int (a6 U n)
  let d (i j : Nat) : C i ⟶ C j := by
    letI : Module Int (a6 U i) := (a6 U i).module
    letI : Module Int (a6 U j) := (a6 U j).module
    exact ModuleCat.ofHom (LinearMap.codRestrict (a6 U j)
      (((a1 X).d i j).hom.domRestrict (a6 U i)) (hpres i j))
  refine { X := C, d := d, shape := ?_, d_comp_d' := ?_ }
  · intro i j hij
    apply ConcreteCategory.hom_ext
    intro c
    apply Subtype.ext
    change (a1 X).d i j c.val = 0
    rw [(a1 X).shape i j hij]
    rfl
  · intro i j k _ _
    apply ConcreteCategory.hom_ext
    intro c
    apply Subtype.ext
    change (a1 X).d j k ((a1 X).d i j c.val) = 0
    exact congrArg (fun f : (a1 X).X i ⟶ (a1 X).X k =>
      f c.val) ((a1 X).d_comp_d i j k)

def af (U : I → Set X) :
    ax U ⟶ a1 X where
  f n := by
    letI : Module Int (a6 U n) := (a6 U n).module
    exact ModuleCat.ofHom (a6 U n).subtype
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    rfl

theorem integralSmallChainInclusion_mono (U : I → Set X) :
    Mono (af U) := by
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

theorem integralChainCoordinates_map (f : C(X, Y)) (n : Nat)
    (c : (a1 X).X n) :
    ab Y n ((al.map (TopCat.ofHom f)).f n c) =
      Finsupp.mapDomain (fun s => f.comp s) (ab X n c) := by
  let EX := ab X n
  let EY := ab Y n
  let q := (al.map (TopCat.ofHom f)).f n
  have he : EY.toLinearMap.comp (q.hom.comp EX.symm.toLinearMap) =
      Finsupp.lmapDomain (ULift.{u} Int) Int (fun s => f.comp s) := by
    apply Finsupp.lhom_ext
    intro s a
    have hs : EX.symm (Finsupp.single s a) = a0 s a := by
      apply EX.injective
      rw [EX.apply_symm_apply]
      exact (ai s a).symm
    change EY (q (EX.symm (Finsupp.single s a))) =
      Finsupp.mapDomain (fun s => f.comp s) (Finsupp.single s a)
    rw [hs]
    have hq : q (a0 s a) = a0 (f.comp s) a :=
      congrArg (fun k => k a) (bf s f)
    rw [hq, ai, Finsupp.mapDomain_single]
  have hec := LinearMap.congr_fun he (EX c)
  change EY (q (EX.symm (EX c))) = Finsupp.mapDomain (fun s => f.comp s) (EX c) at hec
  simpa only [EX.symm_apply_apply] using hec

theorem integralSingularGenerator_mem_small (U : I → Set X) {n : Nat}
    (s : C(a5 n, X)) (hs : b5 U s)
    (a : ULift.{u} Int) : a0 s a ∈ a6 U n := by
  have ha : a = a.down • (ULift.up 1 : ULift.{u} Int) := by
    apply ULift.ext
    simp
  rw [ha, map_zsmul]
  apply (a6 U n).toAddSubgroup.zsmul_mem
  exact Submodule.subset_span ⟨⟨s, hs⟩, rfl⟩

theorem integralSmallChains_of_support (U : I → Set X) (n : Nat)
    (c : (a1 X).X n)
    (hc : ∀ s ∈ (ab X n c).support, b5 U s) :
    c ∈ a6 U n := by
  rw [integral_chain_finite_representation n c]
  apply Submodule.sum_mem
  intro s hs
  exact integralSingularGenerator_mem_small U s (hc s hs) _

theorem integralSmallChains_eq_top_of_univ (U : I → Set X) (i : I)
    (hi : U i = Set.univ) (n : Nat) : a6 U n = ⊤ := by
  apply top_unique
  intro c _
  apply integralSmallChains_of_support U n c
  intro s _
  exact ⟨i, by rw [hi]; exact Set.subset_univ _⟩

theorem integralSmallChainInclusion_isIso_of_univ (U : I → Set X) (i : I)
    (hi : U i = Set.univ) : IsIso (af U) := by
  have hdeg (n : Nat) : IsIso ((af U).f n) := by
    let : Mono ((af U).f n) :=
      (ModuleCat.mono_iff_injective _).mpr (fun _ _ h => Subtype.ext h)
    let : Epi ((af U).f n) :=
      (ModuleCat.epi_iff_surjective _).mpr (by
        intro c
        refine ⟨⟨c, ?_⟩, rfl⟩
        rw [integralSmallChains_eq_top_of_univ U i hi n]
        exact Submodule.mem_top)
    exact isIso_of_mono_of_epi _
  let := hdeg
  exact HomologicalComplex.Hom.isIso_of_components _

theorem integralSubspaceChains_range_le_small (U : I → Set X) (A : Set X)
    (i : I) (hi : A ⊆ U i) (n : Nat) :
    LinearMap.range ((a9 A).f n).hom ≤ a6 U n := by
  rintro _ ⟨c, rfl⟩
  apply integralSmallChains_of_support
  intro s hs
  let v : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hcoord := integralChainCoordinates_map v n c
  change ab X n ((a9 A).f n c) = _ at hcoord
  rw [hcoord] at hs
  obtain ⟨t, rfl⟩ := Finsupp.mem_range_of_mapDomain_ne_zero (Finsupp.mem_support_iff.mp hs)
  refine ⟨i, ?_⟩
  rintro _ ⟨z, rfl⟩
  exact hi (t z).property

theorem integralSingularGenerator_mem_subspace (A : Set X) {n : Nat}
    (s : C(a5 n, X)) (hs : Set.range s ⊆ A) (a : ULift.{u} Int) :
    a0 s a ∈ LinearMap.range ((a9 A).f n).hom := by
  classical
  apply (integral_subspace_range_iff A n _).mpr
  rw [ai]
  intro t ht
  have hts : t = s := by
    by_contra hne
    exact (Finsupp.mem_support_iff.mp ht) (Finsupp.single_eq_of_ne hne)
  exact hts ▸ hs

theorem integralSubspaceChains_range_preimage (A B : Set X) (n : Nat)
    (c : (a1 B).X n) :
    (a9 B).f n c ∈ LinearMap.range ((a9 A).f n).hom ↔
      c ∈ LinearMap.range
        ((a9 ((Subtype.val : B → X) ⁻¹' A)).f n).hom := by
  let v : C(B, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let g : C(a5 n, B) → C(a5 n, X) := fun s => v.comp s
  have hg : Function.Injective g := by
    intro s t h
    ext z
    exact congrArg (fun q : C(a5 n, X) => q z) h
  rw [integral_subspace_range_iff, integral_subspace_range_iff]
  have hcoord := integralChainCoordinates_map v n c
  change ab X n ((a9 B).f n c) =
    Finsupp.mapDomain g (ab B n c) at hcoord
  rw [hcoord]
  constructor
  · intro h s hs x hx
    have hmem : g s ∈ (Finsupp.mapDomain g (ab B n c)).support := by
      rw [Finsupp.mem_support_iff, Finsupp.mapDomain_apply hg]
      exact Finsupp.mem_support_iff.mp hs
    obtain ⟨z, rfl⟩ := hx
    exact h (g s) hmem ⟨z, rfl⟩
  · intro h s hs x hx
    obtain ⟨t, rfl⟩ := Finsupp.mem_range_of_mapDomain_ne_zero (Finsupp.mem_support_iff.mp hs)
    have ht : t ∈ (ab B n c).support := by
      rw [Finsupp.mem_support_iff, Finsupp.mapDomain_apply hg] at hs
      exact Finsupp.mem_support_iff.mpr hs
    obtain ⟨z, rfl⟩ := hx
    exact h t ht ⟨z, rfl⟩

theorem integralSmallChains_two_eq_sup (A B : Set X) (n : Nat) :
    a6 (fun b : Bool => if b then A else B) n =
      LinearMap.range ((a9 A).f n).hom ⊔
        LinearMap.range ((a9 B).f n).hom := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨s, rfl⟩
    obtain ⟨b, hb⟩ := s.property
    cases b with
    | false =>
        exact Submodule.mem_sup_right (integralSingularGenerator_mem_subspace B s.val hb _)
    | true =>
        exact Submodule.mem_sup_left (integralSingularGenerator_mem_subspace A s.val hb _)
  · apply sup_le
    · exact integralSubspaceChains_range_le_small _ A true (fun _ h => h) n
    · exact integralSubspaceChains_range_le_small _ B false (fun _ h => h) n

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

abbrev ah (V : Type u) (k : Nat) :=
  (Fin k → V) →₀ Int

def a2 (V : Type u) (k : Nat) :
    ah V (k + 1) →ₗ[Int] ah V k :=
  ∑ i : Fin (k + 1), ((-1 : Int) ^ i.val) •
    Finsupp.lmapDomain Int Int (fun v : Fin (k + 1) → V => v ∘ i.succAbove)

def ag {V : Type u} (k : Nat) (b : V) :
    ah V k →ₗ[Int] ah V (k + 1) :=
  Finsupp.lmapDomain Int Int
    (fun v : Fin k → V => Fin.cons (α := fun _ : Fin (k + 1) => V) b v)

def ae {V : Type u} {W : Type v} (k : Nat) (f : V → W) :
    ah V k →ₗ[Int] ah W k :=
  Finsupp.lmapDomain Int Int (fun v : Fin k → V => f ∘ v)

theorem aj {V : Type u} (k : Nat)
    (v : Fin (k + 1) → V) (a : Int) :
    a2 V k (Finsupp.single v a) =
      ∑ i : Fin (k + 1), ((-1 : Int) ^ i.val) •
        Finsupp.single (v ∘ i.succAbove) a := by
  simp [a2, Finsupp.lmapDomain_apply]

theorem av {V : Type u} (k : Nat) (b : V)
    (v : Fin k → V) (a : Int) :
    ag k b (Finsupp.single v a) =
      Finsupp.single (Fin.cons (α := fun _ : Fin (k + 1) => V) b v) a := by
  simp [ag, Finsupp.lmapDomain_apply]

theorem ao {V : Type u} {W : Type v} (k : Nat)
    (f : V → W) (v : Fin k → V) (a : Int) :
    ae k f (Finsupp.single v a) = Finsupp.single (f ∘ v) a := by
  simp [ae, Finsupp.lmapDomain_apply]

theorem integralOrderedBoundary_cone_zero {V : Type u} (b : V)
    (c : ah V 0) :
    a2 V 0 (ag 0 b c) = c := by
  have h : (a2 V 0).comp (ag 0 b) =
      LinearMap.id := by
    apply Finsupp.lhom_ext
    intro v a
    change a2 V 0 (ag 0 b (Finsupp.single v a)) =
      Finsupp.single v a
    rw [av, aj, Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_smul]
    exact congrArg (fun t : Fin 0 → V => Finsupp.single t a) (Subsingleton.elim _ _)
  exact LinearMap.congr_fun h c

theorem aw {V : Type u} (k : Nat) (b : V)
    (c : ah V (k + 1)) :
    a2 V (k + 1) (ag (k + 1) b c) =
      c - ag k b (a2 V k c) := by
  have h : (a2 V (k + 1)).comp (ag (k + 1) b) =
      LinearMap.id - (ag k b).comp (a2 V k) := by
    apply Finsupp.lhom_ext
    intro v a
    change a2 V (k + 1)
        (ag (k + 1) b (Finsupp.single v a)) =
      Finsupp.single v a - ag k b
        (a2 V k (Finsupp.single v a))
    have hzero :
        Fin.cons (α := fun _ : Fin (k + 2) => V) b v ∘
          (0 : Fin (k + 2)).succAbove = v := by
      funext i
      rfl
    have hremove (i : Fin (k + 1)) : i.removeNth v = v ∘ i.succAbove := by
      funext j
      rfl
    rw [av, aj,
      aj, map_sum, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_smul, hzero, Fin.val_succ, pow_succ,
      mul_neg, mul_one, neg_smul, map_smul, av,
      Fin.cons_comp_succ_succAbove, hremove, ← Finset.sum_neg_distrib,
      sub_eq_add_neg]
  exact LinearMap.congr_fun h c

theorem integralOrderedBoundary_boundary {V : Type u} (k : Nat)
    (c : ah V (k + 2)) :
    a2 V k (a2 V (k + 1) c) = 0 := by
  induction k with
  | zero =>
      have h : (a2 V 0).comp (a2 V 1) = 0 := by
        apply Finsupp.lhom_ext
        intro v a
        change a2 V 0
          (a2 V 1 (Finsupp.single v a)) = 0
        have hv : Finsupp.single v a =
            ag 1 (v 0) (Finsupp.single (Fin.tail v) a) := by
          rw [av, Fin.cons_self_tail]
        rw [hv, aw, map_sub,
          integralOrderedBoundary_cone_zero, sub_self]
      exact LinearMap.congr_fun h c
  | succ k ih =>
      have h : (a2 V (k + 1)).comp
          (a2 V (k + 2)) = 0 := by
        apply Finsupp.lhom_ext
        intro v a
        change a2 V (k + 1)
          (a2 V (k + 2) (Finsupp.single v a)) = 0
        have hv : Finsupp.single v a =
            ag (k + 2) (v 0) (Finsupp.single (Fin.tail v) a) := by
          rw [av, Fin.cons_self_tail]
        rw [hv, aw, map_sub,
          aw, ih, map_zero, sub_zero, sub_self]
      exact LinearMap.congr_fun h c

theorem integralOrderedMap_boundary {V : Type u} {W : Type v} (k : Nat)
    (f : V → W) (c : ah V (k + 1)) :
    ae k f (a2 V k c) =
      a2 W k (ae (k + 1) f c) := by
  have h : (ae k f).comp (a2 V k) =
      (a2 W k).comp (ae (k + 1) f) := by
    apply Finsupp.lhom_ext
    intro v a
    change ae k f (a2 V k (Finsupp.single v a)) =
      a2 W k (ae (k + 1) f (Finsupp.single v a))
    rw [aj, map_sum, ao,
      aj]
    simp only [map_smul, ao, Function.comp_assoc]
  exact LinearMap.congr_fun h c

theorem integralOrderedMap_cone {V : Type u} {W : Type v} (k : Nat)
    (f : V → W) (b : V) (c : ah V k) :
    ae (k + 1) f (ag k b c) =
      ag k (f b) (ae k f c) := by
  have h : (ae (k + 1) f).comp (ag k b) =
      (ag k (f b)).comp (ae k f) := by
    apply Finsupp.lhom_ext
    intro v a
    change ae (k + 1) f (ag k b (Finsupp.single v a)) =
      ag k (f b) (ae k f (Finsupp.single v a))
    rw [av, ao,
      ao, av]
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

def a3 {V : Type u}
    (b : ∀ n : Nat, (Fin (n + 1) → V) → V) (k : Nat) :
    ah V k →ₗ[Int] ah V k :=
  Nat.rec (motive := fun k => ah V k →ₗ[Int] ah V k)
    LinearMap.id
    (fun k S => Finsupp.lsum Int (fun v : Fin (k + 1) → V =>
      (LinearMap.id : Int →ₗ[Int] Int).smulRight
        (ag k (b k v)
          (S (a2 V k (Finsupp.single v 1)))))) k

def ad {V : Type u}
    (b : ∀ n : Nat, (Fin (n + 1) → V) → V) (k : Nat) :
    ah V k →ₗ[Int] ah V (k + 1) :=
  Nat.rec (motive := fun k =>
      ah V k →ₗ[Int] ah V (k + 1))
    0
    (fun k T => Finsupp.lsum Int (fun v : Fin (k + 1) → V =>
      (LinearMap.id : Int →ₗ[Int] Int).smulRight
        (ag (k + 1) (b k v)
          (Finsupp.single v 1 -
            a3 b (k + 1) (Finsupp.single v 1) -
            T (a2 V k (Finsupp.single v 1)))))) k

variable {V : Type u}
variable (b : ∀ n : Nat, (Fin (n + 1) → V) → V)

theorem integralOrderedSubdivision_zero :
    a3 b 0 = LinearMap.id := rfl

theorem ap (k : Nat)
    (v : Fin (k + 1) → V) :
    a3 b (k + 1) (Finsupp.single v 1) =
      ag k (b k v)
        (a3 b k
          (a2 V k (Finsupp.single v 1))) := by
  simp [a3, Finsupp.lsum_single, LinearMap.smulRight_apply]

theorem bh : ad b 0 = 0 := rfl

theorem az (k : Nat)
    (v : Fin (k + 1) → V) :
    ad b (k + 1) (Finsupp.single v 1) =
      ag (k + 1) (b k v)
        (Finsupp.single v 1 -
          a3 b (k + 1) (Finsupp.single v 1) -
          ad b k
            (a2 V k (Finsupp.single v 1))) := by
  simp [ad, Finsupp.lsum_single, LinearMap.smulRight_apply]

theorem integralOrderedSubdivision_one
    (hb : ∀ v : Fin 1 → V, b 0 v = v 0) :
    a3 b 1 = LinearMap.id := by
  apply Finsupp.lhom_ext'
  intro v
  apply LinearMap.ext_ring
  change a3 b 1 (Finsupp.single v 1) = Finsupp.single v 1
  rw [ap, integralOrderedSubdivision_zero]
  change ag 0 (b 0 v)
    (a2 V 0 (Finsupp.single v 1)) = Finsupp.single v 1
  rw [aj, Fin.sum_univ_one]
  simp only [Fin.val_zero, pow_zero, one_smul, av, hb]
  apply congrArg (fun t : Fin 1 → V => Finsupp.single t (1 : Int))
  funext i
  have hi : i = 0 := Fin.eq_zero i
  subst i
  rfl

theorem integralOrderedPrism_one
    (hb : ∀ v : Fin 1 → V, b 0 v = v 0) :
    ad b 1 = 0 := by
  apply Finsupp.lhom_ext'
  intro v
  apply LinearMap.ext_ring
  change ad b 1 (Finsupp.single v 1) = 0
  rw [az, integralOrderedSubdivision_one b hb,
    bh]
  simp

theorem b9 (k : Nat)
    (c : ah V (k + 1)) :
    a2 V k (a3 b (k + 1) c) =
      a3 b k (a2 V k c) := by
  induction k with
  | zero =>
      have h : (a2 V 0).comp (a3 b 1) =
          (a3 b 0).comp (a2 V 0) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change a2 V 0
          (a3 b 1 (Finsupp.single v 1)) =
            a3 b 0
              (a2 V 0 (Finsupp.single v 1))
        rw [ap, integralOrderedBoundary_cone_zero]
      exact LinearMap.congr_fun h c
  | succ k ih =>
      have h : (a2 V (k + 1)).comp
          (a3 b (k + 2)) =
          (a3 b (k + 1)).comp
            (a2 V (k + 1)) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change a2 V (k + 1)
          (a3 b (k + 2) (Finsupp.single v 1)) =
            a3 b (k + 1)
              (a2 V (k + 1) (Finsupp.single v 1))
        rw [ap, aw,
          ih, integralOrderedBoundary_boundary, map_zero, map_zero, sub_zero]
      exact LinearMap.congr_fun h c

theorem integralOrderedPrism_boundary (k : Nat)
    (c : ah V (k + 1)) :
    a2 V (k + 1) (ad b (k + 1) c) +
      ad b k (a2 V k c) =
        c - a3 b (k + 1) c := by
  induction k with
  | zero =>
      have h : (a2 V 1).comp (ad b 1) +
          (ad b 0).comp (a2 V 0) =
          LinearMap.id - a3 b 1 := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change a2 V 1
            (ad b 1 (Finsupp.single v 1)) +
          ad b 0 (a2 V 0 (Finsupp.single v 1)) =
            Finsupp.single v 1 - a3 b 1 (Finsupp.single v 1)
        rw [az, bh]
        simp only [LinearMap.zero_apply, sub_zero, add_zero]
        have hz : a2 V 0
            (Finsupp.single v 1 - a3 b 1 (Finsupp.single v 1)) =
            0 := by
          rw [map_sub, b9, integralOrderedSubdivision_zero]
          exact sub_self _
        rw [aw, hz, map_zero, sub_zero]
      exact LinearMap.congr_fun h c
  | succ k ih =>
      have h : (a2 V (k + 2)).comp
          (ad b (k + 2)) +
          (ad b (k + 1)).comp (a2 V (k + 1)) =
          LinearMap.id - a3 b (k + 2) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change a2 V (k + 2)
            (ad b (k + 2) (Finsupp.single v 1)) +
          ad b (k + 1)
            (a2 V (k + 1) (Finsupp.single v 1)) =
          Finsupp.single v 1 - a3 b (k + 2) (Finsupp.single v 1)
        have ht := ih (a2 V (k + 1) (Finsupp.single v 1))
        rw [integralOrderedBoundary_boundary, map_zero, add_zero] at ht
        have hz : a2 V (k + 1)
            (Finsupp.single v 1 - a3 b (k + 2) (Finsupp.single v 1) -
              ad b (k + 1)
                (a2 V (k + 1) (Finsupp.single v 1))) = 0 := by
          rw [map_sub, map_sub, b9, ht, sub_self]
        rw [az, aw,
          hz, map_zero, sub_zero, sub_add_cancel]
      exact LinearMap.congr_fun h c

theorem be {W : Type v}
    (bW : ∀ n : Nat, (Fin (n + 1) → W) → W) (f : V → W)
    (hb : ∀ (n : Nat) (v : Fin (n + 1) → V), f (b n v) = bW n (f ∘ v))
    (k : Nat) (c : ah V k) :
    ae k f (a3 b k c) =
      a3 bW k (ae k f c) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have h : (ae (k + 1) f).comp (a3 b (k + 1)) =
          (a3 bW (k + 1)).comp (ae (k + 1) f) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change ae (k + 1) f
            (a3 b (k + 1) (Finsupp.single v 1)) =
          a3 bW (k + 1)
            (ae (k + 1) f (Finsupp.single v 1))
        rw [ap, integralOrderedMap_cone, ih,
          integralOrderedMap_boundary, ao,
          ap, hb]
      exact LinearMap.congr_fun h c

theorem integralOrderedPrism_map {W : Type v}
    (bW : ∀ n : Nat, (Fin (n + 1) → W) → W) (f : V → W)
    (hb : ∀ (n : Nat) (v : Fin (n + 1) → V), f (b n v) = bW n (f ∘ v))
    (k : Nat) (c : ah V k) :
    ae (k + 1) f (ad b k c) =
      ad bW k (ae k f c) := by
  induction k with
  | zero => simp only [bh, LinearMap.zero_apply, map_zero]
  | succ k ih =>
      have h : (ae (k + 2) f).comp (ad b (k + 1)) =
          (ad bW (k + 1)).comp (ae (k + 1) f) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change ae (k + 2) f
            (ad b (k + 1) (Finsupp.single v 1)) =
          ad bW (k + 1)
            (ae (k + 1) f (Finsupp.single v 1))
        rw [az, integralOrderedMap_cone,
          (ae (k + 1) f).map_sub,
          (ae (k + 1) f).map_sub,
          ao, be b bW f hb,
          ih, integralOrderedMap_boundary, ao,
          az, hb]
      exact LinearMap.congr_fun h c

theorem integralOrderedSubdivision_support (A : Set V)
    (hA : ∀ (n : Nat) (v : Fin (n + 1) → V), Set.range v ⊆ A → b n v ∈ A)
    (k : Nat) (c : ah V k)
    (hc : ∀ v ∈ c.support, Set.range v ⊆ A) :
    ∀ v ∈ (a3 b k c).support, Set.range v ⊆ A := by
  classical
  induction k with
  | zero => exact hc
  | succ k ih =>
      have hfaces (v : Fin (k + 1) → V) (hv : Set.range v ⊆ A) :
          ∀ w ∈ (a2 V k (Finsupp.single v 1)).support,
            Set.range w ⊆ A := by
        intro w hw
        rw [aj] at hw
        obtain ⟨i, _, hwi⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hw)
        have heq : w = v ∘ i.succAbove :=
          ((Finsupp.mem_support_single _ _ _).mp (Finsupp.support_smul hwi)).1
        subst w
        rintro _ ⟨j, rfl⟩
        exact hv ⟨i.succAbove j, rfl⟩
      intro w hw
      change w ∈ (c.sum (fun v a => a • ag k (b k v)
        (a3 b k
          (a2 V k (Finsupp.single v 1))))).support at hw
      obtain ⟨v, hvc, hw⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum hw)
      have hwcone := Finsupp.support_smul hw
      change w ∈ (Finsupp.mapDomain
        (fun t : Fin k → V => Fin.cons (α := fun _ : Fin (k + 1) => V) (b k v) t)
        (a3 b k
          (a2 V k (Finsupp.single v 1)))).support at hwcone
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

def aa (n : Nat) : Fin (n + 1) → a5 n :=
  fun i => stdSimplex.vertex (S := Real) i

def a4 (d n : Nat)
    (v : Fin (n + 1) → a5 d) : a5 d := by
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

def a8 {d n : Nat}
    (v : Fin (n + 1) → a5 d) :
    C(a5 n, a5 d) where
  toFun x := ⟨∑ i, x.val i • (v i).val,
    (convex_stdSimplex Real (Fin (d + 1))).sum_mem
      (fun i _ => x.property.1 i) x.property.2 (fun i _ => (v i).property)⟩
  continuous_toFun := Continuous.subtype_mk
    (continuous_finsetSum Finset.univ (fun i _ =>
      ((continuous_apply i).comp continuous_subtype_val).smul continuous_const)) _

theorem b4 (d n : Nat)
    (v : Fin (n + 1) → a5 d) :
    (a4 d n v).val =
      ((n + 1 : Real)⁻¹) • ∑ i, (v i).val := rfl

theorem integralSimplexBarycenter_one (d : Nat) (v : Fin 1 → a5 d) :
    a4 d 0 v = v 0 := by
  apply Subtype.ext
  simp [b4]

theorem b7 {d n : Nat}
    (v : Fin (n + 1) → a5 d) (x : a5 n) :
    (a8 v x).val = ∑ i, x.val i • (v i).val := rfl

theorem b6 {d n : Nat}
    (v : Fin (n + 1) → a5 d) (i : Fin (n + 1)) :
    a8 v (aa n i) = v i := by
  apply Subtype.ext
  funext j
  simp [a8, aa, stdSimplex.vertex,
    Pi.single_apply]

theorem b2 (n : Nat) :
    a8 (aa n) = ContinuousMap.id _ := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  funext j
  simp [a8, aa, stdSimplex.vertex,
    Pi.single_apply]

theorem integralSimplexAffine_comp {d n k : Nat}
    (v : Fin (n + 1) → a5 d)
    (w : Fin (k + 1) → a5 n) :
    (a8 v).comp (a8 w) =
      a8 (fun i => a8 v (w i)) := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  simp only [ContinuousMap.comp_apply, b7]
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem bb {d n k : Nat}
    (v : Fin (n + 1) → a5 d)
    (w : Fin (k + 1) → a5 n) :
    a8 v (a4 n k w) =
      a4 d k (fun i => a8 v (w i)) := by
  apply Subtype.ext
  simp only [b7, b4]
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem bg {d n : Nat}
    (v : Fin (n + 2) → a5 d) (i : Fin (n + 2)) :
    (a8 v).comp (ak n i) =
      a8 (v ∘ i.succAbove) := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  simp only [ContinuousMap.comp_apply, b7]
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

theorem integralSimplexBarycenter_dist_le {d n : Nat}
    (v : Fin (n + 1) → a5 d) (D : Real) (hD : 0 ≤ D)
    (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (z : a5 d)
    (hz : z.val ∈ convexHull Real (Set.range (fun i => (v i).val))) :
    dist (a4 d n v) z ≤ (n : Real) / (n + 1) * D := by
  have _ := hD
  have hn : (n + 1 : Real) ≠ 0 := by positivity
  have hmean (j : Fin (n + 1)) :
      (a4 d n v).val - (v j).val =
        (n + 1 : Real)⁻¹ • ∑ i, ((v i).val - (v j).val) := by
    rw [b4]
    funext l
    simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_sub, Pi.mul_apply,
      Pi.add_apply, Pi.natCast_apply, Pi.one_apply, ← mul_assoc,
      inv_mul_cancel₀ hn, one_mul]
  have hvertex (j : Fin (n + 1)) :
      dist (a4 d n v).val (v j).val ≤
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
      Metric.closedBall (a4 d n v).val
        ((n : Real) / (n + 1) * D) := by
    apply convexHull_min _ (convex_closedBall _ _)
    rintro _ ⟨j, rfl⟩
    simpa only [Metric.mem_closedBall, dist_comm] using hvertex j
  change dist (a4 d n v).val z.val ≤ _
  rw [dist_comm]
  exact hball hz

theorem integralSimplexAffine_dist_le {d n : Nat}
    (v : Fin (n + 1) → a5 d) (D : Real) (hD : 0 ≤ D)
    (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (x y : a5 n) : dist (a8 v x)
      (a8 v y) ≤ D := by
  have _ := hD
  have hmem (z : a5 n) :
      (a8 v z).val ∈
        convexHull Real (Set.range (fun i => (v i).val)) := by
    rw [b7]
    apply (convex_convexHull Real _).sum_mem
    · intro i _
      exact z.property.1 i
    · exact z.property.2
    · intro i _
      exact subset_convexHull Real _ ⟨i, rfl⟩
  obtain ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, h⟩ :=
    convexHull_exists_dist_ge2 (hmem x) (hmem y)
  exact h.trans (hv i j)

theorem integralSimplexSubdivision_mesh {d n : Nat}
    (v : Fin (n + 1) → a5 d) (D : Real) (hD : 0 ≤ D)
    (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (w : Fin (n + 1) → a5 d)
    (hw : w ∈ (a3 (a4 d)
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
      rw [ap] at hw
      change w ∈ (Finsupp.mapDomain
        (fun t : Fin (n + 1) → a5 d =>
          Fin.cons (α := fun _ : Fin (n + 2) => a5 d)
            (a4 d (n + 1) v) t)
        (a3 (a4 d) (n + 1)
          (a2 (a5 d) (n + 1)
            (Finsupp.single v 1)))).support at hw
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hw)
      rw [aj, map_sum] at ht
      simp only [map_smul] at ht
      obtain ⟨a, _, hta⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum ht)
      have hta' := Finsupp.support_smul hta
      have hface (i j : Fin (n + 1)) :
          dist ((v ∘ a.succAbove) i) ((v ∘ a.succAbove) j) ≤ D :=
        hv (a.succAbove i) (a.succAbove j)
      have htail := ih (v ∘ a.succAbove) D hD hface t hta'
      let A : Set (a5 d) :=
        {p | p.val ∈ convexHull Real (Set.range (fun i => (v i).val))}
      have hA (m : Nat) (u : Fin (m + 1) → a5 d)
          (hu : Set.range u ⊆ A) : a4 d m u ∈ A := by
        change (a4 d m u).val ∈
          convexHull Real (Set.range (fun i => (v i).val))
        rw [b4, Finset.smul_sum]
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
        integralOrderedSubdivision_support (a4 d)
          A hA (n + 1) _ hunit t hta'
      have hcenter (j : Fin (n + 1)) :
          dist (a4 d (n + 1) v) (t j) ≤
            ((n + 1 : Nat) : Real) / (((n + 1 : Nat) : Real) + 1) * D :=
        integralSimplexBarycenter_dist_le v D hD hv (t j) (htA ⟨j, rfl⟩)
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

theorem integralSimplexSubdivision_iterate_mesh {d n : Nat}
    (r : Nat) (v : Fin (n + 1) → a5 d)
    (D : Real) (hD : 0 ≤ D) (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (w : Fin (n + 1) → a5 d)
    (hw : w ∈ (((a3 (a4 d)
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
      let c := ((a3 (a4 d)
        (n + 1)) ^ r) (Finsupp.single v 1)
      change w ∈ (c.sum (fun u a => a • ag n
        (a4 d n u)
        (a3 (a4 d) n
          (a2 (a5 d) n
            (Finsupp.single u 1))))).support at hw
      obtain ⟨u, hu, hwu⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum hw)
      have hwu' : w ∈ (a3 (a4 d)
          (n + 1) (Finsupp.single u 1)).support := by
        rw [ap]
        exact Finsupp.support_smul hwu
      have huD := ih u hu
      have hbound := integralSimplexSubdivision_mesh u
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

def a7 (d n : Nat) (s : C(a5 d, X)) :
    ah (a5 d) (n + 1) →ₗ[Int]
      (a1 X).X n :=
  letI : MulAction Int ((a1 X).X n) :=
    ((a1 X).X n).isModule.toDistribMulAction.toMulAction
  Finsupp.lsum (N := (a1 X).X n) Int
    (fun v : Fin (n + 1) → a5 d =>
      (LinearMap.id : Int →ₗ[Int] Int).smulRight (M := (a1 X).X n)
        (a0 (s.comp (a8 v)) (ULift.up 1)))

theorem am (d n : Nat)
    (s : C(a5 d, X))
    (v : Fin (n + 1) → a5 d) (a : Int) :
    a7 d n s (Finsupp.single v a) =
      a • a0 (s.comp (a8 v)) (ULift.up 1) := by
  simp only [a7, Finsupp.lsum_single,
    LinearMap.smulRight_apply, LinearMap.id_apply]
  exact int_smul_eq_zsmul ((a1 X).X n).isModule a _

theorem integralTupleRealization_boundary (d n : Nat)
    (s : C(a5 d, X))
    (c : ah (a5 d) (n + 2)) :
    (a1 X).d (n + 1) n (a7 d (n + 1) s c) =
      a7 d n s
        (a2 (a5 d) (n + 1) c) := by
  have h : ((a1 X).d (n + 1) n).hom.comp
        (a7 d (n + 1) s) =
      (a7 d n s).comp
        (a2 (a5 d) (n + 1)) := by
    apply Finsupp.lhom_ext'
    intro v
    apply LinearMap.ext_ring
    change (a1 X).d (n + 1) n
        (a7 d (n + 1) s (Finsupp.single v 1)) =
      a7 d n s
        (a2 (a5 d) (n + 1) (Finsupp.single v 1))
    rw [am, one_smul,
      aj, map_sum]
    simp only [map_zsmul, am, one_smul]
    let ev : (ar.{u} ⟶ (a1 X).X n) →+
        (a1 X).X n :=
      { toFun := fun f => f (ULift.up 1)
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hg := congrArg ev
      (b3 (s.comp (a8 v)))
    rw [map_sum] at hg
    change (a1 X).d (n + 1) n
      (a0 (s.comp (a8 v)) (ULift.up 1)) = _ at hg
    rw [hg]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul]
    apply congrArg (fun x : (a1 X).X n => ((-1 : Int) ^ i.val) • x)
    change a0
        (s.comp ((a8 v).comp (ak n i)))
          (ULift.up 1) =
      a0 (s.comp (a8 (v ∘ i.succAbove)))
        (ULift.up 1)
    rw [bg]
  exact LinearMap.congr_fun h c

theorem bd {d e : Nat} (n : Nat)
    (v : Fin (d + 1) → a5 e) (s : C(a5 e, X))
    (c : ah (a5 d) (n + 1)) :
    a7 d n (s.comp (a8 v)) c =
      a7 e n s
        (ae (n + 1) (a8 v) c) := by
  have h : a7 d n (s.comp (a8 v)) =
      (a7 e n s).comp
        (ae (n + 1) (a8 v)) := by
    apply Finsupp.lhom_ext
    intro w a
    change a7 d n (s.comp (a8 v))
        (Finsupp.single w a) =
      a7 e n s
        (ae (n + 1) (a8 v) (Finsupp.single w a))
    rw [ao, am,
      am]
    apply congrArg (fun x : (a1 X).X n => a • x)
    change a0
        (s.comp ((a8 v).comp (a8 w)))
          (ULift.up 1) =
      a0
        (s.comp (a8 ((a8 v) ∘ w))) (ULift.up 1)
    rw [integralSimplexAffine_comp]
    rfl
  exact LinearMap.congr_fun h c

theorem integralTupleRealization_small (U : I → Set X) (d n : Nat)
    (s : C(a5 d, X)) (hs : b5 U s)
    (c : ah (a5 d) (n + 1)) :
    a7 d n s c ∈ a6 U n := by
  classical
  have hgen (v : Fin (n + 1) → a5 d) (a : Int) :
      a7 d n s (Finsupp.single v a) ∈
        a6 U n := by
    rw [am]
    apply (a6 U n).toAddSubgroup.zsmul_mem
    apply Submodule.subset_span
    refine ⟨⟨s.comp (a8 v), ?_⟩, rfl⟩
    rcases hs with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact hi ⟨a8 v z, rfl⟩
  rw [← Finsupp.sum_single c]
  change a7 d n s
    (∑ v ∈ c.support, Finsupp.single v (c v)) ∈ a6 U n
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

def ac (X : Type u) [TopologicalSpace X] :
    a1 X ⟶ a1 X := by
  classical
  let R (n : Nat) (s : C(a5 n, X)) :=
    a7 n n s
      (a3 (a4 n) (n + 1)
        (Finsupp.single (aa n) 1))
  let F (n : Nat) : (a1 X).X n ⟶ (a1 X).X n :=
    letI : MulAction Int ((a1 X).X n) :=
      ((a1 X).X n).isModule.toDistribMulAction.toMulAction
    ModuleCat.ofHom
      ((Finsupp.lsum (N := (a1 X).X n) Int
        (fun s : C(a5 n, X) =>
          (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
            (M := (a1 X).X n) (R n s))).comp
        (ab X n).toLinearMap)
  have hF (n : Nat) (s : C(a5 n, X)) (a : ULift.{u} Int) :
      F n (a0 s a) = a.down • R n s := by
    let : MulAction Int ((a1 X).X n) :=
      ((a1 X).X n).isModule.toDistribMulAction.toMulAction
    change (Finsupp.lsum (N := (a1 X).X n) Int
      (fun t : C(a5 n, X) =>
        (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
          (M := (a1 X).X n) (R n t)))
      (ab X n (a0 s a)) = _
    rw [ai, Finsupp.lsum_single,
      LinearMap.smulRight_apply]
    exact int_smul_eq_zsmul ((a1 X).X n).isModule a.down _
  have hface (n : Nat) (s : C(a5 (n + 1), X)) (i : Fin (n + 2)) :
      R n (s.comp (ak n i)) =
        a7 (n + 1) n s
          (a3 (a4 (n + 1)) (n + 1)
            (Finsupp.single (aa (n + 1) ∘ i.succAbove) 1)) := by
    let w := aa (n + 1) ∘ i.succAbove
    have hw : a8 w = ak n i := by
      simpa only [w, b2, ContinuousMap.id_comp] using
        (bg (aa (n + 1)) i).symm
    have hb (k : Nat) (v : Fin (k + 1) → a5 n) :
        a8 w (a4 n k v) =
          a4 (n + 1) k (a8 w ∘ v) :=
      bb w v
    have hvertex : a8 w ∘ aa n = w := by
      funext j
      exact b6 w j
    dsimp only [R]
    rw [← hw, bd,
      be (a4 n)
        (a4 (n + 1)) (a8 w) hb,
      ao, hvertex]
  have hunit (n : Nat) (s : C(a5 (n + 1), X)) :
      (a1 X).d (n + 1) n
          (F (n + 1) (a0 s (ULift.up 1))) =
        F n ((a1 X).d (n + 1) n
          (a0 s (ULift.up 1))) := by
    let ev : (ar.{u} ⟶ (a1 X).X n) →+
        (a1 X).X n :=
      { toFun := fun f => f (ULift.up 1)
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hd := congrArg ev (b3 s)
    rw [map_sum] at hd
    change (a1 X).d (n + 1) n
      (a0 s (ULift.up 1)) = _ at hd
    rw [hF, one_smul, hd, map_sum]
    dsimp only [R]
    rw [integralTupleRealization_boundary, b9,
      aj, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [map_zsmul]
    have hFi : F n (ev (a0 (s.comp (ak n i)))) =
        R n (s.comp (ak n i)) := by
      change F n (a0 (s.comp (ak n i)) (ULift.up 1)) = _
      exact (hF n _ (ULift.up 1)).trans (one_zsmul _)
    exact congrArg (fun c : (a1 X).X n => ((-1 : Int) ^ i.val) • c)
      ((hface n s i).symm.trans hFi.symm)
  refine { f := F, comm' := ?_ }
  intro i j hij
  change j + 1 = i at hij
  subst i
  apply SSet.chainComplex_hom_ext
  intro x
  obtain ⟨s, rfl⟩ :=
    ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋j + 1⦌)).symm.surjective x
  change (CategoryStruct.comp (a0 s ) ( ((CategoryStruct.comp (F (j + 1) ) ( (a1 X).d (j + 1) j))))) =
    (CategoryStruct.comp (a0 s ) ( ((CategoryStruct.comp ((a1 X).d (j + 1) j ) ( F j)))))
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  have ha : a = a.down • (ULift.up 1 : ULift.{u} Int) := by
    apply ULift.ext
    simp
  change (a1 X).d (j + 1) j (F (j + 1) (a0 s a)) =
    F j ((a1 X).d (j + 1) j (a0 s a))
  rw [ha]
  simp only [map_zsmul]
  exact congrArg (fun c : (a1 X).X j => a.down • c) (hunit j s)

def ay (X : Type u) [TopologicalSpace X] :
    Homotopy (𝟙 (a1 X)) (ac X) := by
  classical
  let R (n : Nat) (s : C(a5 n, X)) :=
    a7 n (n + 1) s
      (ad (a4 n) (n + 1)
        (Finsupp.single (aa n) 1))
  let T (n : Nat) : (a1 X).X n ⟶ (a1 X).X (n + 1) :=
    letI : MulAction Int ((a1 X).X (n + 1)) :=
      ((a1 X).X (n + 1)).isModule.toDistribMulAction.toMulAction
    ModuleCat.ofHom
      ((Finsupp.lsum (N := (a1 X).X (n + 1)) Int
        (fun s : C(a5 n, X) =>
          (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
            (M := (a1 X).X (n + 1)) (R n s))).comp
        (ab X n).toLinearMap)
  let P (i j : Nat) : (a1 X).X i ⟶ (a1 X).X j :=
    if h : i + 1 = j then (CategoryStruct.comp (T i ) ( eqToHom (congrArg (fun k => (a1 X).X k) h)))
    else 0
  have hT (n : Nat) (s : C(a5 n, X)) (a : ULift.{u} Int) :
      T n (a0 s a) = a.down • R n s := by
    let : MulAction Int ((a1 X).X (n + 1)) :=
      ((a1 X).X (n + 1)).isModule.toDistribMulAction.toMulAction
    change (Finsupp.lsum (N := (a1 X).X (n + 1)) Int
      (fun t : C(a5 n, X) =>
        (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
          (M := (a1 X).X (n + 1)) (R n t)))
      (ab X n (a0 s a)) = _
    rw [ai, Finsupp.lsum_single,
      LinearMap.smulRight_apply]
    exact int_smul_eq_zsmul ((a1 X).X (n + 1)).isModule a.down _
  have hS (n : Nat) (s : C(a5 n, X)) :
      (ac X).f n (a0 s (ULift.up 1)) =
        a7 n n s
          (a3 (a4 n) (n + 1)
            (Finsupp.single (aa n) 1)) := by
    let Q (t : C(a5 n, X)) :=
      a7 n n t
        (a3 (a4 n) (n + 1)
          (Finsupp.single (aa n) 1))
    let : MulAction Int ((a1 X).X n) :=
      ((a1 X).X n).isModule.toDistribMulAction.toMulAction
    change (Finsupp.lsum (N := (a1 X).X n) Int
      (fun t : C(a5 n, X) =>
        (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
          (M := (a1 X).X n) (Q t)))
      (ab X n (a0 s (ULift.up 1))) = Q s
    rw [ai, Finsupp.lsum_single,
      LinearMap.smulRight_apply]
    exact (int_smul_eq_zsmul ((a1 X).X n).isModule 1 _).trans (one_zsmul _)
  have hface (n : Nat) (s : C(a5 (n + 1), X)) (i : Fin (n + 2)) :
      R n (s.comp (ak n i)) =
        a7 (n + 1) (n + 1) s
          (ad (a4 (n + 1)) (n + 1)
            (Finsupp.single (aa (n + 1) ∘ i.succAbove) 1)) := by
    let w := aa (n + 1) ∘ i.succAbove
    have hw : a8 w = ak n i := by
      simpa only [w, b2, ContinuousMap.id_comp] using
        (bg (aa (n + 1)) i).symm
    have hb (k : Nat) (v : Fin (k + 1) → a5 n) :
        a8 w (a4 n k v) =
          a4 (n + 1) k (a8 w ∘ v) :=
      bb w v
    have hvertex : a8 w ∘ aa n = w := by
      funext j
      exact b6 w j
    dsimp only [R]
    rw [← hw, bd,
      integralOrderedPrism_map (a4 n)
        (a4 (n + 1)) (a8 w) hb,
      ao, hvertex]
  have hunit (n : Nat) (s : C(a5 n, X)) :
      a0 s (ULift.up 1) =
        (dNext n P + prevD n P + (ac X).f n)
          (a0 s (ULift.up 1)) := by
    cases n with
    | zero =>
        have hzero : T 0 (a0 s (ULift.up 1)) = 0 := by
          rw [hT]
          dsimp only [R]
          rw [integralOrderedPrism_one _ (integralSimplexBarycenter_one 0),
            LinearMap.zero_apply, map_zero]
          exact one_zsmul _
        rw [dNext_eq_zero P 0 (by simp),
          prevD_eq P (show (ComplexShape.down Nat).Rel 1 0 from rfl)]
        simp only [P, dif_pos rfl, eqToHom_refl, Category.comp_id]
        change a0 s (ULift.up 1) =
          0 + (a1 X).d 1 0 (T 0 (a0 s (ULift.up 1))) +
            (ac X).f 0 (a0 s (ULift.up 1))
        rw [hzero, map_zero, zero_add, zero_add, hS]
        rw [integralOrderedSubdivision_one _ (integralSimplexBarycenter_one 0)]
        simp only [LinearMap.id_apply, am,
          one_smul, b2, ContinuousMap.comp_id]
    | succ n =>
        let ev : (ar.{u} ⟶ (a1 X).X n) →+
            (a1 X).X n :=
          { toFun := fun f => f (ULift.up 1)
            map_zero' := rfl
            map_add' := fun _ _ => rfl }
        have hd := congrArg ev (b3 s)
        rw [map_sum] at hd
        change (a1 X).d (n + 1) n
          (a0 s (ULift.up 1)) = _ at hd
        have htd : T n ((a1 X).d (n + 1) n
            (a0 s (ULift.up 1))) =
          a7 (n + 1) (n + 1) s
            (ad (a4 (n + 1)) (n + 1)
              (a2 (a5 (n + 1)) (n + 1)
                (Finsupp.single (aa (n + 1)) 1))) := by
          rw [hd, map_sum, aj, map_sum, map_sum]
          apply Finset.sum_congr rfl
          intro i _
          simp only [map_zsmul]
          have hTi : T n (ev (a0 (s.comp (ak n i)))) =
              R n (s.comp (ak n i)) := by
            change T n
              (a0 (s.comp (ak n i)) (ULift.up 1)) = _
            exact (hT n _ (ULift.up 1)).trans (one_zsmul _)
          exact congrArg (fun c : (a1 X).X (n + 1) =>
            ((-1 : Int) ^ i.val) • c) (hTi.trans (hface n s i))
        have hpr := congrArg (a7 (n + 1) (n + 1) s)
          (integralOrderedPrism_boundary (a4 (n + 1))
            (n + 1) (Finsupp.single (aa (n + 1)) 1))
        rw [map_add, map_sub, am, one_smul,
          b2, ContinuousMap.comp_id] at hpr
        rw [dNext_eq P (show (ComplexShape.down Nat).Rel (n + 1) n from rfl),
          prevD_eq P (show (ComplexShape.down Nat).Rel (n + 2) (n + 1) from rfl)]
        simp only [P, dif_pos rfl, eqToHom_refl, Category.comp_id]
        change a0 s (ULift.up 1) =
          T n ((a1 X).d (n + 1) n (a0 s (ULift.up 1))) +
            (a1 X).d (n + 2) (n + 1)
              (T (n + 1) (a0 s (ULift.up 1))) +
            (ac X).f (n + 1)
              (a0 s (ULift.up 1))
        rw [htd, hT, one_smul, hS]
        dsimp only [R]
        rw [integralTupleRealization_boundary]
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
    change (CategoryStruct.comp (a0 s ) ( 𝟙 ((a1 X).X n))) =
      (CategoryStruct.comp (a0 s ) (
        (dNext n P + prevD n P + (ac X).f n)))
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    have ha : a = a.down • (ULift.up 1 : ULift.{u} Int) := by
      apply ULift.ext
      simp
    change a0 s a =
      (dNext n P + prevD n P + (ac X).f n)
        (a0 s a)
    rw [ha]
    simp only [map_zsmul]
    exact congrArg (fun c : (a1 X).X n => a.down • c) (hunit n s)

def ba (X : Type u) [TopologicalSpace X] (k : Nat) :
    a1 X ⟶ a1 X :=
  let S : CategoryTheory.End (a1 X) :=
    CategoryTheory.End.of (ac X)
  CategoryTheory.End.asHom (S ^ k)

def bc (X : Type u) [TopologicalSpace X]
    (k : Nat) : Homotopy (𝟙 (a1 X)) (ba X k) := by
  classical
  let S : CategoryTheory.End (a1 X) :=
    CategoryTheory.End.of (ac X)
  let T := ay X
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
  have hc (r i : Nat) : 𝟙 ((a1 X).X i) =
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

theorem integralSubdivision_small (U : I → Set X) (n : Nat)
    (c : (a1 X).X n) (hc : c ∈ a6 U n) :
    (ac X).f n c ∈ a6 U n := by
  have hle : a6 U n ≤
      (a6 U n).comap ((ac X).f n).hom := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s, rfl⟩
    change (ac X).f n
      (a0 s.val (ULift.up 1)) ∈ a6 U n
    have hS : (ac X).f n
        (a0 s.val (ULift.up 1)) =
      a7 n n s.val
        (a3 (a4 n) (n + 1)
          (Finsupp.single (aa n) 1)) := by
      let Q (t : C(a5 n, X)) :=
        a7 n n t
          (a3 (a4 n) (n + 1)
            (Finsupp.single (aa n) 1))
      let : MulAction Int ((a1 X).X n) :=
        ((a1 X).X n).isModule.toDistribMulAction.toMulAction
      change (Finsupp.lsum (N := (a1 X).X n) Int
        (fun t : C(a5 n, X) =>
          (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
            (M := (a1 X).X n) (Q t)))
        (ab X n (a0 s.val (ULift.up 1))) = Q s.val
      rw [ai, Finsupp.lsum_single,
        LinearMap.smulRight_apply]
      exact (int_smul_eq_zsmul ((a1 X).X n).isModule 1 _).trans (one_zsmul _)
    rw [hS]
    exact integralTupleRealization_small U n n s.val s.property _
  exact hle hc

theorem integralIteratedSubdivisionPrism_small (U : I → Set X) (k i j : Nat)
    (c : (a1 X).X i) (hc : c ∈ a6 U i) :
    (bc X k).hom i j c ∈ a6 U j := by
  let S : CategoryTheory.End (a1 X) :=
    CategoryTheory.End.of (ac X)
  have hpow (r n : Nat) (c : (a1 X).X n)
      (hc : c ∈ a6 U n) :
      (CategoryTheory.End.asHom (S ^ r)).f n c ∈ a6 U n := by
    induction r with
    | zero => simpa using hc
    | succ r ih =>
        rw [pow_succ', CategoryTheory.End.mul_def]
        exact integralSubdivision_small U n _ ih
  have hT (a b : Nat) (c : (a1 X).X a)
      (hc : c ∈ a6 U a) :
      (ay X).hom a b c ∈ a6 U b := by
    by_cases hab : a + 1 = b
    · subst b
      have hle : a6 U a ≤ (a6 U (a + 1)).comap
          ((ay X).hom a (a + 1)).hom := by
        apply Submodule.span_le.mpr
        rintro _ ⟨s, rfl⟩
        change (ay X).hom a (a + 1)
          (a0 s.val (ULift.up 1)) ∈ a6 U (a + 1)
        have hgen : (ay X).hom a (a + 1)
            (a0 s.val (ULift.up 1)) =
          a7 a (a + 1) s.val
            (ad (a4 a) (a + 1)
              (Finsupp.single (aa a) 1)) := by
          let Q (t : C(a5 a, X)) :=
            a7 a (a + 1) t
              (ad (a4 a) (a + 1)
                (Finsupp.single (aa a) 1))
          let : MulAction Int ((a1 X).X (a + 1)) :=
            ((a1 X).X (a + 1)).isModule.toDistribMulAction.toMulAction
          simp only [ay, dif_pos rfl, eqToHom_refl]
          change (Finsupp.lsum (N := (a1 X).X (a + 1)) Int
            (fun t : C(a5 a, X) =>
              (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
                (M := (a1 X).X (a + 1)) (Q t)))
            (ab X a (a0 s.val (ULift.up 1))) = Q s.val
          rw [ai, Finsupp.lsum_single,
            LinearMap.smulRight_apply]
          exact (int_smul_eq_zsmul ((a1 X).X (a + 1)).isModule 1 _).trans (one_zsmul _)
        rw [hgen]
        exact integralTupleRealization_small U a (a + 1) s.val s.property _
      exact hle hc
    · rw [(ay X).zero a b hab]
      exact (a6 U b).zero_mem
  change ((∑ r ∈ Finset.range k,
    (CategoryStruct.comp ((CategoryTheory.End.asHom (S ^ r)).f i ) ( (ay X).hom i j))).hom) c ∈ _
  rw [ModuleCat.hom_sum, LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro r _
  exact hT i j _ (hpow r i c hc)

theorem integral_subdivision_eventually_small (U : I → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcover : (⋃ i, U i) = Set.univ)
    (n : Nat) (c : (a1 X).X n) :
    ∃ k : Nat, (ba X k).f n c ∈ a6 U n := by
  let S : CategoryTheory.End (a1 X) :=
    CategoryTheory.End.of (ac X)
  have hS (m : Nat) (s : C(a5 m, X)) :
      (ac X).f m (a0 s (ULift.up 1)) =
        a7 m m s
          (a3 (a4 m) (m + 1)
            (Finsupp.single (aa m) 1)) := by
    let Q (t : C(a5 m, X)) :=
      a7 m m t
        (a3 (a4 m) (m + 1)
          (Finsupp.single (aa m) 1))
    let : MulAction Int ((a1 X).X m) :=
      ((a1 X).X m).isModule.toDistribMulAction.toMulAction
    change (Finsupp.lsum (N := (a1 X).X m) Int
      (fun t : C(a5 m, X) =>
        (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
          (M := (a1 X).X m) (Q t)))
      (ab X m (a0 s (ULift.up 1))) = Q s
    rw [ai, Finsupp.lsum_single,
      LinearMap.smulRight_apply]
    exact (int_smul_eq_zsmul ((a1 X).X m).isModule 1 _).trans (one_zsmul _)
  -- This identifies the actual chain-map iterate with the geometric ordered iterate.
  have hreal (d m : Nat) (s : C(a5 d, X))
      (b : ah (a5 d) (m + 1)) :
      (ac X).f m (a7 d m s b) =
        a7 d m s
          (a3 (a4 d) (m + 1) b) := by
    have he : ((ac X).f m).hom.comp
          (a7 d m s) =
        (a7 d m s).comp
          (a3 (a4 d) (m + 1)) := by
      apply Finsupp.lhom_ext'
      intro w
      apply LinearMap.ext_ring
      change (ac X).f m
          (a7 d m s (Finsupp.single w 1)) =
        a7 d m s
          (a3 (a4 d) (m + 1)
            (Finsupp.single w 1))
      have hb (k : Nat) (v : Fin (k + 1) → a5 m) :
          a8 w (a4 m k v) =
            a4 d k (a8 w ∘ v) :=
        bb w v
      have hvertex : a8 w ∘ aa m = w := by
        funext i
        exact b6 w i
      rw [am, one_smul, hS,
        bd,
        be (a4 m)
          (a4 d) (a8 w) hb,
        ao, hvertex]
    exact LinearMap.congr_fun he b
  have hiter (r d m : Nat) (s : C(a5 d, X))
      (b : ah (a5 d) (m + 1)) :
      (CategoryTheory.End.asHom (S ^ r)).f m (a7 d m s b) =
        a7 d m s
          ((a3 (a4 d) (m + 1) ^ r) b) := by
    induction r with
    | zero => rfl
    | succ r ih =>
        rw [pow_succ', CategoryTheory.End.mul_def]
        change (ac X).f m
            ((CategoryTheory.End.asHom (S ^ r)).f m (a7 d m s b)) = _
        rw [ih, hreal, pow_succ', Module.End.mul_apply]
  have hpow (r m : Nat) (b : (a1 X).X m)
      (hb : b ∈ a6 U m) :
      (CategoryTheory.End.asHom (S ^ r)).f m b ∈ a6 U m := by
    induction r with
    | zero => simpa using hb
    | succ r ih =>
        rw [pow_succ', CategoryTheory.End.mul_def]
        exact integralSubdivision_small U m _ ih
  have hgen (s : C(a5 n, X)) :
      ∃ r : Nat, (CategoryTheory.End.asHom (S ^ r)).f n
        (a0 s (ULift.up 1)) ∈ a6 U n := by
    cases n with
    | zero =>
        have hx : s (aa 0 0) ∈ ⋃ i, U i := by
          rw [hcover]
          exact Set.mem_univ _
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
        have hs : b5 U s := by
          refine ⟨i, ?_⟩
          rintro _ ⟨z, rfl⟩
          simpa only [Subsingleton.elim z (aa 0 0)] using hi
        refine ⟨0, ?_⟩
        change a0 s (ULift.up 1) ∈ a6 U 0
        exact Submodule.subset_span ⟨⟨s, hs⟩, rfl⟩
    | succ m =>
        let V : I → Set (a5 (m + 1)) := fun i => s ⁻¹' U i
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
        let b := (a3 (a4 (m + 1))
          (m + 2) ^ r) (Finsupp.single (aa (m + 1)) 1)
        have hvertices (i j : Fin (m + 2)) :
            dist (aa (m + 1) i)
              (aa (m + 1) j) ≤ 1 := by
          exact (Metric.dist_le_diam_of_mem
            (isCompact_stdSimplex Real (Fin (m + 2))).isBounded
            (aa (m + 1) i).property
            (aa (m + 1) j).property).trans diam_stdSimplex_le
        have hsmall (w : Fin (m + 2) → a5 (m + 1)) (hw : w ∈ b.support) :
            b5 U (s.comp (a8 w)) := by
          have hmesh : ∀ i j, dist (w i) (w j) ≤ q ^ r := by
            simpa only [q, mul_one] using
              integralSimplexSubdivision_iterate_mesh r (aa (m + 1))
                1 zero_le_one hvertices w hw
          obtain ⟨i, hi⟩ := hball (w 0) (Set.mem_univ _)
          refine ⟨i, ?_⟩
          rintro _ ⟨z, rfl⟩
          apply hi
          change dist (a8 w z) (w 0) < δ
          have hd := integralSimplexAffine_dist_le w (q ^ r) (pow_nonneg hq0 r)
            hmesh z (aa (m + 1) 0)
          rw [b6] at hd
          exact hd.trans_lt hr
        have hbase : a7 (m + 1) (m + 1) s
            (Finsupp.single (aa (m + 1)) 1) =
              a0 s (ULift.up 1) := by
          rw [am, one_smul,
            b2, ContinuousMap.comp_id]
        refine ⟨r, ?_⟩
        rw [← hbase, hiter]
        change a7 (m + 1) (m + 1) s b ∈ a6 U (m + 1)
        rw [← Finsupp.sum_single b]
        change a7 (m + 1) (m + 1) s
          (∑ w ∈ b.support, Finsupp.single w (b w)) ∈ a6 U (m + 1)
        rw [map_sum]
        apply Submodule.sum_mem
        intro w hw
        rw [am]
        apply (a6 U (m + 1)).toAddSubgroup.zsmul_mem
        exact Submodule.subset_span ⟨⟨_, hsmall w hw⟩, rfl⟩
  choose count hcount using hgen
  let k := (ab X n c).support.sup count
  refine ⟨k, ?_⟩
  change (CategoryTheory.End.asHom (S ^ k)).f n c ∈ a6 U n
  rw [integral_chain_finite_representation n c, map_sum]
  apply Submodule.sum_mem
  intro s hs
  let a := ab X n c s
  have ha : a = a.down • (ULift.up 1 : ULift.{u} Int) := by
    apply ULift.ext
    simp
  change (CategoryTheory.End.asHom (S ^ k)).f n (a0 s a) ∈ _
  rw [ha]
  simp only [map_zsmul]
  apply (a6 U n).toAddSubgroup.zsmul_mem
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

private theorem integralHomologyπ_eq_zero_iff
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

private theorem integralSmall_boundary
    {X : Type u} [TopologicalSpace X] {I : Type v}
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = Set.univ) (n : Nat)
    (c : (a1 X).X n)
    (hc : (a1 X).d n (n - 1) c = 0)
    (hsmall : c ∈ a6 U n)
    (b : (a1 X).X (n + 1))
    (hb : (a1 X).d (n + 1) n b = c) :
    ∃ b' : (a1 X).X (n + 1),
      b' ∈ a6 U (n + 1) ∧
      (a1 X).d (n + 1) n b' = c := by
  obtain ⟨k, hk⟩ := integral_subdivision_eventually_small U hU hcover (n + 1) b
  let K := a1 X
  let S := ba X k
  let H := bc X k
  refine ⟨S.f (n + 1) b + H.hom n (n + 1) c,
    (a6 U (n + 1)).add_mem hk
      (integralIteratedSubdivisionPrism_small U k n (n + 1) c hsmall), ?_⟩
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
theorem integralSmallChainInclusion_homology_isIso
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = Set.univ) (n : Nat) :
    IsIso (HomologicalComplex.homologyMap (af U) n) := by
  let K := a1 X
  let L := ax U
  let f := af U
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
    obtain ⟨b, hb⟩ := (integralHomologyπ_eq_zero_iff K n _).mp hz0
    rw [hi] at hb
    let c := L.iCycles n z
    have hc : K.d n (n - 1) (f.f n c) = 0 := by
      have he := congrArg (fun q => q c) (f.comm n (n - 1))
      change K.d n (n - 1) (f.f n c) = f.f (n - 1) (L.d n (n - 1) c) at he
      have hcz : L.d n (n - 1) c = 0 :=
        congrArg (fun q => q z) (L.iCycles_d n (n - 1))
      rw [hcz, map_zero] at he
      exact he
    obtain ⟨b', hb'small, hb'⟩ := integralSmall_boundary U hU hcover n
      (f.f n c) hc c.property b hb
    have hzsmall : L.homologyπ n z = 0 := by
      apply (integralHomologyπ_eq_zero_iff L n z).mpr
      refine ⟨⟨b', hb'small⟩, ?_⟩
      apply Subtype.ext
      exact hb'
    exact hz.symm.trans hzsmall
  have hsurj : Function.Surjective (HomologicalComplex.homologyMap f n) := by
    intro y
    obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ n)).mp inferInstance y
    obtain ⟨k, hk⟩ := integral_subdivision_eventually_small U hU hcover n (K.iCycles n z)
    let S := ba X k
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
        (bc X k).homologyMap_eq n |>.symm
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
theorem integralSmallChainInclusion_quasiIso
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = Set.univ) :
    QuasiIso (af U) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact integralSmallChainInclusion_homology_isIso U hU hcover n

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

private theorem integralSubspaceChains_small (U : I → Set X) (A : Set X)
    (n : Nat) (c : (a1 A).X n)
    (hc : c ∈ a6 (fun i => (Subtype.val : A → X) ⁻¹' U i) n) :
    (a9 A).f n c ∈ a6 U n := by
  let V : I → Set A := fun i => (Subtype.val : A → X) ⁻¹' U i
  have hle : a6 V n ≤
      (a6 U n).comap ((a9 A).f n).hom := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s, rfl⟩
    let v : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
    have he := congrArg (fun q => q (ULift.up 1)) (bf s.val v)
    change (a9 A).f n (a0 s.val (ULift.up 1)) =
      a0 (v.comp s.val) (ULift.up 1) at he
    change (a9 A).f n (a0 s.val (ULift.up 1))
      ∈ a6 U n
    rw [he]
    apply Submodule.subset_span
    refine ⟨⟨v.comp s.val, ?_⟩, rfl⟩
    obtain ⟨i, hi⟩ := s.property
    refine ⟨i, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact hi ⟨z, rfl⟩
  exact hle hc

/-- The subspace-chain inclusion restricted to small chains. -/
def au (U : I → Set X) (A : Set X) :
    ax (fun i => (Subtype.val : A → X) ⁻¹' U i) ⟶
      ax U where
  f n := by
    let V : I → Set A := fun i => (Subtype.val : A → X) ⁻¹' U i
    letI : Module Int (a6 V n) := (a6 V n).module
    letI : Module Int (a6 U n) := (a6 U n).module
    exact ModuleCat.ofHom (LinearMap.codRestrict (a6 U n)
      (((a9 A).f n).hom.domRestrict (a6 V n))
      (fun c => integralSubspaceChains_small U A n c.val c.property))
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    apply Subtype.ext
    exact congrArg (fun q => q c.val) ((a9 A).comm i j)

theorem b1 (U : I → Set X) (A : Set X) :
    (CategoryStruct.comp (au U A ) ( af U)) =
      (CategoryStruct.comp (af (fun i => (Subtype.val : A → X) ⁻¹' U i) ) (
        a9 A)) := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  rfl

theorem integralSmallSubspaceChains_mono (U : I → Set X) (A : Set X) :
    Mono (au U A) := by
  let : Mono (a9 A) := integralSubspaceChains_mono A
  apply HomologicalComplex.mono_of_mono_f
  intro n
  apply (ModuleCat.mono_iff_injective _).mpr
  intro a b h
  apply Subtype.ext
  apply (ModuleCat.mono_iff_injective ((a9 A).f n)).mp inferInstance
  exact congrArg Subtype.val h

/-- The actual cokernel complex of small chains of the subspace. -/
abbrev integralSmallRelativeChains (U : I → Set X) (A : Set X) :
    ChainComplex (ModuleCat.{u} Int) Nat :=
  cokernel (au U A)

abbrev integralSmallRelativeProjection (U : I → Set X) (A : Set X) :
    ax U ⟶ integralSmallRelativeChains U A :=
  cokernel.π (au U A)

/-- The canonical relative comparison induced by the two small-chain inclusions. -/
def b0 (U : I → Set X) (A : Set X) :
    integralSmallRelativeChains U A ⟶ b8 A :=
  cokernel.map (au U A) (a9 A)
    (af (fun i => (Subtype.val : A → X) ⁻¹' U i))
    (af U) (b1 U A)

theorem integralSmallRelativeComparison_projection (U : I → Set X) (A : Set X) :
    (CategoryStruct.comp (integralSmallRelativeProjection U A ) ( b0 U A)) =
      (CategoryStruct.comp (af U ) ( aq A)) :=
  cokernel.π_desc _ _ _

/-- Small relative chains compute relative integral homology for every open cover. -/
theorem integralSmallRelativeComparison_quasiIso
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = Set.univ) (A : Set X) :
    QuasiIso (b0 U A) := by
  let V : I → Set A := fun i => (Subtype.val : A → X) ⁻¹' U i
  have hV : ∀ i, IsOpen (V i) := fun i => (hU i).preimage continuous_subtype_val
  have hcoverV : (⋃ i, V i) = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro a
    have ha : a.val ∈ ⋃ i, U i := by rw [hcover]; exact Set.mem_univ _
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  let S := ShortComplex.cokernelSequence (au U A)
  have hS : S.ShortExact :=
    { exact := ShortComplex.cokernelSequence_exact _
      mono_f := integralSmallSubspaceChains_mono U A }
  let φ : S ⟶ integralPairSequence A :=
    { τ₁ := af V
      τ₂ := af U
      τ₃ := b0 U A
      comm₁₂ := b1 U A
      comm₂₃ := (integralSmallRelativeComparison_projection U A).symm }
  exact HomologicalComplex.HomologySequence.quasiIso_τ₃ φ hS
    (integralPairSequence_shortExact A)
    (integralSmallChainInclusion_quasiIso V hV hcoverV)
    (integralSmallChainInclusion_quasiIso U hU hcover)

theorem integralSmallRelativeComparison_homology_isIso
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = Set.univ) (A : Set X) (n : Nat) :
    IsIso (HomologicalComplex.homologyMap (b0 U A) n) := by
  let := integralSmallRelativeComparison_quasiIso U hU hcover A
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

private theorem integralCokernelMap_isIso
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
theorem integral_open_cover_excision
    (A B : Set X) (hA : IsOpen A) (hB : IsOpen B)
    (hcover : A ∪ B = Set.univ) (n : Nat) :
    IsIso (HomologicalComplex.homologyMap
      (bi (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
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
  let jA := af UA
  let jB := af UB
  let j := af U
  let : IsIso jA := integralSmallChainInclusion_isIso_of_univ UA true hUA
  let : IsIso jB := integralSmallChainInclusion_isIso_of_univ UB false hUB
  let f := a9 AB
  let g := au U A
  let q := (CategoryStruct.comp (inv jB ) ( au U B))
  let a : C(AB, A) := ⟨fun x => ⟨x.val.val, x.property⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  let t := al.map (TopCat.ofHom a)
  let p := (CategoryStruct.comp (t ) ( inv jA))
  have hg : (CategoryStruct.comp (g ) ( j)) = (CategoryStruct.comp (jA ) ( a9 A)) :=
    b1 U A
  have hq : (CategoryStruct.comp (q ) ( j)) = a9 B := by
    dsimp only [q]
    rw [Category.assoc, b1 U B,
      ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
  have ht : (CategoryStruct.comp (f ) ( a9 B)) = (CategoryStruct.comp (t ) ( a9 A)) := by
    change (CategoryStruct.comp (al.map _ ) ( al.map _)) =
      (CategoryStruct.comp (al.map _ ) ( al.map _))
    rw [← Functor.map_comp, ← Functor.map_comp]
    rfl
  have w : (CategoryStruct.comp (f ) ( q)) = (CategoryStruct.comp (p ) ( g)) := by
    let : Mono j := integralSmallChainInclusion_mono U
    apply (cancel_mono j).mp
    rw [Category.assoc, hq, Category.assoc, hg]
    dsimp only [p]
    rw [Category.assoc, ← Category.assoc (inv jA), IsIso.inv_hom_id,
      Category.id_comp, ht]
  let r := cokernel.map f g p q w
  have hqval (m : Nat) (b : (a1 B).X m) :
      j.f m (q.f m b) = (a9 B).f m b :=
    congrArg (fun k => k.f m b) hq
  have hgval (m : Nat) (a' : (ax UA).X m) :
      j.f m (g.f m a') = (a9 A).f m (jA.f m a') :=
    congrArg (fun k => k.f m a') hg
  have hspan (m : Nat) (d : (ax U).X m) :
      ∃ (b : (a1 B).X m) (c : (ax UA).X m),
        q.f m b + g.f m c = d := by
    have hd : d.val ∈ LinearMap.range ((a9 A).f m).hom ⊔
        LinearMap.range ((a9 B).f m).hom := by
      rw [← integralSmallChains_two_eq_sup A B m]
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
  have hinter (m : Nat) (b : (a1 B).X m)
      (hb : q.f m b ∈ LinearMap.range (g.f m).hom) :
      b ∈ LinearMap.range (f.f m).hom := by
    apply (integralSubspaceChains_range_preimage A B m b).mp
    obtain ⟨a', ha'⟩ := hb
    refine ⟨jA.f m a', ?_⟩
    have he := congrArg (j.f m) ha'
    rw [hgval, hqval] at he
    exact he
  let : IsIso r := integralCokernelMap_isIso f g p q w hspan hinter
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
  let c := b0 U A
  have hr : (CategoryStruct.comp (aq AB ) ( r)) = (CategoryStruct.comp (q ) ( integralSmallRelativeProjection U A)) :=
    cokernel.π_desc _ _ _
  have hfactor : (CategoryStruct.comp (r ) ( c)) = bi
      (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
      (A := AB) (B := A) (fun _ hb => hb) := by
    apply (cancel_epi (aq AB)).mp
    rw [← Category.assoc, hr, Category.assoc,
      integralSmallRelativeComparison_projection, ← Category.assoc, hq]
    exact (integralRelativeMap_projection
      (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
      (A := AB) (B := A) (fun _ hb => hb)).symm
  let : IsIso (HomologicalComplex.homologyMap c n) :=
    integralSmallRelativeComparison_homology_isIso U hU hcoverU A n
  rw [← hfactor, HomologicalComplex.homologyMap_comp]
  infer_instance

end Poincare.Topology
end 

end FzIntegralExcision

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

end IntegralComparison
end 

end CoeffBridge

noncomputable section RelBridge

open CategoryTheory Limits AlgebraicTopology HomologicalComplex Poincare.Topology
section
namespace IntegralComparison
abbrev J := U.mapHomologicalComplex (ComplexShape.down ℕ)
abbrev absZ := (singularChainComplexFunctor AddCommGrpCat).obj (AddCommGrpCat.of ℤ)

def bj : absZ ≅ al ⋙ J := by
  let w := (SimplicialObject.whiskering (Type 0) AddCommGrpCat).mapIso freeIso
  let u := Functor.isoWhiskerLeft TopCat.toSSet (Functor.isoWhiskerRight w (alternatingFaceMapComplex _))
  let v := TopCat.toSSet ⋙ (SimplicialObject.whiskering _ _).obj (sigmaConst.obj R)
  let b := Functor.isoWhiskerLeft v (eqToIso (map_alternatingFaceMapComplex U)).symm
  exact (singularChainComplexFunctor AddCommGrpCat).mapIso coeff.symm ≪≫ u ≪≫ b

abbrev sub {X : Type} [TopologicalSpace X] (A : Set X) : TopCat.of A ⟶ TopCat.of X :=
  TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩

def pairIso {X : Type} [TopologicalSpace X] (A : Set X) :
    cokernel (absZ.map (sub A)) ≅ J.obj (b8 A) := by
  letI : J.IsEquivalence := (U.asEquivalence.mapHomologicalComplex (ComplexShape.down ℕ)).isEquivalence_functor
  exact cokernel.mapIso _ (J.map (a9 A)) (bj.app (TopCat.of A))
    (bj.app (TopCat.of X)) (bj.hom.naturality (sub A)) ≪≫ (PreservesCokernel.iso J _).symm

lemma pairIso_π {X : Type} [TopologicalSpace X] (A : Set X) :
    CategoryStruct.comp (cokernel.π (absZ.map (sub A))) (pairIso A).hom =
    CategoryStruct.comp (bj.app (TopCat.of X)).hom (J.map (aq A)) := by
  letI : J.IsEquivalence := (U.asEquivalence.mapHomologicalComplex (ComplexShape.down ℕ)).isEquivalence_functor
  let i := absZ.map (sub A)
  let j := J.map (a9 A)
  let a := (bj.app (TopCat.of A)).hom
  let b := (bj.app (TopCat.of X)).hom
  have comm : CategoryStruct.comp i b = CategoryStruct.comp a j := bj.hom.naturality (sub A)
  change CategoryStruct.comp (cokernel.π i) (CategoryStruct.comp (cokernel.map i j a b comm)
    (PreservesCokernel.iso J (a9 A)).inv) = _
  have eq : CategoryStruct.comp (cokernel.π i) (cokernel.map i j a b comm) =
    CategoryStruct.comp b (cokernel.π j) := cokernel.π_desc _ _ _
  rw [←Category.assoc,eq,Category.assoc,PreservesCokernel.iso_inv]
  exact congrArg (CategoryStruct.comp b) (π_comp_cokernelComparison (a9 A) J)

lemma pair_natural {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Set X} {B : Set Y}
    (f : TopCat.of X ⟶ TopCat.of Y)
    (g : cokernel (absZ.map (sub A)) ⟶ cokernel (absZ.map (sub B)))
    (v : b8 A ⟶ b8 B)
    (hg : CategoryStruct.comp (cokernel.π _) g = CategoryStruct.comp (absZ.map f) (cokernel.π _))
    (hv : CategoryStruct.comp (aq A) v =
      CategoryStruct.comp (al.map f) (aq B)) :
    CategoryStruct.comp g (pairIso B).hom = CategoryStruct.comp (pairIso A).hom (J.map v) := by
  have hn : CategoryStruct.comp (absZ.map f) (bj.app _).hom =
    CategoryStruct.comp (bj.app _).hom (J.map (al.map f)) :=
    bj.hom.naturality f
  apply (cancel_epi (cokernel.π (absZ.map (sub A)))).mp
  rw [←Category.assoc,hg,Category.assoc,pairIso_π,←Category.assoc,hn,Category.assoc,←J.map_comp,←hv,J.map_comp]
  rw [←Category.assoc (cokernel.π _),pairIso_π,Category.assoc]

end IntegralComparison
end 

end RelBridge

noncomputable section AbExcision

open CategoryTheory Limits AlgebraicTopology HomologicalComplex Poincare.Topology
open IntegralComparison
section
namespace IntegralComparison

theorem cover_excision {X : Type} [TopologicalSpace X] (A B : Set X) (n : Nat)
    (hA : IsOpen A) (hB : IsOpen B) (cover : A ∪ B = Set.univ)
    (g : cokernel (absZ.map (sub ((Subtype.val : B → X) ⁻¹' A))) ⟶ cokernel (absZ.map (sub A)))
    (hg : CategoryStruct.comp (cokernel.π _) g =
      CategoryStruct.comp (absZ.map (sub B)) (cokernel.π _)) : IsIso (homologyMap g n) := by
  let AB : Set B := (Subtype.val : B → X) ⁻¹' A
  let v := bi (sub B).hom (A := AB) (B := A) (fun _ h => h)
  have hv : CategoryStruct.comp (aq AB) v =
    CategoryStruct.comp (al.map (sub B)) (aq A) :=
    integralRelativeMap_projection _ _
  have h := pair_natural (A := AB) (B := A) (sub B) g v hg hv
  letI : QuasiIsoAt v n := (quasiIsoAt_iff_isIso_homologyMap v n).mpr
    (integral_open_cover_excision A B hA hB cover n)
  letI : QuasiIsoAt (J.map v) n := quasiIsoAt_map_of_preservesHomology v U n
  apply (quasiIsoAt_iff_isIso_homologyMap g n).mp
  apply (quasiIsoAt_iff_comp_right g (pairIso A).hom n).mp
  rw [h]
  infer_instance

end IntegralComparison
end

end AbExcision

noncomputable section PushMiddle

open CategoryTheory Limits HomologicalComplex ComposableArrows Abelian HomologySequence

section
namespace IntegralComparison

/-- Apply the four lemma in adjacent degrees. At degree zero the projection
onto relative homology is an epimorphism because chains have no negative degree. -/
lemma middle_isIso_homology
    {S T : ShortComplex (ChainComplex AddCommGrpCat ℕ)} (φ : S ⟶ T)
    (hS : S.ShortExact) (hT : T.ShortExact)
    (h₁ : ∀ n, IsIso (homologyMap φ.τ₁ n))
    (h₃ : ∀ n, IsIso (homologyMap φ.τ₃ n)) (n : ℕ) :
    IsIso (homologyMap φ.τ₂ n) := by
  have monoAt (k : ℕ) : Mono (homologyMap φ.τ₂ k) := by
    letI := h₃ (k + 1)
    letI := h₁ k
    letI := h₃ k
    apply mono_of_epi_of_mono_of_mono
      ((δ₀Functor ⋙ δ₀Functor).map (mapComposableArrows₅ φ hS hT (k+1) k rfl))
      (composableArrows₅_exact hS (k+1) k rfl).δ₀.δ₀
      (composableArrows₅_exact hT (k+1) k rfl).δ₀.δ₀
    · exact IsIso.epi_of_iso (homologyMap φ.τ₃ (k+1))
    · exact IsIso.mono_of_iso (homologyMap φ.τ₁ k)
    · exact IsIso.mono_of_iso (homologyMap φ.τ₃ k)
  have epiAt (k : ℕ) : Epi (homologyMap φ.τ₂ k) := by
    cases k with
    | zero =>
      letI := h₁ 0
      letI := h₃ 0
      haveI := hS.epi_g
      apply epi_of_epi_of_epi_of_epi (mapComposableArrows₂ φ 0)
        (composableArrows₂_exact hT 0)
      · apply epi_homologyMap_of_epi_of_not_rel S.g 0
        intro j hj
        change j + 1 = 0 at hj
        omega
      · exact IsIso.epi_of_iso (homologyMap φ.τ₁ 0)
      · exact IsIso.epi_of_iso (homologyMap φ.τ₃ 0)
    | succ k =>
      letI := h₁ (k+1)
      letI := h₃ (k+1)
      letI := h₁ k
      apply epi_of_epi_of_epi_of_mono
        ((δlastFunctor ⋙ δlastFunctor).map (mapComposableArrows₅ φ hS hT (k+1) k rfl))
        (composableArrows₅_exact hS (k+1) k rfl).δlast.δlast
        (composableArrows₅_exact hT (k+1) k rfl).δlast.δlast
      · exact IsIso.epi_of_iso (homologyMap φ.τ₁ (k+1))
      · exact IsIso.epi_of_iso (homologyMap φ.τ₃ (k+1))
      · exact IsIso.mono_of_iso (homologyMap φ.τ₁ k)
  letI := monoAt n
  letI := epiAt n
  exact isIso_of_mono_of_epi _

end IntegralComparison
end

end PushMiddle

open CategoryTheory Limits AlgebraicTopology HomologicalComplex IntegralComparison

/-
The pushout square and its cokernel comparison are adapted from @senamakel,
open-math-agents PR 5321. Relative excision supplies the isomorphism on the
quotient complexes after passing to homology. The two exact sequences then
identify the map on the middle terms as an isomorphism in each degree.
-/
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_PoincareConjecture_poincare_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro X _ A B hA hB hcover
  dsimp only
  intro n
  let C := (AlgebraicTopology.singularChainComplexFunctor AddCommGrpCat).obj
    (AddCommGrpCat.of ℤ)
  let AB : Set B := (Subtype.val : B → X) ⁻¹' A
  let iAB := C.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
    TopCat.of AB ⟶ TopCat.of B)
  let iAA := C.map (TopCat.ofHom ⟨fun x : AB => (⟨x.val, x.property⟩ : A),
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩ :
      TopCat.of AB ⟶ TopCat.of A)
  let iA := C.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
    TopCat.of A ⟶ TopCat.of X)
  let iB := C.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
    TopCat.of B ⟶ TopCat.of X)
  let P := pushout iAB iAA
  have sq : CategoryStruct.comp iAB iB = CategoryStruct.comp iAA iA := by
    dsimp only [iAB, iB, iAA, iA]
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
  let q := pushout.desc iB iA sq
  let r := pushout.inr iAB iAA
  have hiAB : Mono iAB := by
    let k : Mono (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
        TopCat.of AB ⟶ TopCat.of B) :=
      (TopCat.mono_iff_injective _).mpr Subtype.val_injective
    dsimp only [iAB]
    infer_instance
  letI : Mono iAB := hiAB
  have hr : Mono r := by infer_instance
  have hiA : Mono iA := by
    let k : Mono (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
        TopCat.of A ⟶ TopCat.of X) :=
      (TopCat.mono_iff_injective _).mpr Subtype.val_injective
    dsimp only [iA]
    infer_instance
  letI : Mono iA := hiA
  have w : CategoryStruct.comp iAB iB = CategoryStruct.comp iAA iA :=
    sq
  have w' : CategoryStruct.comp r q = iA := pushout.inr_desc _ _ _
  let u := cokernel.map iAB r iAA (pushout.inl iAB iAA) pushout.condition
  have hu : IsIso u := CategoryTheory.Limits.isIso_cokernel_map_of_isPushout
    (CategoryTheory.IsPushout.of_isColimit (pushoutIsPushout iAB iAA))
  have hdesc : CategoryStruct.comp (pushout.inl iAB iAA) q = iB := by
    dsimp only [q]
    exact pushout.inl_desc iB iA (sq)
  let v := cokernel.map iAB iA iAA iB w
  have hv : v = CategoryStruct.comp u (cokernel.map r iA (𝟙 _) q w') := by
    apply (cancel_epi (cokernel.π iAB)).mp
    simp [u, v] <;> rw [← Category.assoc, hdesc]
  letI : IsIso u := hu
  let t := cokernel.map r iA (𝟙 _) q w'
  have ht (k : ℕ) : IsIso (homologyMap t k) := by
    have hvk : IsIso (homologyMap v k) :=
      cover_excision A B k hA hB hcover v (cokernel.π_desc _ _ _)
    rw [hv, homologyMap_comp] at hvk
    exact IsIso.of_isIso_comp_left (homologyMap u k) (homologyMap t k)
  let S := ShortComplex.cokernelSequence r
  let T := ShortComplex.cokernelSequence iA
  have hS : S.ShortExact :=
    { exact := ShortComplex.cokernelSequence_exact r, mono_f := hr }
  have hT : T.ShortExact :=
    { exact := ShortComplex.cokernelSequence_exact iA, mono_f := hiA }
  let φ : S ⟶ T := ShortComplex.homMk (𝟙 _) q t
    (by change CategoryStruct.comp (𝟙 _) iA = CategoryStruct.comp r q; simpa using w'.symm)
    (by change CategoryStruct.comp q (cokernel.π iA) = CategoryStruct.comp (cokernel.π r) t
        exact (cokernel.π_desc _ _ _).symm)
  apply middle_isIso_homology φ hS hT _ ht n
  intro k
  change IsIso (homologyMap (𝟙 _) k)
  rw [homologyMap_id]
  infer_instance
