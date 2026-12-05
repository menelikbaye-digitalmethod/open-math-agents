import OMAReductions.R_PoincareConjecture_poincare_conjecture_R1_H1_R1
import Mathlib

/-!
Integral sphere homology, using the PoincareLib construction of the singular subdivision, excision and sphere recurrence.
Adapted from the PoincareLib contributors, LehengChen/PoincareConjecture at
60de1a94ca7038d04ed123b490a3229f8aa5fa75, via frenzymath/Poincare-Conjecture at
432c38f2aa5a30efb13871292d17b4a3309a496a and its byte-identical PoincareLib
delivery in frenzymath/PoincareConjecture at 62db01af9388dc1d9b56b66d6674f4c09b2318a2.
Licensed under Apache-2.0. Copyright (c) 2026 The PoincareLib contributors.
The original module names are preserved in section headings. This adaptation makes
category composition explicit, combines the modules, transports the module-valued
homology to abelian groups and applies the sphere recurrence in all positive degrees.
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

abbrev zz1 : ModuleCat.{u} Int :=
  ModuleCat.of Int (ULift.{u} Int)

abbrev zz2 :
    TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} Int) Nat :=
  (AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} Int)).obj
    zz1

abbrev zz3 (X : Type u) [TopologicalSpace X] :
    ChainComplex (ModuleCat.{u} Int) Nat :=
  zz2.obj (TopCat.of X)

abbrev zz4 (X : Type u) [TopologicalSpace X] (n : Nat) :
    ModuleCat.{u} Int :=
  (zz3 X).homology n

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

def zz5 (A : Set X) : zz3 A ⟶ zz3 X :=
  zz2.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)

theorem zz6 (A : Set X) : Mono (zz5 A) := by
  let i : TopCat.of A ⟶ TopCat.of X :=
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let : Mono i := (TopCat.mono_iff_injective i).mpr Subtype.val_injective
  change Mono (zz2.map i)
  infer_instance

abbrev zz7 (A : Set X) : ChainComplex (ModuleCat.{u} Int) Nat :=
  cokernel (zz5 A)

abbrev zz8 (A : Set X) (n : Nat) : ModuleCat.{u} Int :=
  (zz7 A).homology n

abbrev zz9 (A : Set X) :
    zz3 X ⟶ zz7 A :=
  cokernel.π (zz5 A)

abbrev zz10 (A : Set X) (n : Nat) :
    zz4 X n ⟶ zz8 A n :=
  HomologicalComplex.homologyMap (zz9 A) n

def zz11 (f : C(X, Y)) {A : Set X} {B : Set Y}
    (hf : Set.MapsTo f A B) : zz7 A ⟶ zz7 B :=
  cokernel.map (zz5 A) (zz5 B)
    (zz2.map (TopCat.ofHom
      ⟨fun a : A => ⟨f a, hf a.property⟩,
        (f.continuous.comp continuous_subtype_val).subtype_mk _⟩))
    (zz2.map (TopCat.ofHom f)) (by
      simp only [zz5, ← Functor.map_comp]
      rfl)

theorem zz12 (f : C(X, Y)) {A : Set X} {B : Set Y}
    (hf : Set.MapsTo f A B) :
    (CategoryStruct.comp (zz9 A ) ( zz11 f hf)) =
      (CategoryStruct.comp (zz2.map (TopCat.ofHom f) ) ( zz9 B)) :=
  cokernel.π_desc _ _ _

abbrev zz13 (A : Set X) :
    ShortComplex (ChainComplex (ModuleCat.{u} Int) Nat) :=
  ShortComplex.cokernelSequence (zz5 A)

theorem zz14 (A : Set X) :
    (zz13 A).ShortExact where
  exact := ShortComplex.cokernelSequence_exact (zz5 A)
  mono_f := zz6 A

theorem zz15
    (X : Type u) [TopologicalSpace X] [ContractibleSpace X]
    (n : Nat) (hn : n ≠ 0) : IsZero (zz4 X n) := by
  obtain ⟨x, ⟨H⟩⟩ := id_nullhomotopic X
  let a : TopCat.of X ⟶ TopCat.of (ULift.{u} Unit) :=
    TopCat.ofHom (ContinuousMap.const X (ULift.up ()))
  let b : TopCat.of (ULift.{u} Unit) ⟶ TopCat.of X :=
    TopCat.ofHom (ContinuousMap.const (ULift.{u} Unit) x)
  have hz : IsZero (zz4 (ULift.{u} Unit) n) :=
    AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      (ModuleCat.{u} Int) n zz1 (TopCat.of (ULift.{u} Unit)) hn
  have H' : TopCat.Homotopy (𝟙 (TopCat.of X)) ((CategoryStruct.comp (a ) ( b))) := H
  have heq := H'.congr_homologyMap_singularChainComplexFunctor zz1 n
  rw [IsZero.iff_id_eq_zero]
  have hmap : HomologicalComplex.homologyMap (zz2.map ((CategoryStruct.comp (a ) ( b)))) n = 0 := by
    rw [Functor.map_comp, HomologicalComplex.homologyMap_comp]
    rw [hz.eq_of_tgt (HomologicalComplex.homologyMap (zz2.map a) n) 0,
      zero_comp]
  have hid : HomologicalComplex.homologyMap
      (zz2.map (𝟙 (TopCat.of X))) n = 0 := heq.trans hmap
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

abbrev zz16 (n : Nat) := stdSimplex Real (Fin (n + 1))

def zz17 (n : Nat) (i : Fin (n + 2)) :
    C(zz16 n, zz16 (n + 1)) :=
  ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map i.succAbove⟩

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

def zz18 {n : Nat} (s : C(zz16 n, X)) :
    zz1.{u} ⟶ (zz3 X).X n :=
  (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex
    (((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)).symm s)

def zz19 (X : Type u) [TopologicalSpace X] (n : Nat) :
    (zz3 X).X n ≃ₗ[Int]
      (C(zz16 n, X) →₀ ULift.{u} Int) :=
  let S := TopCat.toSSet.obj (TopCat.of X)
  let e := (S.isColimitChainComplexXCofan zz1 n).coconePointUniqueUpToIso
    (ModuleCat.finsuppCoconeIsColimit Int (ULift.{u} Int) (S.obj (Opposite.op ⦋n⦌)))
  e.toLinearEquiv.trans
    (Finsupp.domLCongr ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)))

theorem zz20 {n : Nat}
    (s : C(zz16 n, X)) (a : ULift.{u} Int) :
    zz19 X n (zz18 s a) = Finsupp.single s a := by
  let S := TopCat.toSSet.obj (TopCat.of X)
  let E := (TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)
  let e := (S.isColimitChainComplexXCofan zz1 n).coconePointUniqueUpToIso
    (ModuleCat.finsuppCoconeIsColimit Int (ULift.{u} Int) (S.obj (Opposite.op ⦋n⦌)))
  have hι := IsColimit.comp_coconePointUniqueUpToIso_hom
    (S.isColimitChainComplexXCofan zz1 n)
    (ModuleCat.finsuppCoconeIsColimit Int (ULift.{u} Int) (S.obj (Opposite.op ⦋n⦌)))
    (Discrete.mk (E.symm s))
  have he : e.hom (zz18 s a) = Finsupp.single (E.symm s) a :=
    congrArg (fun f => f a) hι
  change Finsupp.domLCongr (R := Int) (M := ULift.{u} Int) E
    (e.hom (zz18 s a)) = Finsupp.single s a
  rw [he, Finsupp.domLCongr_single, E.apply_symm_apply]

theorem zz21 {n : Nat}
    (s : C(zz16 (n + 1), X)) :
    (CategoryStruct.comp (zz18 s ) ( (zz3 X).d (n + 1) n)) =
      ∑ i : Fin (n + 2), ((-1 : Int) ^ i.val) •
        zz18 (s.comp (zz17 n i)) := by
  let S := TopCat.toSSet.obj (TopCat.of X)
  let E := (TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)
  let E' := (TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n + 1⦌)
  change (CategoryStruct.comp (S.ιChainComplex (E'.symm s) ) ( (S.chainComplex zz1).d (n + 1) n)) =
    ∑ i : Fin (n + 2), ((-1 : Int) ^ i.val) •
      S.ιChainComplex (E.symm (s.comp (zz17 n i)))
  rw [SSet.ιChainComplex_d]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (fun x : S.obj (Opposite.op ⦋n⦌) =>
    ((-1 : Int) ^ i.val) • S.ιChainComplex (R := zz1) x)
  apply E.injective
  ext z
  change (TopCat.of X).toSSetObjEquiv _ (S.δ i (E'.symm s)) z =
    (E (E.symm (s.comp (zz17 n i)))) z
  rw [TopCat.toSSetObjEquiv_δ_apply, E'.apply_symm_apply, E.apply_symm_apply]
  rfl

theorem zz22 {n : Nat}
    (s : C(zz16 n, X)) (f : C(X, Y)) :
    (CategoryStruct.comp (zz18 s ) (
      (zz2.map (TopCat.ofHom f)).f n)) =
        zz18 (f.comp s) := by
  change (CategoryStruct.comp ((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex
      (((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)).symm s) ) (
      (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) zz1).f n)) =
    (TopCat.toSSet.obj (TopCat.of Y)).ιChainComplex
      (((TopCat.of Y).toSSetObjEquiv (Opposite.op ⦋n⦌)).symm (f.comp s))
  rw [SSet.ι_chainComplexMap_f]
  rfl

theorem zz23 (A : Set X) (n : Nat)
    (c : (zz3 X).X n) :
    c ∈ LinearMap.range ((zz5 A).f n).hom ↔
      ∀ s ∈ (zz19 X n c).support, Set.range s ⊆ A := by
  classical
  let v : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let f : C(zz16 n, A) → C(zz16 n, X) := fun s => v.comp s
  let i := (zz5 A).f n
  let EA := zz19 A n
  let EX := zz19 X n
  have hf : Function.Injective f := by
    intro s t h
    ext z
    exact congrArg (fun k : C(zz16 n, X) => k z) h
  have hgen (s : C(zz16 n, A)) :
      (CategoryStruct.comp (zz18 s ) ( i)) = zz18 (f s) :=
    zz22 s v
  have hcoord : EX.toLinearMap.comp (i.hom.comp EA.symm.toLinearMap) =
      Finsupp.lmapDomain (ULift.{u} Int) Int f := by
    apply Finsupp.lhom_ext
    intro s a
    change EX (i (EA.symm (Finsupp.single s a))) =
      Finsupp.mapDomain f (Finsupp.single s a)
    have hs : EA.symm (Finsupp.single s a) = zz18 s a := by
      apply EA.injective
      rw [EA.apply_symm_apply]
      exact (zz20 s a).symm
    have hg : i (zz18 s a) = zz18 (f s) a :=
      congrArg (fun k => k a) (hgen s)
    rw [hs, hg, zz20, Finsupp.mapDomain_single]
  have happ (a : (zz3 A).X n) :
      EX (i a) = Finsupp.mapDomain f (EA a) := by
    have h := LinearMap.congr_fun hcoord (EA a)
    change EX (i (EA.symm (EA a))) = Finsupp.mapDomain f (EA a) at h
    simpa only [EA.symm_apply_apply] using h
  have hfrange (s : C(zz16 n, X)) :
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

theorem zz24 (n : Nat)
    (c : (zz3 X).X n) :
    c = ∑ s ∈ (zz19 X n c).support,
      zz18 s (zz19 X n c s) := by
  apply (zz19 X n).injective
  simp only [map_sum]
  calc
    zz19 X n c =
        ∑ s ∈ (zz19 X n c).support,
          Finsupp.single s (zz19 X n c s) :=
      (Finsupp.sum_single (zz19 X n c)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s _
      exact (zz20 s _).symm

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

def zz25 (U : I → Set X) {n : Nat}
    (s : C(zz16 n, X)) : Prop :=
  ∃ i, Set.range s ⊆ U i

def zz26 (U : I → Set X) (n : Nat) :
    Submodule Int ((zz3 X).X n) :=
  Submodule.span Int (Set.range (fun s : {s : C(zz16 n, X) //
    zz25 U s} => zz18 s.val (ULift.up 1)))

def zz27 (U : I → Set X) :
    ChainComplex (ModuleCat.{u} Int) Nat := by
  have hpres (i j : Nat) (c : zz26 U i) :
      (zz3 X).d i j c.val ∈ zz26 U j := by
    by_cases hij : (ComplexShape.down Nat).Rel i j
    · change j + 1 = i at hij
      subst i
      have hle : zz26 U (j + 1) ≤
          (zz26 U j).comap ((zz3 X).d (j + 1) j).hom := by
        apply Submodule.span_le.mpr
        rintro _ ⟨s, rfl⟩
        change (zz3 X).d (j + 1) j
          (zz18 s.val (ULift.up 1)) ∈ zz26 U j
        let ev : (zz1.{u} ⟶ (zz3 X).X j) →+
            (zz3 X).X j :=
          { toFun := fun f => f (ULift.up 1)
            map_zero' := rfl
            map_add' := fun _ _ => rfl }
        have he := congrArg ev (zz21 s.val)
        rw [map_sum] at he
        change (zz3 X).d (j + 1) j
          (zz18 s.val (ULift.up 1)) = _ at he
        rw [he]
        apply Submodule.sum_mem
        intro k _
        rw [map_zsmul]
        apply (zz26 U j).toAddSubgroup.zsmul_mem
        change zz18 (s.val.comp (zz17 j k))
          (ULift.up 1) ∈ zz26 U j
        apply Submodule.subset_span
        refine ⟨⟨s.val.comp (zz17 j k), ?_⟩, rfl⟩
        rcases s.property with ⟨a, ha⟩
        refine ⟨a, ?_⟩
        rintro _ ⟨z, rfl⟩
        exact ha ⟨zz17 j k z, rfl⟩
      exact hle c.property
    · rw [(zz3 X).shape i j hij]
      exact (zz26 U j).zero_mem
  let C : Nat → ModuleCat.{u} Int := fun n =>
    letI : Module Int (zz26 U n) := (zz26 U n).module
    ModuleCat.of Int (zz26 U n)
  let d (i j : Nat) : C i ⟶ C j := by
    letI : Module Int (zz26 U i) := (zz26 U i).module
    letI : Module Int (zz26 U j) := (zz26 U j).module
    exact ModuleCat.ofHom (LinearMap.codRestrict (zz26 U j)
      (((zz3 X).d i j).hom.domRestrict (zz26 U i)) (hpres i j))
  refine { X := C, d := d, shape := ?_, d_comp_d' := ?_ }
  · intro i j hij
    apply ConcreteCategory.hom_ext
    intro c
    apply Subtype.ext
    change (zz3 X).d i j c.val = 0
    rw [(zz3 X).shape i j hij]
    rfl
  · intro i j k _ _
    apply ConcreteCategory.hom_ext
    intro c
    apply Subtype.ext
    change (zz3 X).d j k ((zz3 X).d i j c.val) = 0
    exact congrArg (fun f : (zz3 X).X i ⟶ (zz3 X).X k =>
      f c.val) ((zz3 X).d_comp_d i j k)

def zz28 (U : I → Set X) :
    zz27 U ⟶ zz3 X where
  f n := by
    letI : Module Int (zz26 U n) := (zz26 U n).module
    exact ModuleCat.ofHom (zz26 U n).subtype
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    rfl

theorem zz29 (U : I → Set X) :
    Mono (zz28 U) := by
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

theorem zz30 (f : C(X, Y)) (n : Nat)
    (c : (zz3 X).X n) :
    zz19 Y n ((zz2.map (TopCat.ofHom f)).f n c) =
      Finsupp.mapDomain (fun s => f.comp s) (zz19 X n c) := by
  let EX := zz19 X n
  let EY := zz19 Y n
  let q := (zz2.map (TopCat.ofHom f)).f n
  have he : EY.toLinearMap.comp (q.hom.comp EX.symm.toLinearMap) =
      Finsupp.lmapDomain (ULift.{u} Int) Int (fun s => f.comp s) := by
    apply Finsupp.lhom_ext
    intro s a
    have hs : EX.symm (Finsupp.single s a) = zz18 s a := by
      apply EX.injective
      rw [EX.apply_symm_apply]
      exact (zz20 s a).symm
    change EY (q (EX.symm (Finsupp.single s a))) =
      Finsupp.mapDomain (fun s => f.comp s) (Finsupp.single s a)
    rw [hs]
    have hq : q (zz18 s a) = zz18 (f.comp s) a :=
      congrArg (fun k => k a) (zz22 s f)
    rw [hq, zz20, Finsupp.mapDomain_single]
  have hec := LinearMap.congr_fun he (EX c)
  change EY (q (EX.symm (EX c))) = Finsupp.mapDomain (fun s => f.comp s) (EX c) at hec
  simpa only [EX.symm_apply_apply] using hec

theorem zz31 (U : I → Set X) {n : Nat}
    (s : C(zz16 n, X)) (hs : zz25 U s)
    (a : ULift.{u} Int) : zz18 s a ∈ zz26 U n := by
  have ha : a = a.down • (ULift.up 1 : ULift.{u} Int) := by
    apply ULift.ext
    simp
  rw [ha, map_zsmul]
  apply (zz26 U n).toAddSubgroup.zsmul_mem
  exact Submodule.subset_span ⟨⟨s, hs⟩, rfl⟩

theorem zz32 (U : I → Set X) (n : Nat)
    (c : (zz3 X).X n)
    (hc : ∀ s ∈ (zz19 X n c).support, zz25 U s) :
    c ∈ zz26 U n := by
  rw [zz24 n c]
  apply Submodule.sum_mem
  intro s hs
  exact zz31 U s (hc s hs) _

theorem zz33 (U : I → Set X) (i : I)
    (hi : U i = Set.univ) (n : Nat) : zz26 U n = ⊤ := by
  apply top_unique
  intro c _
  apply zz32 U n c
  intro s _
  exact ⟨i, by rw [hi]; exact Set.subset_univ _⟩

theorem zz34 (U : I → Set X) (i : I)
    (hi : U i = Set.univ) : IsIso (zz28 U) := by
  have hdeg (n : Nat) : IsIso ((zz28 U).f n) := by
    let : Mono ((zz28 U).f n) :=
      (ModuleCat.mono_iff_injective _).mpr (fun _ _ h => Subtype.ext h)
    let : Epi ((zz28 U).f n) :=
      (ModuleCat.epi_iff_surjective _).mpr (by
        intro c
        refine ⟨⟨c, ?_⟩, rfl⟩
        rw [zz33 U i hi n]
        exact Submodule.mem_top)
    exact isIso_of_mono_of_epi _
  let := hdeg
  exact HomologicalComplex.Hom.isIso_of_components _

theorem zz35 (U : I → Set X) (A : Set X)
    (i : I) (hi : A ⊆ U i) (n : Nat) :
    LinearMap.range ((zz5 A).f n).hom ≤ zz26 U n := by
  rintro _ ⟨c, rfl⟩
  apply zz32
  intro s hs
  let v : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hcoord := zz30 v n c
  change zz19 X n ((zz5 A).f n c) = _ at hcoord
  rw [hcoord] at hs
  obtain ⟨t, rfl⟩ := Finsupp.mem_range_of_mapDomain_ne_zero (Finsupp.mem_support_iff.mp hs)
  refine ⟨i, ?_⟩
  rintro _ ⟨z, rfl⟩
  exact hi (t z).property

theorem zz36 (A : Set X) {n : Nat}
    (s : C(zz16 n, X)) (hs : Set.range s ⊆ A) (a : ULift.{u} Int) :
    zz18 s a ∈ LinearMap.range ((zz5 A).f n).hom := by
  classical
  apply (zz23 A n _).mpr
  rw [zz20]
  intro t ht
  have hts : t = s := by
    by_contra hne
    exact (Finsupp.mem_support_iff.mp ht) (Finsupp.single_eq_of_ne hne)
  exact hts ▸ hs

theorem zz37 (A B : Set X) (n : Nat)
    (c : (zz3 B).X n) :
    (zz5 B).f n c ∈ LinearMap.range ((zz5 A).f n).hom ↔
      c ∈ LinearMap.range
        ((zz5 ((Subtype.val : B → X) ⁻¹' A)).f n).hom := by
  let v : C(B, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let g : C(zz16 n, B) → C(zz16 n, X) := fun s => v.comp s
  have hg : Function.Injective g := by
    intro s t h
    ext z
    exact congrArg (fun q : C(zz16 n, X) => q z) h
  rw [zz23, zz23]
  have hcoord := zz30 v n c
  change zz19 X n ((zz5 B).f n c) =
    Finsupp.mapDomain g (zz19 B n c) at hcoord
  rw [hcoord]
  constructor
  · intro h s hs x hx
    have hmem : g s ∈ (Finsupp.mapDomain g (zz19 B n c)).support := by
      rw [Finsupp.mem_support_iff, Finsupp.mapDomain_apply hg]
      exact Finsupp.mem_support_iff.mp hs
    obtain ⟨z, rfl⟩ := hx
    exact h (g s) hmem ⟨z, rfl⟩
  · intro h s hs x hx
    obtain ⟨t, rfl⟩ := Finsupp.mem_range_of_mapDomain_ne_zero (Finsupp.mem_support_iff.mp hs)
    have ht : t ∈ (zz19 B n c).support := by
      rw [Finsupp.mem_support_iff, Finsupp.mapDomain_apply hg] at hs
      exact Finsupp.mem_support_iff.mpr hs
    obtain ⟨z, rfl⟩ := hx
    exact h t ht ⟨z, rfl⟩

theorem zz38 (A B : Set X) (n : Nat) :
    zz26 (fun b : Bool => if b then A else B) n =
      LinearMap.range ((zz5 A).f n).hom ⊔
        LinearMap.range ((zz5 B).f n).hom := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨s, rfl⟩
    obtain ⟨b, hb⟩ := s.property
    cases b with
    | false =>
        exact Submodule.mem_sup_right (zz36 B s.val hb _)
    | true =>
        exact Submodule.mem_sup_left (zz36 A s.val hb _)
  · apply sup_le
    · exact zz35 _ A true (fun _ h => h) n
    · exact zz35 _ B false (fun _ h => h) n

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

abbrev zz39 (V : Type u) (k : Nat) :=
  (Fin k → V) →₀ Int

def zz40 (V : Type u) (k : Nat) :
    zz39 V (k + 1) →ₗ[Int] zz39 V k :=
  ∑ i : Fin (k + 1), ((-1 : Int) ^ i.val) •
    Finsupp.lmapDomain Int Int (fun v : Fin (k + 1) → V => v ∘ i.succAbove)

def zz41 {V : Type u} (k : Nat) (b : V) :
    zz39 V k →ₗ[Int] zz39 V (k + 1) :=
  Finsupp.lmapDomain Int Int
    (fun v : Fin k → V => Fin.cons (α := fun _ : Fin (k + 1) => V) b v)

def zz42 {V : Type u} {W : Type v} (k : Nat) (f : V → W) :
    zz39 V k →ₗ[Int] zz39 W k :=
  Finsupp.lmapDomain Int Int (fun v : Fin k → V => f ∘ v)

theorem zz43 {V : Type u} (k : Nat)
    (v : Fin (k + 1) → V) (a : Int) :
    zz40 V k (Finsupp.single v a) =
      ∑ i : Fin (k + 1), ((-1 : Int) ^ i.val) •
        Finsupp.single (v ∘ i.succAbove) a := by
  simp [zz40, Finsupp.lmapDomain_apply]

theorem zz44 {V : Type u} (k : Nat) (b : V)
    (v : Fin k → V) (a : Int) :
    zz41 k b (Finsupp.single v a) =
      Finsupp.single (Fin.cons (α := fun _ : Fin (k + 1) => V) b v) a := by
  simp [zz41, Finsupp.lmapDomain_apply]

theorem zz45 {V : Type u} {W : Type v} (k : Nat)
    (f : V → W) (v : Fin k → V) (a : Int) :
    zz42 k f (Finsupp.single v a) = Finsupp.single (f ∘ v) a := by
  simp [zz42, Finsupp.lmapDomain_apply]

theorem zz46 {V : Type u} (b : V)
    (c : zz39 V 0) :
    zz40 V 0 (zz41 0 b c) = c := by
  have h : (zz40 V 0).comp (zz41 0 b) =
      LinearMap.id := by
    apply Finsupp.lhom_ext
    intro v a
    change zz40 V 0 (zz41 0 b (Finsupp.single v a)) =
      Finsupp.single v a
    rw [zz44, zz43, Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_smul]
    exact congrArg (fun t : Fin 0 → V => Finsupp.single t a) (Subsingleton.elim _ _)
  exact LinearMap.congr_fun h c

theorem zz47 {V : Type u} (k : Nat) (b : V)
    (c : zz39 V (k + 1)) :
    zz40 V (k + 1) (zz41 (k + 1) b c) =
      c - zz41 k b (zz40 V k c) := by
  have h : (zz40 V (k + 1)).comp (zz41 (k + 1) b) =
      LinearMap.id - (zz41 k b).comp (zz40 V k) := by
    apply Finsupp.lhom_ext
    intro v a
    change zz40 V (k + 1)
        (zz41 (k + 1) b (Finsupp.single v a)) =
      Finsupp.single v a - zz41 k b
        (zz40 V k (Finsupp.single v a))
    have hzero :
        Fin.cons (α := fun _ : Fin (k + 2) => V) b v ∘
          (0 : Fin (k + 2)).succAbove = v := by
      funext i
      rfl
    have hremove (i : Fin (k + 1)) : i.removeNth v = v ∘ i.succAbove := by
      funext j
      rfl
    rw [zz44, zz43,
      zz43, map_sum, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_smul, hzero, Fin.val_succ, pow_succ,
      mul_neg, mul_one, neg_smul, map_smul, zz44,
      Fin.cons_comp_succ_succAbove, hremove, ← Finset.sum_neg_distrib,
      sub_eq_add_neg]
  exact LinearMap.congr_fun h c

theorem zz48 {V : Type u} (k : Nat)
    (c : zz39 V (k + 2)) :
    zz40 V k (zz40 V (k + 1) c) = 0 := by
  induction k with
  | zero =>
      have h : (zz40 V 0).comp (zz40 V 1) = 0 := by
        apply Finsupp.lhom_ext
        intro v a
        change zz40 V 0
          (zz40 V 1 (Finsupp.single v a)) = 0
        have hv : Finsupp.single v a =
            zz41 1 (v 0) (Finsupp.single (Fin.tail v) a) := by
          rw [zz44, Fin.cons_self_tail]
        rw [hv, zz47, map_sub,
          zz46, sub_self]
      exact LinearMap.congr_fun h c
  | succ k ih =>
      have h : (zz40 V (k + 1)).comp
          (zz40 V (k + 2)) = 0 := by
        apply Finsupp.lhom_ext
        intro v a
        change zz40 V (k + 1)
          (zz40 V (k + 2) (Finsupp.single v a)) = 0
        have hv : Finsupp.single v a =
            zz41 (k + 2) (v 0) (Finsupp.single (Fin.tail v) a) := by
          rw [zz44, Fin.cons_self_tail]
        rw [hv, zz47, map_sub,
          zz47, ih, map_zero, sub_zero, sub_self]
      exact LinearMap.congr_fun h c

theorem zz49 {V : Type u} {W : Type v} (k : Nat)
    (f : V → W) (c : zz39 V (k + 1)) :
    zz42 k f (zz40 V k c) =
      zz40 W k (zz42 (k + 1) f c) := by
  have h : (zz42 k f).comp (zz40 V k) =
      (zz40 W k).comp (zz42 (k + 1) f) := by
    apply Finsupp.lhom_ext
    intro v a
    change zz42 k f (zz40 V k (Finsupp.single v a)) =
      zz40 W k (zz42 (k + 1) f (Finsupp.single v a))
    rw [zz43, map_sum, zz45,
      zz43]
    simp only [map_smul, zz45, Function.comp_assoc]
  exact LinearMap.congr_fun h c

theorem zz50 {V : Type u} {W : Type v} (k : Nat)
    (f : V → W) (b : V) (c : zz39 V k) :
    zz42 (k + 1) f (zz41 k b c) =
      zz41 k (f b) (zz42 k f c) := by
  have h : (zz42 (k + 1) f).comp (zz41 k b) =
      (zz41 k (f b)).comp (zz42 k f) := by
    apply Finsupp.lhom_ext
    intro v a
    change zz42 (k + 1) f (zz41 k b (Finsupp.single v a)) =
      zz41 k (f b) (zz42 k f (Finsupp.single v a))
    rw [zz44, zz45,
      zz45, zz44]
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

def zz51 {V : Type u}
    (b : ∀ n : Nat, (Fin (n + 1) → V) → V) (k : Nat) :
    zz39 V k →ₗ[Int] zz39 V k :=
  Nat.rec (motive := fun k => zz39 V k →ₗ[Int] zz39 V k)
    LinearMap.id
    (fun k S => Finsupp.lsum Int (fun v : Fin (k + 1) → V =>
      (LinearMap.id : Int →ₗ[Int] Int).smulRight
        (zz41 k (b k v)
          (S (zz40 V k (Finsupp.single v 1)))))) k

def zz52 {V : Type u}
    (b : ∀ n : Nat, (Fin (n + 1) → V) → V) (k : Nat) :
    zz39 V k →ₗ[Int] zz39 V (k + 1) :=
  Nat.rec (motive := fun k =>
      zz39 V k →ₗ[Int] zz39 V (k + 1))
    0
    (fun k T => Finsupp.lsum Int (fun v : Fin (k + 1) → V =>
      (LinearMap.id : Int →ₗ[Int] Int).smulRight
        (zz41 (k + 1) (b k v)
          (Finsupp.single v 1 -
            zz51 b (k + 1) (Finsupp.single v 1) -
            T (zz40 V k (Finsupp.single v 1)))))) k

variable {V : Type u}
variable (b : ∀ n : Nat, (Fin (n + 1) → V) → V)

theorem zz53 :
    zz51 b 0 = LinearMap.id := rfl

theorem zz54 (k : Nat)
    (v : Fin (k + 1) → V) :
    zz51 b (k + 1) (Finsupp.single v 1) =
      zz41 k (b k v)
        (zz51 b k
          (zz40 V k (Finsupp.single v 1))) := by
  simp [zz51, Finsupp.lsum_single, LinearMap.smulRight_apply]

theorem zz55 : zz52 b 0 = 0 := rfl

theorem zz56 (k : Nat)
    (v : Fin (k + 1) → V) :
    zz52 b (k + 1) (Finsupp.single v 1) =
      zz41 (k + 1) (b k v)
        (Finsupp.single v 1 -
          zz51 b (k + 1) (Finsupp.single v 1) -
          zz52 b k
            (zz40 V k (Finsupp.single v 1))) := by
  simp [zz52, Finsupp.lsum_single, LinearMap.smulRight_apply]

theorem zz57
    (hb : ∀ v : Fin 1 → V, b 0 v = v 0) :
    zz51 b 1 = LinearMap.id := by
  apply Finsupp.lhom_ext'
  intro v
  apply LinearMap.ext_ring
  change zz51 b 1 (Finsupp.single v 1) = Finsupp.single v 1
  rw [zz54, zz53]
  change zz41 0 (b 0 v)
    (zz40 V 0 (Finsupp.single v 1)) = Finsupp.single v 1
  rw [zz43, Fin.sum_univ_one]
  simp only [Fin.val_zero, pow_zero, one_smul, zz44, hb]
  apply congrArg (fun t : Fin 1 → V => Finsupp.single t (1 : Int))
  funext i
  have hi : i = 0 := Fin.eq_zero i
  subst i
  rfl

theorem zz58
    (hb : ∀ v : Fin 1 → V, b 0 v = v 0) :
    zz52 b 1 = 0 := by
  apply Finsupp.lhom_ext'
  intro v
  apply LinearMap.ext_ring
  change zz52 b 1 (Finsupp.single v 1) = 0
  rw [zz56, zz57 b hb,
    zz55]
  simp

theorem zz59 (k : Nat)
    (c : zz39 V (k + 1)) :
    zz40 V k (zz51 b (k + 1) c) =
      zz51 b k (zz40 V k c) := by
  induction k with
  | zero =>
      have h : (zz40 V 0).comp (zz51 b 1) =
          (zz51 b 0).comp (zz40 V 0) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change zz40 V 0
          (zz51 b 1 (Finsupp.single v 1)) =
            zz51 b 0
              (zz40 V 0 (Finsupp.single v 1))
        rw [zz54, zz46]
      exact LinearMap.congr_fun h c
  | succ k ih =>
      have h : (zz40 V (k + 1)).comp
          (zz51 b (k + 2)) =
          (zz51 b (k + 1)).comp
            (zz40 V (k + 1)) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change zz40 V (k + 1)
          (zz51 b (k + 2) (Finsupp.single v 1)) =
            zz51 b (k + 1)
              (zz40 V (k + 1) (Finsupp.single v 1))
        rw [zz54, zz47,
          ih, zz48, map_zero, map_zero, sub_zero]
      exact LinearMap.congr_fun h c

theorem zz60 (k : Nat)
    (c : zz39 V (k + 1)) :
    zz40 V (k + 1) (zz52 b (k + 1) c) +
      zz52 b k (zz40 V k c) =
        c - zz51 b (k + 1) c := by
  induction k with
  | zero =>
      have h : (zz40 V 1).comp (zz52 b 1) +
          (zz52 b 0).comp (zz40 V 0) =
          LinearMap.id - zz51 b 1 := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change zz40 V 1
            (zz52 b 1 (Finsupp.single v 1)) +
          zz52 b 0 (zz40 V 0 (Finsupp.single v 1)) =
            Finsupp.single v 1 - zz51 b 1 (Finsupp.single v 1)
        rw [zz56, zz55]
        simp only [LinearMap.zero_apply, sub_zero, add_zero]
        have hz : zz40 V 0
            (Finsupp.single v 1 - zz51 b 1 (Finsupp.single v 1)) =
            0 := by
          rw [map_sub, zz59, zz53]
          exact sub_self _
        rw [zz47, hz, map_zero, sub_zero]
      exact LinearMap.congr_fun h c
  | succ k ih =>
      have h : (zz40 V (k + 2)).comp
          (zz52 b (k + 2)) +
          (zz52 b (k + 1)).comp (zz40 V (k + 1)) =
          LinearMap.id - zz51 b (k + 2) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change zz40 V (k + 2)
            (zz52 b (k + 2) (Finsupp.single v 1)) +
          zz52 b (k + 1)
            (zz40 V (k + 1) (Finsupp.single v 1)) =
          Finsupp.single v 1 - zz51 b (k + 2) (Finsupp.single v 1)
        have ht := ih (zz40 V (k + 1) (Finsupp.single v 1))
        rw [zz48, map_zero, add_zero] at ht
        have hz : zz40 V (k + 1)
            (Finsupp.single v 1 - zz51 b (k + 2) (Finsupp.single v 1) -
              zz52 b (k + 1)
                (zz40 V (k + 1) (Finsupp.single v 1))) = 0 := by
          rw [map_sub, map_sub, zz59, ht, sub_self]
        rw [zz56, zz47,
          hz, map_zero, sub_zero, sub_add_cancel]
      exact LinearMap.congr_fun h c

theorem zz61 {W : Type v}
    (bW : ∀ n : Nat, (Fin (n + 1) → W) → W) (f : V → W)
    (hb : ∀ (n : Nat) (v : Fin (n + 1) → V), f (b n v) = bW n (f ∘ v))
    (k : Nat) (c : zz39 V k) :
    zz42 k f (zz51 b k c) =
      zz51 bW k (zz42 k f c) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have h : (zz42 (k + 1) f).comp (zz51 b (k + 1)) =
          (zz51 bW (k + 1)).comp (zz42 (k + 1) f) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change zz42 (k + 1) f
            (zz51 b (k + 1) (Finsupp.single v 1)) =
          zz51 bW (k + 1)
            (zz42 (k + 1) f (Finsupp.single v 1))
        rw [zz54, zz50, ih,
          zz49, zz45,
          zz54, hb]
      exact LinearMap.congr_fun h c

theorem zz62 {W : Type v}
    (bW : ∀ n : Nat, (Fin (n + 1) → W) → W) (f : V → W)
    (hb : ∀ (n : Nat) (v : Fin (n + 1) → V), f (b n v) = bW n (f ∘ v))
    (k : Nat) (c : zz39 V k) :
    zz42 (k + 1) f (zz52 b k c) =
      zz52 bW k (zz42 k f c) := by
  induction k with
  | zero => simp only [zz55, LinearMap.zero_apply, map_zero]
  | succ k ih =>
      have h : (zz42 (k + 2) f).comp (zz52 b (k + 1)) =
          (zz52 bW (k + 1)).comp (zz42 (k + 1) f) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change zz42 (k + 2) f
            (zz52 b (k + 1) (Finsupp.single v 1)) =
          zz52 bW (k + 1)
            (zz42 (k + 1) f (Finsupp.single v 1))
        rw [zz56, zz50,
          (zz42 (k + 1) f).map_sub,
          (zz42 (k + 1) f).map_sub,
          zz45, zz61 b bW f hb,
          ih, zz49, zz45,
          zz56, hb]
      exact LinearMap.congr_fun h c

theorem zz63 (A : Set V)
    (hA : ∀ (n : Nat) (v : Fin (n + 1) → V), Set.range v ⊆ A → b n v ∈ A)
    (k : Nat) (c : zz39 V k)
    (hc : ∀ v ∈ c.support, Set.range v ⊆ A) :
    ∀ v ∈ (zz51 b k c).support, Set.range v ⊆ A := by
  classical
  induction k with
  | zero => exact hc
  | succ k ih =>
      have hfaces (v : Fin (k + 1) → V) (hv : Set.range v ⊆ A) :
          ∀ w ∈ (zz40 V k (Finsupp.single v 1)).support,
            Set.range w ⊆ A := by
        intro w hw
        rw [zz43] at hw
        obtain ⟨i, _, hwi⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hw)
        have heq : w = v ∘ i.succAbove :=
          ((Finsupp.mem_support_single _ _ _).mp (Finsupp.support_smul hwi)).1
        subst w
        rintro _ ⟨j, rfl⟩
        exact hv ⟨i.succAbove j, rfl⟩
      intro w hw
      change w ∈ (c.sum (fun v a => a • zz41 k (b k v)
        (zz51 b k
          (zz40 V k (Finsupp.single v 1))))).support at hw
      obtain ⟨v, hvc, hw⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum hw)
      have hwcone := Finsupp.support_smul hw
      change w ∈ (Finsupp.mapDomain
        (fun t : Fin k → V => Fin.cons (α := fun _ : Fin (k + 1) => V) (b k v) t)
        (zz51 b k
          (zz40 V k (Finsupp.single v 1)))).support at hwcone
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

def zz64 (n : Nat) : Fin (n + 1) → zz16 n :=
  fun i => stdSimplex.vertex (S := Real) i

def zz65 (d n : Nat)
    (v : Fin (n + 1) → zz16 d) : zz16 d := by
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

def zz66 {d n : Nat}
    (v : Fin (n + 1) → zz16 d) :
    C(zz16 n, zz16 d) where
  toFun x := ⟨∑ i, x.val i • (v i).val,
    (convex_stdSimplex Real (Fin (d + 1))).sum_mem
      (fun i _ => x.property.1 i) x.property.2 (fun i _ => (v i).property)⟩
  continuous_toFun := Continuous.subtype_mk
    (continuous_finsetSum Finset.univ (fun i _ =>
      ((continuous_apply i).comp continuous_subtype_val).smul continuous_const)) _

theorem zz67 (d n : Nat)
    (v : Fin (n + 1) → zz16 d) :
    (zz65 d n v).val =
      ((n + 1 : Real)⁻¹) • ∑ i, (v i).val := rfl

theorem zz68 (d : Nat) (v : Fin 1 → zz16 d) :
    zz65 d 0 v = v 0 := by
  apply Subtype.ext
  simp [zz67]

theorem zz69 {d n : Nat}
    (v : Fin (n + 1) → zz16 d) (x : zz16 n) :
    (zz66 v x).val = ∑ i, x.val i • (v i).val := rfl

theorem zz70 {d n : Nat}
    (v : Fin (n + 1) → zz16 d) (i : Fin (n + 1)) :
    zz66 v (zz64 n i) = v i := by
  apply Subtype.ext
  funext j
  simp [zz66, zz64, stdSimplex.vertex,
    Pi.single_apply]

theorem zz71 (n : Nat) :
    zz66 (zz64 n) = ContinuousMap.id _ := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  funext j
  simp [zz66, zz64, stdSimplex.vertex,
    Pi.single_apply]

theorem zz72 {d n k : Nat}
    (v : Fin (n + 1) → zz16 d)
    (w : Fin (k + 1) → zz16 n) :
    (zz66 v).comp (zz66 w) =
      zz66 (fun i => zz66 v (w i)) := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  simp only [ContinuousMap.comp_apply, zz69]
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem zz73 {d n k : Nat}
    (v : Fin (n + 1) → zz16 d)
    (w : Fin (k + 1) → zz16 n) :
    zz66 v (zz65 n k w) =
      zz65 d k (fun i => zz66 v (w i)) := by
  apply Subtype.ext
  simp only [zz69, zz67]
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem zz74 {d n : Nat}
    (v : Fin (n + 2) → zz16 d) (i : Fin (n + 2)) :
    (zz66 v).comp (zz17 n i) =
      zz66 (v ∘ i.succAbove) := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  simp only [ContinuousMap.comp_apply, zz69]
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

theorem zz75 {d n : Nat}
    (v : Fin (n + 1) → zz16 d) (D : Real) (hD : 0 ≤ D)
    (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (z : zz16 d)
    (hz : z.val ∈ convexHull Real (Set.range (fun i => (v i).val))) :
    dist (zz65 d n v) z ≤ (n : Real) / (n + 1) * D := by
  have _ := hD
  have hn : (n + 1 : Real) ≠ 0 := by positivity
  have hmean (j : Fin (n + 1)) :
      (zz65 d n v).val - (v j).val =
        (n + 1 : Real)⁻¹ • ∑ i, ((v i).val - (v j).val) := by
    rw [zz67]
    funext l
    simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_sub, Pi.mul_apply,
      Pi.add_apply, Pi.natCast_apply, Pi.one_apply, ← mul_assoc,
      inv_mul_cancel₀ hn, one_mul]
  have hvertex (j : Fin (n + 1)) :
      dist (zz65 d n v).val (v j).val ≤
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
      Metric.closedBall (zz65 d n v).val
        ((n : Real) / (n + 1) * D) := by
    apply convexHull_min _ (convex_closedBall _ _)
    rintro _ ⟨j, rfl⟩
    simpa only [Metric.mem_closedBall, dist_comm] using hvertex j
  change dist (zz65 d n v).val z.val ≤ _
  rw [dist_comm]
  exact hball hz

theorem zz76 {d n : Nat}
    (v : Fin (n + 1) → zz16 d) (D : Real) (hD : 0 ≤ D)
    (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (x y : zz16 n) : dist (zz66 v x)
      (zz66 v y) ≤ D := by
  have _ := hD
  have hmem (z : zz16 n) :
      (zz66 v z).val ∈
        convexHull Real (Set.range (fun i => (v i).val)) := by
    rw [zz69]
    apply (convex_convexHull Real _).sum_mem
    · intro i _
      exact z.property.1 i
    · exact z.property.2
    · intro i _
      exact subset_convexHull Real _ ⟨i, rfl⟩
  obtain ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, h⟩ :=
    convexHull_exists_dist_ge2 (hmem x) (hmem y)
  exact h.trans (hv i j)

theorem zz77 {d n : Nat}
    (v : Fin (n + 1) → zz16 d) (D : Real) (hD : 0 ≤ D)
    (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (w : Fin (n + 1) → zz16 d)
    (hw : w ∈ (zz51 (zz65 d)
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
      rw [zz54] at hw
      change w ∈ (Finsupp.mapDomain
        (fun t : Fin (n + 1) → zz16 d =>
          Fin.cons (α := fun _ : Fin (n + 2) => zz16 d)
            (zz65 d (n + 1) v) t)
        (zz51 (zz65 d) (n + 1)
          (zz40 (zz16 d) (n + 1)
            (Finsupp.single v 1)))).support at hw
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hw)
      rw [zz43, map_sum] at ht
      simp only [map_smul] at ht
      obtain ⟨a, _, hta⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum ht)
      have hta' := Finsupp.support_smul hta
      have hface (i j : Fin (n + 1)) :
          dist ((v ∘ a.succAbove) i) ((v ∘ a.succAbove) j) ≤ D :=
        hv (a.succAbove i) (a.succAbove j)
      have htail := ih (v ∘ a.succAbove) D hD hface t hta'
      let A : Set (zz16 d) :=
        {p | p.val ∈ convexHull Real (Set.range (fun i => (v i).val))}
      have hA (m : Nat) (u : Fin (m + 1) → zz16 d)
          (hu : Set.range u ⊆ A) : zz65 d m u ∈ A := by
        change (zz65 d m u).val ∈
          convexHull Real (Set.range (fun i => (v i).val))
        rw [zz67, Finset.smul_sum]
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
        zz63 (zz65 d)
          A hA (n + 1) _ hunit t hta'
      have hcenter (j : Fin (n + 1)) :
          dist (zz65 d (n + 1) v) (t j) ≤
            ((n + 1 : Nat) : Real) / (((n + 1 : Nat) : Real) + 1) * D :=
        zz75 v D hD hv (t j) (htA ⟨j, rfl⟩)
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

theorem zz78 {d n : Nat}
    (r : Nat) (v : Fin (n + 1) → zz16 d)
    (D : Real) (hD : 0 ≤ D) (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (w : Fin (n + 1) → zz16 d)
    (hw : w ∈ (((zz51 (zz65 d)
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
      let c := ((zz51 (zz65 d)
        (n + 1)) ^ r) (Finsupp.single v 1)
      change w ∈ (c.sum (fun u a => a • zz41 n
        (zz65 d n u)
        (zz51 (zz65 d) n
          (zz40 (zz16 d) n
            (Finsupp.single u 1))))).support at hw
      obtain ⟨u, hu, hwu⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum hw)
      have hwu' : w ∈ (zz51 (zz65 d)
          (n + 1) (Finsupp.single u 1)).support := by
        rw [zz54]
        exact Finsupp.support_smul hwu
      have huD := ih u hu
      have hbound := zz77 u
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

def zz79 (d n : Nat) (s : C(zz16 d, X)) :
    zz39 (zz16 d) (n + 1) →ₗ[Int]
      (zz3 X).X n :=
  letI : MulAction Int ((zz3 X).X n) :=
    ((zz3 X).X n).isModule.toDistribMulAction.toMulAction
  Finsupp.lsum (N := (zz3 X).X n) Int
    (fun v : Fin (n + 1) → zz16 d =>
      (LinearMap.id : Int →ₗ[Int] Int).smulRight (M := (zz3 X).X n)
        (zz18 (s.comp (zz66 v)) (ULift.up 1)))

theorem zz80 (d n : Nat)
    (s : C(zz16 d, X))
    (v : Fin (n + 1) → zz16 d) (a : Int) :
    zz79 d n s (Finsupp.single v a) =
      a • zz18 (s.comp (zz66 v)) (ULift.up 1) := by
  simp only [zz79, Finsupp.lsum_single,
    LinearMap.smulRight_apply, LinearMap.id_apply]
  exact int_smul_eq_zsmul ((zz3 X).X n).isModule a _

theorem zz81 (d n : Nat)
    (s : C(zz16 d, X))
    (c : zz39 (zz16 d) (n + 2)) :
    (zz3 X).d (n + 1) n (zz79 d (n + 1) s c) =
      zz79 d n s
        (zz40 (zz16 d) (n + 1) c) := by
  have h : ((zz3 X).d (n + 1) n).hom.comp
        (zz79 d (n + 1) s) =
      (zz79 d n s).comp
        (zz40 (zz16 d) (n + 1)) := by
    apply Finsupp.lhom_ext'
    intro v
    apply LinearMap.ext_ring
    change (zz3 X).d (n + 1) n
        (zz79 d (n + 1) s (Finsupp.single v 1)) =
      zz79 d n s
        (zz40 (zz16 d) (n + 1) (Finsupp.single v 1))
    rw [zz80, one_smul,
      zz43, map_sum]
    simp only [map_zsmul, zz80, one_smul]
    let ev : (zz1.{u} ⟶ (zz3 X).X n) →+
        (zz3 X).X n :=
      { toFun := fun f => f (ULift.up 1)
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hg := congrArg ev
      (zz21 (s.comp (zz66 v)))
    rw [map_sum] at hg
    change (zz3 X).d (n + 1) n
      (zz18 (s.comp (zz66 v)) (ULift.up 1)) = _ at hg
    rw [hg]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul]
    apply congrArg (fun x : (zz3 X).X n => ((-1 : Int) ^ i.val) • x)
    change zz18
        (s.comp ((zz66 v).comp (zz17 n i)))
          (ULift.up 1) =
      zz18 (s.comp (zz66 (v ∘ i.succAbove)))
        (ULift.up 1)
    rw [zz74]
  exact LinearMap.congr_fun h c

theorem zz82 {d e : Nat} (n : Nat)
    (v : Fin (d + 1) → zz16 e) (s : C(zz16 e, X))
    (c : zz39 (zz16 d) (n + 1)) :
    zz79 d n (s.comp (zz66 v)) c =
      zz79 e n s
        (zz42 (n + 1) (zz66 v) c) := by
  have h : zz79 d n (s.comp (zz66 v)) =
      (zz79 e n s).comp
        (zz42 (n + 1) (zz66 v)) := by
    apply Finsupp.lhom_ext
    intro w a
    change zz79 d n (s.comp (zz66 v))
        (Finsupp.single w a) =
      zz79 e n s
        (zz42 (n + 1) (zz66 v) (Finsupp.single w a))
    rw [zz45, zz80,
      zz80]
    apply congrArg (fun x : (zz3 X).X n => a • x)
    change zz18
        (s.comp ((zz66 v).comp (zz66 w)))
          (ULift.up 1) =
      zz18
        (s.comp (zz66 ((zz66 v) ∘ w))) (ULift.up 1)
    rw [zz72]
    rfl
  exact LinearMap.congr_fun h c

theorem zz83 (U : I → Set X) (d n : Nat)
    (s : C(zz16 d, X)) (hs : zz25 U s)
    (c : zz39 (zz16 d) (n + 1)) :
    zz79 d n s c ∈ zz26 U n := by
  classical
  have hgen (v : Fin (n + 1) → zz16 d) (a : Int) :
      zz79 d n s (Finsupp.single v a) ∈
        zz26 U n := by
    rw [zz80]
    apply (zz26 U n).toAddSubgroup.zsmul_mem
    apply Submodule.subset_span
    refine ⟨⟨s.comp (zz66 v), ?_⟩, rfl⟩
    rcases hs with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact hi ⟨zz66 v z, rfl⟩
  rw [← Finsupp.sum_single c]
  change zz79 d n s
    (∑ v ∈ c.support, Finsupp.single v (c v)) ∈ zz26 U n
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

def zz84 (X : Type u) [TopologicalSpace X] :
    zz3 X ⟶ zz3 X := by
  classical
  let R (n : Nat) (s : C(zz16 n, X)) :=
    zz79 n n s
      (zz51 (zz65 n) (n + 1)
        (Finsupp.single (zz64 n) 1))
  let F (n : Nat) : (zz3 X).X n ⟶ (zz3 X).X n :=
    letI : MulAction Int ((zz3 X).X n) :=
      ((zz3 X).X n).isModule.toDistribMulAction.toMulAction
    ModuleCat.ofHom
      ((Finsupp.lsum (N := (zz3 X).X n) Int
        (fun s : C(zz16 n, X) =>
          (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
            (M := (zz3 X).X n) (R n s))).comp
        (zz19 X n).toLinearMap)
  have hF (n : Nat) (s : C(zz16 n, X)) (a : ULift.{u} Int) :
      F n (zz18 s a) = a.down • R n s := by
    let : MulAction Int ((zz3 X).X n) :=
      ((zz3 X).X n).isModule.toDistribMulAction.toMulAction
    change (Finsupp.lsum (N := (zz3 X).X n) Int
      (fun t : C(zz16 n, X) =>
        (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
          (M := (zz3 X).X n) (R n t)))
      (zz19 X n (zz18 s a)) = _
    rw [zz20, Finsupp.lsum_single,
      LinearMap.smulRight_apply]
    exact int_smul_eq_zsmul ((zz3 X).X n).isModule a.down _
  have hface (n : Nat) (s : C(zz16 (n + 1), X)) (i : Fin (n + 2)) :
      R n (s.comp (zz17 n i)) =
        zz79 (n + 1) n s
          (zz51 (zz65 (n + 1)) (n + 1)
            (Finsupp.single (zz64 (n + 1) ∘ i.succAbove) 1)) := by
    let w := zz64 (n + 1) ∘ i.succAbove
    have hw : zz66 w = zz17 n i := by
      simpa only [w, zz71, ContinuousMap.id_comp] using
        (zz74 (zz64 (n + 1)) i).symm
    have hb (k : Nat) (v : Fin (k + 1) → zz16 n) :
        zz66 w (zz65 n k v) =
          zz65 (n + 1) k (zz66 w ∘ v) :=
      zz73 w v
    have hvertex : zz66 w ∘ zz64 n = w := by
      funext j
      exact zz70 w j
    dsimp only [R]
    rw [← hw, zz82,
      zz61 (zz65 n)
        (zz65 (n + 1)) (zz66 w) hb,
      zz45, hvertex]
  have hunit (n : Nat) (s : C(zz16 (n + 1), X)) :
      (zz3 X).d (n + 1) n
          (F (n + 1) (zz18 s (ULift.up 1))) =
        F n ((zz3 X).d (n + 1) n
          (zz18 s (ULift.up 1))) := by
    let ev : (zz1.{u} ⟶ (zz3 X).X n) →+
        (zz3 X).X n :=
      { toFun := fun f => f (ULift.up 1)
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hd := congrArg ev (zz21 s)
    rw [map_sum] at hd
    change (zz3 X).d (n + 1) n
      (zz18 s (ULift.up 1)) = _ at hd
    rw [hF, one_smul, hd, map_sum]
    dsimp only [R]
    rw [zz81, zz59,
      zz43, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [map_zsmul]
    have hFi : F n (ev (zz18 (s.comp (zz17 n i)))) =
        R n (s.comp (zz17 n i)) := by
      change F n (zz18 (s.comp (zz17 n i)) (ULift.up 1)) = _
      exact (hF n _ (ULift.up 1)).trans (one_zsmul _)
    exact congrArg (fun c : (zz3 X).X n => ((-1 : Int) ^ i.val) • c)
      ((hface n s i).symm.trans hFi.symm)
  refine { f := F, comm' := ?_ }
  intro i j hij
  change j + 1 = i at hij
  subst i
  apply SSet.chainComplex_hom_ext
  intro x
  obtain ⟨s, rfl⟩ :=
    ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋j + 1⦌)).symm.surjective x
  change (CategoryStruct.comp (zz18 s ) ( ((CategoryStruct.comp (F (j + 1) ) ( (zz3 X).d (j + 1) j))))) =
    (CategoryStruct.comp (zz18 s ) ( ((CategoryStruct.comp ((zz3 X).d (j + 1) j ) ( F j)))))
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  have ha : a = a.down • (ULift.up 1 : ULift.{u} Int) := by
    apply ULift.ext
    simp
  change (zz3 X).d (j + 1) j (F (j + 1) (zz18 s a)) =
    F j ((zz3 X).d (j + 1) j (zz18 s a))
  rw [ha]
  simp only [map_zsmul]
  exact congrArg (fun c : (zz3 X).X j => a.down • c) (hunit j s)

def zz85 (X : Type u) [TopologicalSpace X] :
    Homotopy (𝟙 (zz3 X)) (zz84 X) := by
  classical
  let R (n : Nat) (s : C(zz16 n, X)) :=
    zz79 n (n + 1) s
      (zz52 (zz65 n) (n + 1)
        (Finsupp.single (zz64 n) 1))
  let T (n : Nat) : (zz3 X).X n ⟶ (zz3 X).X (n + 1) :=
    letI : MulAction Int ((zz3 X).X (n + 1)) :=
      ((zz3 X).X (n + 1)).isModule.toDistribMulAction.toMulAction
    ModuleCat.ofHom
      ((Finsupp.lsum (N := (zz3 X).X (n + 1)) Int
        (fun s : C(zz16 n, X) =>
          (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
            (M := (zz3 X).X (n + 1)) (R n s))).comp
        (zz19 X n).toLinearMap)
  let P (i j : Nat) : (zz3 X).X i ⟶ (zz3 X).X j :=
    if h : i + 1 = j then (CategoryStruct.comp (T i ) ( eqToHom (congrArg (fun k => (zz3 X).X k) h)))
    else 0
  have hT (n : Nat) (s : C(zz16 n, X)) (a : ULift.{u} Int) :
      T n (zz18 s a) = a.down • R n s := by
    let : MulAction Int ((zz3 X).X (n + 1)) :=
      ((zz3 X).X (n + 1)).isModule.toDistribMulAction.toMulAction
    change (Finsupp.lsum (N := (zz3 X).X (n + 1)) Int
      (fun t : C(zz16 n, X) =>
        (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
          (M := (zz3 X).X (n + 1)) (R n t)))
      (zz19 X n (zz18 s a)) = _
    rw [zz20, Finsupp.lsum_single,
      LinearMap.smulRight_apply]
    exact int_smul_eq_zsmul ((zz3 X).X (n + 1)).isModule a.down _
  have hS (n : Nat) (s : C(zz16 n, X)) :
      (zz84 X).f n (zz18 s (ULift.up 1)) =
        zz79 n n s
          (zz51 (zz65 n) (n + 1)
            (Finsupp.single (zz64 n) 1)) := by
    let Q (t : C(zz16 n, X)) :=
      zz79 n n t
        (zz51 (zz65 n) (n + 1)
          (Finsupp.single (zz64 n) 1))
    let : MulAction Int ((zz3 X).X n) :=
      ((zz3 X).X n).isModule.toDistribMulAction.toMulAction
    change (Finsupp.lsum (N := (zz3 X).X n) Int
      (fun t : C(zz16 n, X) =>
        (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
          (M := (zz3 X).X n) (Q t)))
      (zz19 X n (zz18 s (ULift.up 1))) = Q s
    rw [zz20, Finsupp.lsum_single,
      LinearMap.smulRight_apply]
    exact (int_smul_eq_zsmul ((zz3 X).X n).isModule 1 _).trans (one_zsmul _)
  have hface (n : Nat) (s : C(zz16 (n + 1), X)) (i : Fin (n + 2)) :
      R n (s.comp (zz17 n i)) =
        zz79 (n + 1) (n + 1) s
          (zz52 (zz65 (n + 1)) (n + 1)
            (Finsupp.single (zz64 (n + 1) ∘ i.succAbove) 1)) := by
    let w := zz64 (n + 1) ∘ i.succAbove
    have hw : zz66 w = zz17 n i := by
      simpa only [w, zz71, ContinuousMap.id_comp] using
        (zz74 (zz64 (n + 1)) i).symm
    have hb (k : Nat) (v : Fin (k + 1) → zz16 n) :
        zz66 w (zz65 n k v) =
          zz65 (n + 1) k (zz66 w ∘ v) :=
      zz73 w v
    have hvertex : zz66 w ∘ zz64 n = w := by
      funext j
      exact zz70 w j
    dsimp only [R]
    rw [← hw, zz82,
      zz62 (zz65 n)
        (zz65 (n + 1)) (zz66 w) hb,
      zz45, hvertex]
  have hunit (n : Nat) (s : C(zz16 n, X)) :
      zz18 s (ULift.up 1) =
        (dNext n P + prevD n P + (zz84 X).f n)
          (zz18 s (ULift.up 1)) := by
    cases n with
    | zero =>
        have hzero : T 0 (zz18 s (ULift.up 1)) = 0 := by
          rw [hT]
          dsimp only [R]
          rw [zz58 _ (zz68 0),
            LinearMap.zero_apply, map_zero]
          exact one_zsmul _
        rw [dNext_eq_zero P 0 (by simp),
          prevD_eq P (show (ComplexShape.down Nat).Rel 1 0 from rfl)]
        simp only [P, dif_pos rfl, eqToHom_refl, Category.comp_id]
        change zz18 s (ULift.up 1) =
          0 + (zz3 X).d 1 0 (T 0 (zz18 s (ULift.up 1))) +
            (zz84 X).f 0 (zz18 s (ULift.up 1))
        rw [hzero, map_zero, zero_add, zero_add, hS]
        rw [zz57 _ (zz68 0)]
        simp only [LinearMap.id_apply, zz80,
          one_smul, zz71, ContinuousMap.comp_id]
    | succ n =>
        let ev : (zz1.{u} ⟶ (zz3 X).X n) →+
            (zz3 X).X n :=
          { toFun := fun f => f (ULift.up 1)
            map_zero' := rfl
            map_add' := fun _ _ => rfl }
        have hd := congrArg ev (zz21 s)
        rw [map_sum] at hd
        change (zz3 X).d (n + 1) n
          (zz18 s (ULift.up 1)) = _ at hd
        have htd : T n ((zz3 X).d (n + 1) n
            (zz18 s (ULift.up 1))) =
          zz79 (n + 1) (n + 1) s
            (zz52 (zz65 (n + 1)) (n + 1)
              (zz40 (zz16 (n + 1)) (n + 1)
                (Finsupp.single (zz64 (n + 1)) 1))) := by
          rw [hd, map_sum, zz43, map_sum, map_sum]
          apply Finset.sum_congr rfl
          intro i _
          simp only [map_zsmul]
          have hTi : T n (ev (zz18 (s.comp (zz17 n i)))) =
              R n (s.comp (zz17 n i)) := by
            change T n
              (zz18 (s.comp (zz17 n i)) (ULift.up 1)) = _
            exact (hT n _ (ULift.up 1)).trans (one_zsmul _)
          exact congrArg (fun c : (zz3 X).X (n + 1) =>
            ((-1 : Int) ^ i.val) • c) (hTi.trans (hface n s i))
        have hpr := congrArg (zz79 (n + 1) (n + 1) s)
          (zz60 (zz65 (n + 1))
            (n + 1) (Finsupp.single (zz64 (n + 1)) 1))
        rw [map_add, map_sub, zz80, one_smul,
          zz71, ContinuousMap.comp_id] at hpr
        rw [dNext_eq P (show (ComplexShape.down Nat).Rel (n + 1) n from rfl),
          prevD_eq P (show (ComplexShape.down Nat).Rel (n + 2) (n + 1) from rfl)]
        simp only [P, dif_pos rfl, eqToHom_refl, Category.comp_id]
        change zz18 s (ULift.up 1) =
          T n ((zz3 X).d (n + 1) n (zz18 s (ULift.up 1))) +
            (zz3 X).d (n + 2) (n + 1)
              (T (n + 1) (zz18 s (ULift.up 1))) +
            (zz84 X).f (n + 1)
              (zz18 s (ULift.up 1))
        rw [htd, hT, one_smul, hS]
        dsimp only [R]
        rw [zz81]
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
    change (CategoryStruct.comp (zz18 s ) ( 𝟙 ((zz3 X).X n))) =
      (CategoryStruct.comp (zz18 s ) (
        (dNext n P + prevD n P + (zz84 X).f n)))
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    have ha : a = a.down • (ULift.up 1 : ULift.{u} Int) := by
      apply ULift.ext
      simp
    change zz18 s a =
      (dNext n P + prevD n P + (zz84 X).f n)
        (zz18 s a)
    rw [ha]
    simp only [map_zsmul]
    exact congrArg (fun c : (zz3 X).X n => a.down • c) (hunit n s)

def zz86 (X : Type u) [TopologicalSpace X] (k : Nat) :
    zz3 X ⟶ zz3 X :=
  let S : CategoryTheory.End (zz3 X) :=
    CategoryTheory.End.of (zz84 X)
  CategoryTheory.End.asHom (S ^ k)

def zz87 (X : Type u) [TopologicalSpace X]
    (k : Nat) : Homotopy (𝟙 (zz3 X)) (zz86 X k) := by
  classical
  let S : CategoryTheory.End (zz3 X) :=
    CategoryTheory.End.of (zz84 X)
  let T := zz85 X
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
  have hc (r i : Nat) : 𝟙 ((zz3 X).X i) =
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

theorem zz88 (U : I → Set X) (n : Nat)
    (c : (zz3 X).X n) (hc : c ∈ zz26 U n) :
    (zz84 X).f n c ∈ zz26 U n := by
  have hle : zz26 U n ≤
      (zz26 U n).comap ((zz84 X).f n).hom := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s, rfl⟩
    change (zz84 X).f n
      (zz18 s.val (ULift.up 1)) ∈ zz26 U n
    have hS : (zz84 X).f n
        (zz18 s.val (ULift.up 1)) =
      zz79 n n s.val
        (zz51 (zz65 n) (n + 1)
          (Finsupp.single (zz64 n) 1)) := by
      let Q (t : C(zz16 n, X)) :=
        zz79 n n t
          (zz51 (zz65 n) (n + 1)
            (Finsupp.single (zz64 n) 1))
      let : MulAction Int ((zz3 X).X n) :=
        ((zz3 X).X n).isModule.toDistribMulAction.toMulAction
      change (Finsupp.lsum (N := (zz3 X).X n) Int
        (fun t : C(zz16 n, X) =>
          (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
            (M := (zz3 X).X n) (Q t)))
        (zz19 X n (zz18 s.val (ULift.up 1))) = Q s.val
      rw [zz20, Finsupp.lsum_single,
        LinearMap.smulRight_apply]
      exact (int_smul_eq_zsmul ((zz3 X).X n).isModule 1 _).trans (one_zsmul _)
    rw [hS]
    exact zz83 U n n s.val s.property _
  exact hle hc

theorem zz89 (U : I → Set X) (k i j : Nat)
    (c : (zz3 X).X i) (hc : c ∈ zz26 U i) :
    (zz87 X k).hom i j c ∈ zz26 U j := by
  let S : CategoryTheory.End (zz3 X) :=
    CategoryTheory.End.of (zz84 X)
  have hpow (r n : Nat) (c : (zz3 X).X n)
      (hc : c ∈ zz26 U n) :
      (CategoryTheory.End.asHom (S ^ r)).f n c ∈ zz26 U n := by
    induction r with
    | zero => simpa using hc
    | succ r ih =>
        rw [pow_succ', CategoryTheory.End.mul_def]
        exact zz88 U n _ ih
  have hT (a b : Nat) (c : (zz3 X).X a)
      (hc : c ∈ zz26 U a) :
      (zz85 X).hom a b c ∈ zz26 U b := by
    by_cases hab : a + 1 = b
    · subst b
      have hle : zz26 U a ≤ (zz26 U (a + 1)).comap
          ((zz85 X).hom a (a + 1)).hom := by
        apply Submodule.span_le.mpr
        rintro _ ⟨s, rfl⟩
        change (zz85 X).hom a (a + 1)
          (zz18 s.val (ULift.up 1)) ∈ zz26 U (a + 1)
        have hgen : (zz85 X).hom a (a + 1)
            (zz18 s.val (ULift.up 1)) =
          zz79 a (a + 1) s.val
            (zz52 (zz65 a) (a + 1)
              (Finsupp.single (zz64 a) 1)) := by
          let Q (t : C(zz16 a, X)) :=
            zz79 a (a + 1) t
              (zz52 (zz65 a) (a + 1)
                (Finsupp.single (zz64 a) 1))
          let : MulAction Int ((zz3 X).X (a + 1)) :=
            ((zz3 X).X (a + 1)).isModule.toDistribMulAction.toMulAction
          simp only [zz85, dif_pos rfl, eqToHom_refl]
          change (Finsupp.lsum (N := (zz3 X).X (a + 1)) Int
            (fun t : C(zz16 a, X) =>
              (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
                (M := (zz3 X).X (a + 1)) (Q t)))
            (zz19 X a (zz18 s.val (ULift.up 1))) = Q s.val
          rw [zz20, Finsupp.lsum_single,
            LinearMap.smulRight_apply]
          exact (int_smul_eq_zsmul ((zz3 X).X (a + 1)).isModule 1 _).trans (one_zsmul _)
        rw [hgen]
        exact zz83 U a (a + 1) s.val s.property _
      exact hle hc
    · rw [(zz85 X).zero a b hab]
      exact (zz26 U b).zero_mem
  change ((∑ r ∈ Finset.range k,
    (CategoryStruct.comp ((CategoryTheory.End.asHom (S ^ r)).f i ) ( (zz85 X).hom i j))).hom) c ∈ _
  rw [ModuleCat.hom_sum, LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro r _
  exact hT i j _ (hpow r i c hc)

theorem zz90 (U : I → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcover : (⋃ i, U i) = Set.univ)
    (n : Nat) (c : (zz3 X).X n) :
    ∃ k : Nat, (zz86 X k).f n c ∈ zz26 U n := by
  let S : CategoryTheory.End (zz3 X) :=
    CategoryTheory.End.of (zz84 X)
  have hS (m : Nat) (s : C(zz16 m, X)) :
      (zz84 X).f m (zz18 s (ULift.up 1)) =
        zz79 m m s
          (zz51 (zz65 m) (m + 1)
            (Finsupp.single (zz64 m) 1)) := by
    let Q (t : C(zz16 m, X)) :=
      zz79 m m t
        (zz51 (zz65 m) (m + 1)
          (Finsupp.single (zz64 m) 1))
    let : MulAction Int ((zz3 X).X m) :=
      ((zz3 X).X m).isModule.toDistribMulAction.toMulAction
    change (Finsupp.lsum (N := (zz3 X).X m) Int
      (fun t : C(zz16 m, X) =>
        (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
          (M := (zz3 X).X m) (Q t)))
      (zz19 X m (zz18 s (ULift.up 1))) = Q s
    rw [zz20, Finsupp.lsum_single,
      LinearMap.smulRight_apply]
    exact (int_smul_eq_zsmul ((zz3 X).X m).isModule 1 _).trans (one_zsmul _)
  -- This identifies the actual chain-map iterate with the geometric ordered iterate.
  have hreal (d m : Nat) (s : C(zz16 d, X))
      (b : zz39 (zz16 d) (m + 1)) :
      (zz84 X).f m (zz79 d m s b) =
        zz79 d m s
          (zz51 (zz65 d) (m + 1) b) := by
    have he : ((zz84 X).f m).hom.comp
          (zz79 d m s) =
        (zz79 d m s).comp
          (zz51 (zz65 d) (m + 1)) := by
      apply Finsupp.lhom_ext'
      intro w
      apply LinearMap.ext_ring
      change (zz84 X).f m
          (zz79 d m s (Finsupp.single w 1)) =
        zz79 d m s
          (zz51 (zz65 d) (m + 1)
            (Finsupp.single w 1))
      have hb (k : Nat) (v : Fin (k + 1) → zz16 m) :
          zz66 w (zz65 m k v) =
            zz65 d k (zz66 w ∘ v) :=
        zz73 w v
      have hvertex : zz66 w ∘ zz64 m = w := by
        funext i
        exact zz70 w i
      rw [zz80, one_smul, hS,
        zz82,
        zz61 (zz65 m)
          (zz65 d) (zz66 w) hb,
        zz45, hvertex]
    exact LinearMap.congr_fun he b
  have hiter (r d m : Nat) (s : C(zz16 d, X))
      (b : zz39 (zz16 d) (m + 1)) :
      (CategoryTheory.End.asHom (S ^ r)).f m (zz79 d m s b) =
        zz79 d m s
          ((zz51 (zz65 d) (m + 1) ^ r) b) := by
    induction r with
    | zero => rfl
    | succ r ih =>
        rw [pow_succ', CategoryTheory.End.mul_def]
        change (zz84 X).f m
            ((CategoryTheory.End.asHom (S ^ r)).f m (zz79 d m s b)) = _
        rw [ih, hreal, pow_succ', Module.End.mul_apply]
  have hpow (r m : Nat) (b : (zz3 X).X m)
      (hb : b ∈ zz26 U m) :
      (CategoryTheory.End.asHom (S ^ r)).f m b ∈ zz26 U m := by
    induction r with
    | zero => simpa using hb
    | succ r ih =>
        rw [pow_succ', CategoryTheory.End.mul_def]
        exact zz88 U m _ ih
  have hgen (s : C(zz16 n, X)) :
      ∃ r : Nat, (CategoryTheory.End.asHom (S ^ r)).f n
        (zz18 s (ULift.up 1)) ∈ zz26 U n := by
    cases n with
    | zero =>
        have hx : s (zz64 0 0) ∈ ⋃ i, U i := by
          rw [hcover]
          exact Set.mem_univ _
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
        have hs : zz25 U s := by
          refine ⟨i, ?_⟩
          rintro _ ⟨z, rfl⟩
          simpa only [Subsingleton.elim z (zz64 0 0)] using hi
        refine ⟨0, ?_⟩
        change zz18 s (ULift.up 1) ∈ zz26 U 0
        exact Submodule.subset_span ⟨⟨s, hs⟩, rfl⟩
    | succ m =>
        let V : I → Set (zz16 (m + 1)) := fun i => s ⁻¹' U i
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
        let b := (zz51 (zz65 (m + 1))
          (m + 2) ^ r) (Finsupp.single (zz64 (m + 1)) 1)
        have hvertices (i j : Fin (m + 2)) :
            dist (zz64 (m + 1) i)
              (zz64 (m + 1) j) ≤ 1 := by
          exact (Metric.dist_le_diam_of_mem
            (isCompact_stdSimplex Real (Fin (m + 2))).isBounded
            (zz64 (m + 1) i).property
            (zz64 (m + 1) j).property).trans diam_stdSimplex_le
        have hsmall (w : Fin (m + 2) → zz16 (m + 1)) (hw : w ∈ b.support) :
            zz25 U (s.comp (zz66 w)) := by
          have hmesh : ∀ i j, dist (w i) (w j) ≤ q ^ r := by
            simpa only [q, mul_one] using
              zz78 r (zz64 (m + 1))
                1 zero_le_one hvertices w hw
          obtain ⟨i, hi⟩ := hball (w 0) (Set.mem_univ _)
          refine ⟨i, ?_⟩
          rintro _ ⟨z, rfl⟩
          apply hi
          change dist (zz66 w z) (w 0) < δ
          have hd := zz76 w (q ^ r) (pow_nonneg hq0 r)
            hmesh z (zz64 (m + 1) 0)
          rw [zz70] at hd
          exact hd.trans_lt hr
        have hbase : zz79 (m + 1) (m + 1) s
            (Finsupp.single (zz64 (m + 1)) 1) =
              zz18 s (ULift.up 1) := by
          rw [zz80, one_smul,
            zz71, ContinuousMap.comp_id]
        refine ⟨r, ?_⟩
        rw [← hbase, hiter]
        change zz79 (m + 1) (m + 1) s b ∈ zz26 U (m + 1)
        rw [← Finsupp.sum_single b]
        change zz79 (m + 1) (m + 1) s
          (∑ w ∈ b.support, Finsupp.single w (b w)) ∈ zz26 U (m + 1)
        rw [map_sum]
        apply Submodule.sum_mem
        intro w hw
        rw [zz80]
        apply (zz26 U (m + 1)).toAddSubgroup.zsmul_mem
        exact Submodule.subset_span ⟨⟨_, hsmall w hw⟩, rfl⟩
  choose count hcount using hgen
  let k := (zz19 X n c).support.sup count
  refine ⟨k, ?_⟩
  change (CategoryTheory.End.asHom (S ^ k)).f n c ∈ zz26 U n
  rw [zz24 n c, map_sum]
  apply Submodule.sum_mem
  intro s hs
  let a := zz19 X n c s
  have ha : a = a.down • (ULift.up 1 : ULift.{u} Int) := by
    apply ULift.ext
    simp
  change (CategoryTheory.End.asHom (S ^ k)).f n (zz18 s a) ∈ _
  rw [ha]
  simp only [map_zsmul]
  apply (zz26 U n).toAddSubgroup.zsmul_mem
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

private theorem zz91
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

private theorem zz92
    {X : Type u} [TopologicalSpace X] {I : Type v}
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = Set.univ) (n : Nat)
    (c : (zz3 X).X n)
    (hc : (zz3 X).d n (n - 1) c = 0)
    (hsmall : c ∈ zz26 U n)
    (b : (zz3 X).X (n + 1))
    (hb : (zz3 X).d (n + 1) n b = c) :
    ∃ b' : (zz3 X).X (n + 1),
      b' ∈ zz26 U (n + 1) ∧
      (zz3 X).d (n + 1) n b' = c := by
  obtain ⟨k, hk⟩ := zz90 U hU hcover (n + 1) b
  let K := zz3 X
  let S := zz86 X k
  let H := zz87 X k
  refine ⟨S.f (n + 1) b + H.hom n (n + 1) c,
    (zz26 U (n + 1)).add_mem hk
      (zz89 U k n (n + 1) c hsmall), ?_⟩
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
theorem zz93
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = Set.univ) (n : Nat) :
    IsIso (HomologicalComplex.homologyMap (zz28 U) n) := by
  let K := zz3 X
  let L := zz27 U
  let f := zz28 U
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
    obtain ⟨b, hb⟩ := (zz91 K n _).mp hz0
    rw [hi] at hb
    let c := L.iCycles n z
    have hc : K.d n (n - 1) (f.f n c) = 0 := by
      have he := congrArg (fun q => q c) (f.comm n (n - 1))
      change K.d n (n - 1) (f.f n c) = f.f (n - 1) (L.d n (n - 1) c) at he
      have hcz : L.d n (n - 1) c = 0 :=
        congrArg (fun q => q z) (L.iCycles_d n (n - 1))
      rw [hcz, map_zero] at he
      exact he
    obtain ⟨b', hb'small, hb'⟩ := zz92 U hU hcover n
      (f.f n c) hc c.property b hb
    have hzsmall : L.homologyπ n z = 0 := by
      apply (zz91 L n z).mpr
      refine ⟨⟨b', hb'small⟩, ?_⟩
      apply Subtype.ext
      exact hb'
    exact hz.symm.trans hzsmall
  have hsurj : Function.Surjective (HomologicalComplex.homologyMap f n) := by
    intro y
    obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ n)).mp inferInstance y
    obtain ⟨k, hk⟩ := zz90 U hU hcover n (K.iCycles n z)
    let S := zz86 X k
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
        (zz87 X k).homologyMap_eq n |>.symm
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
theorem zz94
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = Set.univ) :
    QuasiIso (zz28 U) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact zz93 U hU hcover n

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

private theorem zz95 (U : I → Set X) (A : Set X)
    (n : Nat) (c : (zz3 A).X n)
    (hc : c ∈ zz26 (fun i => (Subtype.val : A → X) ⁻¹' U i) n) :
    (zz5 A).f n c ∈ zz26 U n := by
  let V : I → Set A := fun i => (Subtype.val : A → X) ⁻¹' U i
  have hle : zz26 V n ≤
      (zz26 U n).comap ((zz5 A).f n).hom := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s, rfl⟩
    let v : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
    have he := congrArg (fun q => q (ULift.up 1)) (zz22 s.val v)
    change (zz5 A).f n (zz18 s.val (ULift.up 1)) =
      zz18 (v.comp s.val) (ULift.up 1) at he
    change (zz5 A).f n (zz18 s.val (ULift.up 1))
      ∈ zz26 U n
    rw [he]
    apply Submodule.subset_span
    refine ⟨⟨v.comp s.val, ?_⟩, rfl⟩
    obtain ⟨i, hi⟩ := s.property
    refine ⟨i, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact hi ⟨z, rfl⟩
  exact hle hc

/-- The subspace-chain inclusion restricted to small chains. -/
def zz96 (U : I → Set X) (A : Set X) :
    zz27 (fun i => (Subtype.val : A → X) ⁻¹' U i) ⟶
      zz27 U where
  f n := by
    let V : I → Set A := fun i => (Subtype.val : A → X) ⁻¹' U i
    letI : Module Int (zz26 V n) := (zz26 V n).module
    letI : Module Int (zz26 U n) := (zz26 U n).module
    exact ModuleCat.ofHom (LinearMap.codRestrict (zz26 U n)
      (((zz5 A).f n).hom.domRestrict (zz26 V n))
      (fun c => zz95 U A n c.val c.property))
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    apply Subtype.ext
    exact congrArg (fun q => q c.val) ((zz5 A).comm i j)

theorem zz97 (U : I → Set X) (A : Set X) :
    (CategoryStruct.comp (zz96 U A ) ( zz28 U)) =
      (CategoryStruct.comp (zz28 (fun i => (Subtype.val : A → X) ⁻¹' U i) ) (
        zz5 A)) := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  rfl

theorem zz98 (U : I → Set X) (A : Set X) :
    Mono (zz96 U A) := by
  let : Mono (zz5 A) := zz6 A
  apply HomologicalComplex.mono_of_mono_f
  intro n
  apply (ModuleCat.mono_iff_injective _).mpr
  intro a b h
  apply Subtype.ext
  apply (ModuleCat.mono_iff_injective ((zz5 A).f n)).mp inferInstance
  exact congrArg Subtype.val h

/-- The actual cokernel complex of small chains of the subspace. -/
abbrev zz99 (U : I → Set X) (A : Set X) :
    ChainComplex (ModuleCat.{u} Int) Nat :=
  cokernel (zz96 U A)

abbrev zz100 (U : I → Set X) (A : Set X) :
    zz27 U ⟶ zz99 U A :=
  cokernel.π (zz96 U A)

/-- The canonical relative comparison induced by the two small-chain inclusions. -/
def zz101 (U : I → Set X) (A : Set X) :
    zz99 U A ⟶ zz7 A :=
  cokernel.map (zz96 U A) (zz5 A)
    (zz28 (fun i => (Subtype.val : A → X) ⁻¹' U i))
    (zz28 U) (zz97 U A)

theorem zz102 (U : I → Set X) (A : Set X) :
    (CategoryStruct.comp (zz100 U A ) ( zz101 U A)) =
      (CategoryStruct.comp (zz28 U ) ( zz9 A)) :=
  cokernel.π_desc _ _ _

/-- Small relative chains compute relative integral homology for every open cover. -/
theorem zz103
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = Set.univ) (A : Set X) :
    QuasiIso (zz101 U A) := by
  let V : I → Set A := fun i => (Subtype.val : A → X) ⁻¹' U i
  have hV : ∀ i, IsOpen (V i) := fun i => (hU i).preimage continuous_subtype_val
  have hcoverV : (⋃ i, V i) = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro a
    have ha : a.val ∈ ⋃ i, U i := by rw [hcover]; exact Set.mem_univ _
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  let S := ShortComplex.cokernelSequence (zz96 U A)
  have hS : S.ShortExact :=
    { exact := ShortComplex.cokernelSequence_exact _
      mono_f := zz98 U A }
  let φ : S ⟶ zz13 A :=
    { τ₁ := zz28 V
      τ₂ := zz28 U
      τ₃ := zz101 U A
      comm₁₂ := zz97 U A
      comm₂₃ := (zz102 U A).symm }
  exact HomologicalComplex.HomologySequence.quasiIso_τ₃ φ hS
    (zz14 A)
    (zz94 V hV hcoverV)
    (zz94 U hU hcover)

theorem zz104
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = Set.univ) (A : Set X) (n : Nat) :
    IsIso (HomologicalComplex.homologyMap (zz101 U A) n) := by
  let := zz103 U hU hcover A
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

private theorem zz105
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
theorem zz106
    (A B : Set X) (hA : IsOpen A) (hB : IsOpen B)
    (hcover : A ∪ B = Set.univ) (n : Nat) :
    IsIso (HomologicalComplex.homologyMap
      (zz11 (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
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
  let jA := zz28 UA
  let jB := zz28 UB
  let j := zz28 U
  let : IsIso jA := zz34 UA true hUA
  let : IsIso jB := zz34 UB false hUB
  let f := zz5 AB
  let g := zz96 U A
  let q := (CategoryStruct.comp (inv jB ) ( zz96 U B))
  let a : C(AB, A) := ⟨fun x => ⟨x.val.val, x.property⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  let t := zz2.map (TopCat.ofHom a)
  let p := (CategoryStruct.comp (t ) ( inv jA))
  have hg : (CategoryStruct.comp (g ) ( j)) = (CategoryStruct.comp (jA ) ( zz5 A)) :=
    zz97 U A
  have hq : (CategoryStruct.comp (q ) ( j)) = zz5 B := by
    dsimp only [q]
    rw [Category.assoc, zz97 U B,
      ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
  have ht : (CategoryStruct.comp (f ) ( zz5 B)) = (CategoryStruct.comp (t ) ( zz5 A)) := by
    change (CategoryStruct.comp (zz2.map _ ) ( zz2.map _)) =
      (CategoryStruct.comp (zz2.map _ ) ( zz2.map _))
    rw [← Functor.map_comp, ← Functor.map_comp]
    rfl
  have w : (CategoryStruct.comp (f ) ( q)) = (CategoryStruct.comp (p ) ( g)) := by
    let : Mono j := zz29 U
    apply (cancel_mono j).mp
    rw [Category.assoc, hq, Category.assoc, hg]
    dsimp only [p]
    rw [Category.assoc, ← Category.assoc (inv jA), IsIso.inv_hom_id,
      Category.id_comp, ht]
  let r := cokernel.map f g p q w
  have hqval (m : Nat) (b : (zz3 B).X m) :
      j.f m (q.f m b) = (zz5 B).f m b :=
    congrArg (fun k => k.f m b) hq
  have hgval (m : Nat) (a' : (zz27 UA).X m) :
      j.f m (g.f m a') = (zz5 A).f m (jA.f m a') :=
    congrArg (fun k => k.f m a') hg
  have hspan (m : Nat) (d : (zz27 U).X m) :
      ∃ (b : (zz3 B).X m) (c : (zz27 UA).X m),
        q.f m b + g.f m c = d := by
    have hd : d.val ∈ LinearMap.range ((zz5 A).f m).hom ⊔
        LinearMap.range ((zz5 B).f m).hom := by
      rw [← zz38 A B m]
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
  have hinter (m : Nat) (b : (zz3 B).X m)
      (hb : q.f m b ∈ LinearMap.range (g.f m).hom) :
      b ∈ LinearMap.range (f.f m).hom := by
    apply (zz37 A B m b).mp
    obtain ⟨a', ha'⟩ := hb
    refine ⟨jA.f m a', ?_⟩
    have he := congrArg (j.f m) ha'
    rw [hgval, hqval] at he
    exact he
  let : IsIso r := zz105 f g p q w hspan hinter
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
  let c := zz101 U A
  have hr : (CategoryStruct.comp (zz9 AB ) ( r)) = (CategoryStruct.comp (q ) ( zz100 U A)) :=
    cokernel.π_desc _ _ _
  have hfactor : (CategoryStruct.comp (r ) ( c)) = zz11
      (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
      (A := AB) (B := A) (fun _ hb => hb) := by
    apply (cancel_epi (zz9 AB)).mp
    rw [← Category.assoc, hr, Category.assoc,
      zz102, ← Category.assoc, hq]
    exact (zz12
      (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
      (A := AB) (B := A) (fun _ hb => hb)).symm
  let : IsIso (HomologicalComplex.homologyMap c n) :=
    zz104 U hU hcoverU A n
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

theorem zz107
    (A : Set X) [ContractibleSpace A] (n : Nat) :
    Mono (HomologicalComplex.homologyMap (zz5 A) n) := by
  obtain ⟨a, ⟨H⟩⟩ := id_nullhomotopic A
  let i : TopCat.of A ⟶ TopCat.of X :=
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let q : TopCat.of X ⟶ TopCat.of A := TopCat.ofHom (ContinuousMap.const X a)
  let HT : TopCat.Homotopy (𝟙 (TopCat.of A)) ((CategoryStruct.comp (i ) ( q))) := H
  have he := HT.congr_homologyMap_singularChainComplexFunctor zz1 n
  change HomologicalComplex.homologyMap (zz2.map (𝟙 _)) n =
    HomologicalComplex.homologyMap (zz2.map ((CategoryStruct.comp (i ) ( q)))) n at he
  rw [CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id,
    CategoryTheory.Functor.map_comp, HomologicalComplex.homologyMap_comp] at he
  exact mono_of_mono_fac he.symm

/-- Collapsing a contractible subspace preserves all positive integral homology. -/
theorem zz108
    (A : Set X) [ContractibleSpace A] (n : Nat) :
    IsIso (zz10 A (n + 1)) := by
  let S := zz14 A
  have hA := zz15 A (n + 1) (by omega)
  let : Mono (zz10 A (n + 1)) :=
    (S.homology_exact₂ (n + 1)).mono_g (hA.eq_of_src _ _)
  let : Mono (HomologicalComplex.homologyMap (zz5 A) n) :=
    zz107 A n
  have hδ : S.δ (n + 1) n rfl = 0 := by
    apply (cancel_mono (HomologicalComplex.homologyMap (zz5 A) n)).mp
    exact (S.δ_comp (n + 1) n rfl).trans zero_comp.symm
  let : Epi (zz10 A (n + 1)) :=
    (S.homology_exact₃ (n + 1) n rfl).epi_f hδ
  exact isIso_of_mono_of_epi _

/-- The degree shift associated to an open cover by two contractible subspaces. -/
def zz109
    (A B : Set X) [ContractibleSpace A] [ContractibleSpace B]
    (hA : IsOpen A) (hB : IsOpen B) (hcover : A ∪ B = Set.univ) (n : Nat) :
    zz4 X (n + 2) ≅
      zz4 ((Subtype.val : B → X) ⁻¹' A) (n + 1) := by
  let AB : Set B := (Subtype.val : B → X) ⁻¹' A
  let e := zz11 (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
    (A := AB) (B := A) (fun _ hb => hb)
  let : IsIso (zz10 A (n + 2)) :=
    zz108 A (n + 1)
  let : IsIso (HomologicalComplex.homologyMap e (n + 2)) :=
    zz106 A B hA hB hcover (n + 2)
  exact asIso (zz10 A (n + 2)) ≪≫
    (asIso (HomologicalComplex.homologyMap e (n + 2))).symm ≪≫
    (zz14 AB).δIso (n + 2) (n + 1) rfl
      (zz15 B (n + 2) (by omega))
      (zz15 B (n + 1) (by omega))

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

def zz110
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₕ Y) (n : Nat) : zz4 X n ≅ zz4 Y n where
  hom := HomologicalComplex.homologyMap
    (zz2.map (TopCat.ofHom h.toFun)) n
  inv := HomologicalComplex.homologyMap
    (zz2.map (TopCat.ofHom h.invFun)) n
  hom_inv_id := by
    rw [← HomologicalComplex.homologyMap_comp, ← CategoryTheory.Functor.map_comp]
    let H : TopCat.Homotopy ((CategoryStruct.comp (TopCat.ofHom h.toFun ) ( TopCat.ofHom h.invFun)))
        (𝟙 (TopCat.of X)) := Classical.choice h.left_inv
    simpa only [CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id] using
      H.congr_homologyMap_singularChainComplexFunctor zz1 n
  inv_hom_id := by
    rw [← HomologicalComplex.homologyMap_comp, ← CategoryTheory.Functor.map_comp]
    let H : TopCat.Homotopy ((CategoryStruct.comp (TopCat.ofHom h.invFun ) ( TopCat.ofHom h.toFun)))
        (𝟙 (TopCat.of Y)) := Classical.choice h.right_inv
    simpa only [CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id] using
      H.congr_homologyMap_singularChainComplexFunctor zz1 n

end Poincare.Topology
end 

end FzIntegralHomologyEquiv

noncomputable section FzSphereOpenCover

/-!
# Contractible open covers of spheres

The two complements of antipodal points are Euclidean charts. Their
intersection retracts radially onto the sphere of one lower dimension.
-/


section
open Set Metric
open scoped Topology ContinuousMap unitInterval

universe u

namespace Poincare.Topology

/-- Radial normalization gives an equivalence with punctured space. -/
def zz111
    (E : Type u) [NormedAddCommGroup E] [NormedSpace Real E] :
    {x : E | x ≠ 0} ≃ₕ sphere (0 : E) 1 := by
  let P := {x : E | x ≠ 0}
  have hn (x : P) : ‖x.val‖ ≠ 0 := norm_ne_zero_iff.mpr x.property
  have hq (x : P) : ‖x.val‖⁻¹ • x.val ∈ sphere (0 : E) 1 := by
    simp [norm_smul, hn x]
  let q : C(P, sphere (0 : E) 1) :=
    ⟨fun x => ⟨‖x.val‖⁻¹ • x.val, hq x⟩,
      ((continuous_subtype_val.norm.inv₀ hn).smul continuous_subtype_val).subtype_mk hq⟩
  let j : C(sphere (0 : E) 1, P) :=
    ⟨fun x => ⟨x.val, ne_zero_of_mem_sphere one_ne_zero x⟩,
      continuous_subtype_val.subtype_mk _⟩
  let c (z : unitInterval × P) : Real :=
    (1 - (z.1 : Real)) * ‖z.2.val‖⁻¹ + (z.1 : Real)
  have hcpos (z : unitInterval × P) : 0 < c z := by
    have hnorm : 0 < ‖z.2.val‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr z.2.property)
    by_cases ht : (z.1 : Real) = 1
    · simp [c, ht]
    · have hdiff : 0 < 1 - (z.1 : Real) :=
        sub_pos.mpr (lt_of_le_of_ne z.1.property.2 ht)
      exact add_pos_of_pos_of_nonneg (mul_pos hdiff hnorm) z.1.property.1
  have hc : Continuous c :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      ((continuous_subtype_val.comp continuous_snd).norm.inv₀ (fun z => hn z.2))).add
      (continuous_subtype_val.comp continuous_fst)
  let H : ContinuousMap.Homotopy (j.comp q) (ContinuousMap.id P) :=
    { toFun := fun z => ⟨c z • z.2.val, smul_ne_zero (hcpos z).ne' z.2.property⟩
      continuous_toFun := (hc.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _
      map_zero_left x := by
        apply Subtype.ext
        change c (0, x) • x.val = ‖x.val‖⁻¹ • x.val
        simp [c]
      map_one_left x := by
        apply Subtype.ext
        change c (1, x) • x.val = x.val
        simp [c] }
  refine ⟨q, j, ⟨H⟩, ?_⟩
  have hqj : q.comp j = ContinuousMap.id (sphere (0 : E) 1) := by
    ext x
    change ‖x.val‖⁻¹ • x.val = x.val
    simp [mem_sphere_zero_iff_norm.mp x.property]
  rw [hqj]

/-- A punctured sphere chart sends the antipodal point to zero. -/
theorem zz112
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace Real E]
    [FiniteDimensional Real E] (n : Nat) [Fact (Module.finrank Real E = n + 1)]
    (v : sphere (0 : E) 1) :
    ∃ h : ({v}ᶜ : Set (sphere (0 : E) 1)) ≃ₜ EuclideanSpace Real (Fin n),
      h ⟨-v, by simpa using (ne_neg_of_mem_unit_sphere Real v).symm⟩ = 0 := by
  let e := stereographic' n v
  let h : ({v}ᶜ : Set (sphere (0 : E) 1)) ≃ₜ EuclideanSpace Real (Fin n) :=
    (Homeomorph.setCongr (stereographic'_source v).symm).trans
      (e.toHomeomorphSourceTarget.trans
        ((Homeomorph.setCongr (stereographic'_target v)).trans (Homeomorph.Set.univ _)))
  refine ⟨h, ?_⟩
  change stereographic' n v (-v) = 0
  simp [stereographic']

/-- The two punctured charts cover a sphere and intersect in a smaller sphere up to homotopy. -/
theorem zz113 (n : Nat) :
    ∃ A B : Set (sphere (0 : EuclideanSpace Real (Fin (n + 2))) 1),
      IsOpen A ∧ IsOpen B ∧ A ∪ B = Set.univ ∧
      ContractibleSpace A ∧ ContractibleSpace B ∧
      Nonempty (↥(A ∩ B) ≃ₕ sphere (0 : EuclideanSpace Real (Fin (n + 1))) 1) := by
  let E := EuclideanSpace Real (Fin (n + 2))
  let S := sphere (0 : E) 1
  let : Fact (Module.finrank Real E = (n + 1) + 1) := ⟨by simp [E]⟩
  have hSne : S.Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  obtain ⟨v, hv⟩ := hSne
  let p : S := ⟨v, hv⟩
  have hne : p ≠ -p := ne_neg_of_mem_unit_sphere Real p
  let A : Set S := {p}ᶜ
  let B : Set S := {-p}ᶜ
  obtain ⟨hA, hz⟩ := zz112 (n + 1) p
  obtain ⟨hB, _⟩ := zz112 (n + 1) (-p)
  have hcover : A ∪ B = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro x
    by_cases hx : x = p
    · right
      simpa only [B, Set.mem_compl_iff, Set.mem_singleton_iff, hx] using hne
    · exact Or.inl hx
  let H : ↥(A ∩ B) ≃ₜ {x : A | x.val ≠ -p} :=
    { toFun := fun x => ⟨⟨x.val, x.property.1⟩, x.property.2⟩
      invFun := fun x => ⟨x.val.val, x.val.property, x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hzero (x : A) : x.val ≠ -p ↔ hA x ≠ 0 := by
    rw [← hz, hA.injective.ne_iff]
    constructor
    · intro hx h
      exact hx (congrArg Subtype.val h)
    · intro hx h
      exact hx (Subtype.ext h)
  let G := hA.subtype (p := fun x : A => x.val ≠ -p)
    (q := fun x : EuclideanSpace Real (Fin (n + 1)) => x ≠ 0) hzero
  refine ⟨A, B, isOpen_compl_singleton, isOpen_compl_singleton, hcover,
    hA.contractibleSpace, hB.contractibleSpace, ?_⟩
  exact ⟨((H.trans G).toHomotopyEquiv).trans
    (zz111 (EuclideanSpace Real (Fin (n + 1))))⟩

end Poincare.Topology
end 

end FzSphereOpenCover

noncomputable section FzIntegralSphereHomology

/-!
# Integral sphere homology by contractible open covers

The cover and intersection equivalence are constructed from stereographic
charts, and the homology isomorphism comes from canonical excision.
-/


section
open CategoryTheory Metric
open scoped ContinuousMap Topology

universe u

namespace Poincare.Topology

def zz114
    {X : Type u} [TopologicalSpace X] (A B : Set X) :
    ↥(A ∩ B) ≃ₜ ((Subtype.val : B → X) ⁻¹' A) where
  toFun x := ⟨⟨x.val, x.property.2⟩, x.property.1⟩
  invFun x := ⟨x.val.val, x.property, x.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The actual top-degree recurrence for spheres of dimension at least two. -/
def zz115 (n : Nat) :
    zz4 (sphere (0 : EuclideanSpace Real (Fin (n + 3))) 1) (n + 2) ≅
      zz4 (sphere (0 : EuclideanSpace Real (Fin (n + 2))) 1) (n + 1) := by
  apply Classical.choice
  obtain ⟨A, B, hA, hB, hcover, hAc, hBc, ⟨hAB⟩⟩ :=
    zz113 (n + 1)
  let : ContractibleSpace A := hAc
  let : ContractibleSpace B := hBc
  exact ⟨zz109 A B hA hB hcover n ≪≫
    zz110
      (((zz114 A B).symm.toHomotopyEquiv).trans hAB) (n + 1)⟩

end Poincare.Topology
end 

end FzIntegralSphereHomology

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

open CategoryTheory AlgebraicTopology Poincare.Topology

theorem OMA.solution : OMA.R_PoincareConjecture_poincare_conjecture_R1_H1_R1.H1 := by
  exact ⟨IntegralComparison.homologyIso _ 3 ≪≫
    IntegralComparison.U.mapIso (zz115 1) ≪≫
    (IntegralComparison.homologyIso _ 2).symm⟩

