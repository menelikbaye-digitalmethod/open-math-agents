import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R3_H1_R1_H2_R1_H1_R1_H4_R1
import Mathlib

/-!
# Orientation in the top degree: the homology of a punctured closed manifold embeds

Step H3 of the reduction of the puncture step: for a compact connected Hausdorff manifold M of
dimension n + 1 with infinite cyclic top homology and a point p, the homology of M - p in degree
n embeds in that of M. Source: A. Hatcher, Algebraic Topology, Theorem 3.26 (a) and Lemma 3.27
(numbers from memory), and the long exact sequence of the pair (M, M - p).

Outline, all for integral singular homology.
* Library: relative chains, pair sequence, excision, sphere homology, coefficient bridge, the
  triple sequence, Lemma 3.27 (a), (b) on manifolds and local constancy (namespaces
  `Poincare.Topology`, `OMA.ChartBall`, `OMA.ExcisionStep`, `OMA.ConvexPair`, `OMA.TripleSeq`,
  `OMA.W2`), copied with credit, see below.
* `OMA.H3.mv_glue`: Mayer-Vietoris gluing for relative classes modulo two open sets.
* `OMA.H3.local_cyclic`: local homology in the top degree is infinite cyclic.
* `OMA.H3.div_isClopen`, `div_nhds`: divisibility of a top class in local homology is locally
  constant and spreads to closed chart balls.
* `OMA.H3.top_surj`: if g generates the top homology and its local image at p is d times a
  generator, divisibility by d spreads over M (connected), the quotients glue over a finite
  cover by balls (torsion-free by Lemma 3.27 (b)), so g is d times a class and d = 1 or -1.
  Hence the top homology maps onto the local homology at p, and the pair sequence gives the
  embedding.

Credit: the library part is copied from the step proof of
PoincareConjecture.poincare_conjecture.variants.dimension_ge_five.R3.H1.R1.H2.R1.H1.R1.H4.R1.H2
(Hatcher 3.29, session TR5), whose first part is in turn copied, with `private` removed, from
the merged proof
proofs/PoincareConjecture.poincare_conjecture.variants.dimension_ge_five.R3.H1.R1.H2.R1.H1.R1.H3.lean
(PR 74149 by minimumnz; PoincareLib construction of the singular subdivision, excision and
sphere recurrence).
-/

namespace OMA.ChartBall

open Set Metric
open scoped Topology ContinuousMap unitInterval

/-- Radial normalization gives an equivalence with punctured space. -/
noncomputable def puncturedSpaceSphereHomotopyEquiv
    (E : Type) [NormedAddCommGroup E] [NormedSpace Real E] :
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

theorem exists_chart_ball (n : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (p : M) :
    ∃ B : Set M, IsOpen B ∧ p ∈ B ∧ ContractibleSpace ↥B ∧
      Nonempty (↥((Subtype.val : ↥B → M) ⁻¹' (({p} : Set M)ᶜ)) ≃ₕ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  set E := EuclideanSpace ℝ (Fin n)
  let e := chartAt E p
  have hx0 : e p ∈ e.target := e.map_source (mem_chart_source E p)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp e.open_target (e p) hx0
  let u := OpenPartialHomeomorph.univBall (e p) ε
  let f := e.trans u.symm
  have hsrc : f.source = e.source ∩ e ⁻¹' ball (e p) ε := by
    simp only [f, u, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      OpenPartialHomeomorph.univBall_target _ hε]
  have htgt : f.target = univ := by
    simp only [f, u, OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_target,
      OpenPartialHomeomorph.symm_symm, OpenPartialHomeomorph.univBall_source, univ_inter]
    apply eq_univ_of_forall
    intro x
    apply hball
    have : x ∈ u.source := by simp [u, OpenPartialHomeomorph.univBall_source]
    have h2 := u.map_source this
    simpa [u, OpenPartialHomeomorph.univBall_target _ hε] using h2
  have hp : p ∈ f.source := by
    rw [hsrc]
    exact ⟨mem_chart_source E p, by simp [hε]⟩
  let φ : f.source ≃ₜ E :=
    f.toHomeomorphSourceTarget.trans ((Homeomorph.setCongr htgt).trans (Homeomorph.Set.univ E))
  have hφp : φ ⟨p, hp⟩ = 0 := by
    change u.symm (e p) = 0
    exact OpenPartialHomeomorph.univBall_symm_apply_center _ _
  refine ⟨f.source, f.open_source, hp, ?_, ?_⟩
  · exact φ.toHomotopyEquiv.contractibleSpace
  · have hiff : ∀ b : f.source, b ∈ (Subtype.val : f.source → M) ⁻¹' (({p} : Set M)ᶜ) ↔
        φ b ∈ {x : E | x ≠ 0} := by
      intro b
      simp only [mem_preimage, mem_compl_iff, mem_singleton_iff, mem_ofPred_eq]
      rw [← hφp, Ne, φ.injective.eq_iff]
      constructor
      · intro h h'
        exact h (congrArg Subtype.val h')
      · intro h h'
        exact h (Subtype.ext h')
    exact ⟨(φ.subtype hiff).toHomotopyEquiv.trans (puncturedSpaceSphereHomotopyEquiv E)⟩

end OMA.ChartBall

noncomputable section FzIntegralRelativeChains

/-!
# Actual integral relative singular chains

Relative chains are the cokernel of the actual subspace-chain inclusion.
The coefficient object and all topological spaces retain the same universe.
Homotopies of pairs descend the natural singular prism through these cokernels.
-/


open CategoryTheory Limits MonoidalCategory
open scoped Simplicial BigOperators unitInterval

universe u

namespace Poincare.Topology

abbrev integralCoefficient : ModuleCat.{u} Int :=
  ModuleCat.of Int (ULift.{u} Int)

abbrev integralChainsFunctor :
    TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} Int) Nat :=
  (AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} Int)).obj
    integralCoefficient

abbrev integralChains (X : Type u) [TopologicalSpace X] :
    ChainComplex (ModuleCat.{u} Int) Nat :=
  integralChainsFunctor.obj (TopCat.of X)

abbrev integralHomology (X : Type u) [TopologicalSpace X] (n : Nat) :
    ModuleCat.{u} Int :=
  (integralChains X).homology n

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

def integralSubspaceChains (A : Set X) : integralChains A ⟶ integralChains X :=
  integralChainsFunctor.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)

theorem integralSubspaceChains_mono (A : Set X) : Mono (integralSubspaceChains A) := by
  let i : TopCat.of A ⟶ TopCat.of X :=
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let : Mono i := (TopCat.mono_iff_injective i).mpr Subtype.val_injective
  change Mono (integralChainsFunctor.map i)
  infer_instance

abbrev integralRelativeChains (A : Set X) : ChainComplex (ModuleCat.{u} Int) Nat :=
  cokernel (integralSubspaceChains A)

abbrev integralRelativeHomology (A : Set X) (n : Nat) : ModuleCat.{u} Int :=
  (integralRelativeChains A).homology n

abbrev integralRelativeProjection (A : Set X) :
    integralChains X ⟶ integralRelativeChains A :=
  cokernel.π (integralSubspaceChains A)

abbrev integralToRelativeHomology (A : Set X) (n : Nat) :
    integralHomology X n ⟶ integralRelativeHomology A n :=
  HomologicalComplex.homologyMap (integralRelativeProjection A) n

def integralRelativeMap (f : C(X, Y)) {A : Set X} {B : Set Y}
    (hf : Set.MapsTo f A B) : integralRelativeChains A ⟶ integralRelativeChains B :=
  cokernel.map (integralSubspaceChains A) (integralSubspaceChains B)
    (integralChainsFunctor.map (TopCat.ofHom
      ⟨fun a : A => ⟨f a, hf a.property⟩,
        (f.continuous.comp continuous_subtype_val).subtype_mk _⟩))
    (integralChainsFunctor.map (TopCat.ofHom f)) (by
      simp only [integralSubspaceChains, ← Functor.map_comp]
      rfl)

theorem integralRelativeMap_projection (f : C(X, Y)) {A : Set X} {B : Set Y}
    (hf : Set.MapsTo f A B) :
    (CategoryStruct.comp (integralRelativeProjection A ) ( integralRelativeMap f hf)) =
      (CategoryStruct.comp (integralChainsFunctor.map (TopCat.ofHom f) ) ( integralRelativeProjection B)) :=
  cokernel.π_desc _ _ _

abbrev integralPairSequence (A : Set X) :
    ShortComplex (ChainComplex (ModuleCat.{u} Int) Nat) :=
  ShortComplex.cokernelSequence (integralSubspaceChains A)

theorem integralPairSequence_shortExact (A : Set X) :
    (integralPairSequence A).ShortExact where
  exact := ShortComplex.cokernelSequence_exact (integralSubspaceChains A)
  mono_f := integralSubspaceChains_mono A

theorem integral_contractible_homology_isZero
    (X : Type u) [TopologicalSpace X] [ContractibleSpace X]
    (n : Nat) (hn : n ≠ 0) : IsZero (integralHomology X n) := by
  obtain ⟨x, ⟨H⟩⟩ := id_nullhomotopic X
  let a : TopCat.of X ⟶ TopCat.of (ULift.{u} Unit) :=
    TopCat.ofHom (ContinuousMap.const X (ULift.up ()))
  let b : TopCat.of (ULift.{u} Unit) ⟶ TopCat.of X :=
    TopCat.ofHom (ContinuousMap.const (ULift.{u} Unit) x)
  have hz : IsZero (integralHomology (ULift.{u} Unit) n) :=
    AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      (ModuleCat.{u} Int) n integralCoefficient (TopCat.of (ULift.{u} Unit)) hn
  have H' : TopCat.Homotopy (𝟙 (TopCat.of X)) ((CategoryStruct.comp (a ) ( b))) := H
  have heq := H'.congr_homologyMap_singularChainComplexFunctor integralCoefficient n
  rw [IsZero.iff_id_eq_zero]
  have hmap : HomologicalComplex.homologyMap (integralChainsFunctor.map ((CategoryStruct.comp (a ) ( b)))) n = 0 := by
    rw [Functor.map_comp, HomologicalComplex.homologyMap_comp]
    rw [hz.eq_of_tgt (HomologicalComplex.homologyMap (integralChainsFunctor.map a) n) 0,
      zero_comp]
  have hid : HomologicalComplex.homologyMap
      (integralChainsFunctor.map (𝟙 (TopCat.of X))) n = 0 := heq.trans hmap
  rw [CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id] at hid
  exact hid

end Poincare.Topology

end FzIntegralRelativeChains

noncomputable section FzIntegralChainCoordinates

/-!
# Coordinates of actual integral singular chains

The coproduct coordinates are indexed by continuous maps from the standard
simplex. Subspace chains correspond to the coordinates whose entire simplex
image lies in the subspace. The resulting splitting is degreewise.
-/


open CategoryTheory Limits
open scoped Simplicial BigOperators

universe u

namespace Poincare.Topology

abbrev integralSimplex (n : Nat) := stdSimplex Real (Fin (n + 1))

def integralSimplexFace (n : Nat) (i : Fin (n + 2)) :
    C(integralSimplex n, integralSimplex (n + 1)) :=
  ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map i.succAbove⟩

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

def integralSingularGenerator {n : Nat} (s : C(integralSimplex n, X)) :
    integralCoefficient.{u} ⟶ (integralChains X).X n :=
  (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex
    (((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)).symm s)

def integralChainCoordinates (X : Type u) [TopologicalSpace X] (n : Nat) :
    (integralChains X).X n ≃ₗ[Int]
      (C(integralSimplex n, X) →₀ ULift.{u} Int) :=
  let S := TopCat.toSSet.obj (TopCat.of X)
  let e := (S.isColimitChainComplexXCofan integralCoefficient n).coconePointUniqueUpToIso
    (ModuleCat.finsuppCoconeIsColimit Int (ULift.{u} Int) (S.obj (Opposite.op ⦋n⦌)))
  e.toLinearEquiv.trans
    (Finsupp.domLCongr ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)))

theorem integralChainCoordinates_generator {n : Nat}
    (s : C(integralSimplex n, X)) (a : ULift.{u} Int) :
    integralChainCoordinates X n (integralSingularGenerator s a) = Finsupp.single s a := by
  let S := TopCat.toSSet.obj (TopCat.of X)
  let E := (TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)
  let e := (S.isColimitChainComplexXCofan integralCoefficient n).coconePointUniqueUpToIso
    (ModuleCat.finsuppCoconeIsColimit Int (ULift.{u} Int) (S.obj (Opposite.op ⦋n⦌)))
  have hι := IsColimit.comp_coconePointUniqueUpToIso_hom
    (S.isColimitChainComplexXCofan integralCoefficient n)
    (ModuleCat.finsuppCoconeIsColimit Int (ULift.{u} Int) (S.obj (Opposite.op ⦋n⦌)))
    (Discrete.mk (E.symm s))
  have he : e.hom (integralSingularGenerator s a) = Finsupp.single (E.symm s) a :=
    congrArg (fun f => f a) hι
  change Finsupp.domLCongr (R := Int) (M := ULift.{u} Int) E
    (e.hom (integralSingularGenerator s a)) = Finsupp.single s a
  rw [he, Finsupp.domLCongr_single, E.apply_symm_apply]

theorem integralSingularGenerator_boundary {n : Nat}
    (s : C(integralSimplex (n + 1), X)) :
    (CategoryStruct.comp (integralSingularGenerator s ) ( (integralChains X).d (n + 1) n)) =
      ∑ i : Fin (n + 2), ((-1 : Int) ^ i.val) •
        integralSingularGenerator (s.comp (integralSimplexFace n i)) := by
  let S := TopCat.toSSet.obj (TopCat.of X)
  let E := (TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)
  let E' := (TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n + 1⦌)
  change (CategoryStruct.comp (S.ιChainComplex (E'.symm s) ) ( (S.chainComplex integralCoefficient).d (n + 1) n)) =
    ∑ i : Fin (n + 2), ((-1 : Int) ^ i.val) •
      S.ιChainComplex (E.symm (s.comp (integralSimplexFace n i)))
  rw [SSet.ιChainComplex_d]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (fun x : S.obj (Opposite.op ⦋n⦌) =>
    ((-1 : Int) ^ i.val) • S.ιChainComplex (R := integralCoefficient) x)
  apply E.injective
  ext z
  change (TopCat.of X).toSSetObjEquiv _ (S.δ i (E'.symm s)) z =
    (E (E.symm (s.comp (integralSimplexFace n i)))) z
  rw [TopCat.toSSetObjEquiv_δ_apply, E'.apply_symm_apply, E.apply_symm_apply]
  rfl

theorem integralSingularGenerator_map {n : Nat}
    (s : C(integralSimplex n, X)) (f : C(X, Y)) :
    (CategoryStruct.comp (integralSingularGenerator s ) (
      (integralChainsFunctor.map (TopCat.ofHom f)).f n)) =
        integralSingularGenerator (f.comp s) := by
  change (CategoryStruct.comp ((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex
      (((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)).symm s) ) (
      (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) integralCoefficient).f n)) =
    (TopCat.toSSet.obj (TopCat.of Y)).ιChainComplex
      (((TopCat.of Y).toSSetObjEquiv (Opposite.op ⦋n⦌)).symm (f.comp s))
  rw [SSet.ι_chainComplexMap_f]
  rfl

theorem integral_subspace_range_iff (A : Set X) (n : Nat)
    (c : (integralChains X).X n) :
    c ∈ LinearMap.range ((integralSubspaceChains A).f n).hom ↔
      ∀ s ∈ (integralChainCoordinates X n c).support, Set.range s ⊆ A := by
  classical
  let v : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let f : C(integralSimplex n, A) → C(integralSimplex n, X) := fun s => v.comp s
  let i := (integralSubspaceChains A).f n
  let EA := integralChainCoordinates A n
  let EX := integralChainCoordinates X n
  have hf : Function.Injective f := by
    intro s t h
    ext z
    exact congrArg (fun k : C(integralSimplex n, X) => k z) h
  have hgen (s : C(integralSimplex n, A)) :
      (CategoryStruct.comp (integralSingularGenerator s ) ( i)) = integralSingularGenerator (f s) :=
    integralSingularGenerator_map s v
  have hcoord : EX.toLinearMap.comp (i.hom.comp EA.symm.toLinearMap) =
      Finsupp.lmapDomain (ULift.{u} Int) Int f := by
    apply Finsupp.lhom_ext
    intro s a
    change EX (i (EA.symm (Finsupp.single s a))) =
      Finsupp.mapDomain f (Finsupp.single s a)
    have hs : EA.symm (Finsupp.single s a) = integralSingularGenerator s a := by
      apply EA.injective
      rw [EA.apply_symm_apply]
      exact (integralChainCoordinates_generator s a).symm
    have hg : i (integralSingularGenerator s a) = integralSingularGenerator (f s) a :=
      congrArg (fun k => k a) (hgen s)
    rw [hs, hg, integralChainCoordinates_generator, Finsupp.mapDomain_single]
  have happ (a : (integralChains A).X n) :
      EX (i a) = Finsupp.mapDomain f (EA a) := by
    have h := LinearMap.congr_fun hcoord (EA a)
    change EX (i (EA.symm (EA a))) = Finsupp.mapDomain f (EA a) at h
    simpa only [EA.symm_apply_apply] using h
  have hfrange (s : C(integralSimplex n, X)) :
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
    (c : (integralChains X).X n) :
    c = ∑ s ∈ (integralChainCoordinates X n c).support,
      integralSingularGenerator s (integralChainCoordinates X n c s) := by
  apply (integralChainCoordinates X n).injective
  simp only [map_sum]
  calc
    integralChainCoordinates X n c =
        ∑ s ∈ (integralChainCoordinates X n c).support,
          Finsupp.single s (integralChainCoordinates X n c s) :=
      (Finsupp.sum_single (integralChainCoordinates X n c)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s _
      exact (integralChainCoordinates_generator s _).symm

end Poincare.Topology

end FzIntegralChainCoordinates

noncomputable section FzIntegralHomologyZero

/-!
# The augmentation of integral homology in degree zero

Point classes generate degree-zero singular homology. The augmentation sends
each point class to one and is natural for every continuous map.
-/


open CategoryTheory Limits
open scoped Simplicial

universe u

namespace Poincare.Topology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

def integralHomologyZeroAugmentation (X : Type u) [TopologicalSpace X] :
    integralHomology X 0 ⟶ integralCoefficient :=
  (TopCat.of X).singularHomology₀ε integralCoefficient

def integralPointClass (x : X) : integralCoefficient ⟶ integralHomology X 0 :=
  (CategoryStruct.comp ((integralChains X).liftCycles
    (integralSingularGenerator (ContinuousMap.const (integralSimplex 0) x))
    0 (by simp) (by simp) ) ( (integralChains X).homologyπ 0))

theorem integralPointClass_augmentation (x : X) :
    (CategoryStruct.comp (integralPointClass x ) ( integralHomologyZeroAugmentation X)) = 𝟙 _ := by
  exact (TopCat.toSSet.obj (TopCat.of X)).liftCycles_ιChainComplex_homologyπ_homology₀ε
    integralCoefficient _

theorem integralHomologyZero_hom_ext {M : ModuleCat.{u} Int}
    (f g : integralHomology X 0 ⟶ M)
    (h : ∀ x : X, (CategoryStruct.comp (integralPointClass x ) ( f)) = (CategoryStruct.comp (integralPointClass x ) ( g))) : f = g := by
  let K := integralChains X
  let e := K.iCyclesIso 0 0 (by simp) (by simp)
  apply (cancel_epi (K.homologyπ 0)).mp
  apply (cancel_epi e.inv).mp
  apply SSet.chainComplex_hom_ext
  intro z
  obtain ⟨s, rfl⟩ := ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋0⦌)).symm.surjective z
  have hs : s = ContinuousMap.const (integralSimplex 0) (s default) := by
    ext t
    exact congrArg s (Subsingleton.elim t default)
  have hl : (CategoryStruct.comp (integralSingularGenerator s ) ( e.inv)) =
      K.liftCycles (integralSingularGenerator s) 0 (by simp) (by simp) := by
    apply (cancel_mono (K.iCycles 0)).mp
    rw [Category.assoc, HomologicalComplex.iCyclesIso_inv_hom_id,
      Category.comp_id, HomologicalComplex.liftCycles_i]
  change (CategoryStruct.comp (integralSingularGenerator s ) ( (CategoryStruct.comp (e.inv ) ( (CategoryStruct.comp (K.homologyπ 0 ) ( f)))))) =
    (CategoryStruct.comp (integralSingularGenerator s ) ( (CategoryStruct.comp (e.inv ) ( (CategoryStruct.comp (K.homologyπ 0 ) ( g))))))
  rw [← Category.assoc (integralSingularGenerator s), hl,
    ← Category.assoc (integralSingularGenerator s), hl, hs]
  exact h (s default)

theorem integralPointClass_map (f : C(X, Y)) (x : X) :
    (CategoryStruct.comp (integralPointClass x ) ( HomologicalComplex.homologyMap
        (integralChainsFunctor.map (TopCat.ofHom f)) 0)) = integralPointClass (f x) := by
  let F := integralChainsFunctor.map (TopCat.ofHom f)
  let sx := integralSingularGenerator (ContinuousMap.const (integralSimplex 0) x)
  let sy := integralSingularGenerator (ContinuousMap.const (integralSimplex 0) (f x))
  have hs : (CategoryStruct.comp (sx ) ( F.f 0)) = sy := by
    exact integralSingularGenerator_map (ContinuousMap.const (integralSimplex 0) x) f
  have hl : (integralChains Y).liftCycles ((CategoryStruct.comp (sx ) ( F.f 0))) 0 (by simp)
      (by rw [Category.assoc, F.comm, ← Category.assoc]; simp) =
        (integralChains Y).liftCycles sy 0 (by simp) (by simp) := by
    apply (cancel_mono ((integralChains Y).iCycles 0)).mp
    rw [HomologicalComplex.liftCycles_i, HomologicalComplex.liftCycles_i, hs]
  change (CategoryStruct.comp (((CategoryStruct.comp ((integralChains X).liftCycles sx 0 (by simp) (by simp) ) (
      (integralChains X).homologyπ 0))) ) ( HomologicalComplex.homologyMap F 0)) =
    (CategoryStruct.comp ((integralChains Y).liftCycles sy 0 (by simp) (by simp) ) (
      (integralChains Y).homologyπ 0))
  rw [Category.assoc, HomologicalComplex.homologyπ_naturality,
    ← Category.assoc, HomologicalComplex.liftCycles_comp_cyclesMap, hl]

theorem integralHomologyZeroAugmentation_natural (f : C(X, Y)) :
    (CategoryStruct.comp (HomologicalComplex.homologyMap (integralChainsFunctor.map (TopCat.ofHom f)) 0 ) (
      integralHomologyZeroAugmentation Y)) = integralHomologyZeroAugmentation X := by
  apply integralHomologyZero_hom_ext
  intro x
  rw [← Category.assoc, integralPointClass_map,
    integralPointClass_augmentation, integralPointClass_augmentation]

theorem integralHomologyZeroAugmentation_isIso (X : Type u) [TopologicalSpace X]
    [PathConnectedSpace X] : IsIso (integralHomologyZeroAugmentation X) := by
  change IsIso ((TopCat.of X).singularHomology₀ε integralCoefficient)
  infer_instance

/-- For a path-connected target the kernel on `H_0` is the augmentation kernel. -/
def integralHomologyZeroMapKernelIso (f : C(X, Y)) [PathConnectedSpace Y] :
    kernel (HomologicalComplex.homologyMap (integralChainsFunctor.map (TopCat.ofHom f)) 0) ≅
      kernel (integralHomologyZeroAugmentation X) := by
  let := integralHomologyZeroAugmentation_isIso Y
  exact (kernelCompMono _ (integralHomologyZeroAugmentation Y)).symm ≪≫
    kernelIsoOfEq (integralHomologyZeroAugmentation_natural f)

end Poincare.Topology

end FzIntegralHomologyZero

noncomputable section FzIntegralZeroSphere

/-!
# The integral reduced homology of the zero-sphere

The two point classes give two free integral coordinates. Augmentation is
their sum, whose kernel is the integral module generated by their difference.
-/


open CategoryTheory Limits

universe u

namespace Poincare.Topology

def integralPairSum :
    ModuleCat.of Int (Bool → ULift.{u} Int) ⟶ integralCoefficient :=
  ModuleCat.ofHom
    ((LinearMap.proj false : (Bool → ULift.{u} Int) →ₗ[Int] ULift.{u} Int) +
      LinearMap.proj true)

def integralPairSumKernelIso : kernel integralPairSum.{u} ≅ integralCoefficient := by
  let e : LinearMap.ker integralPairSum.{u}.hom ≃ₗ[Int] ULift.{u} Int :=
    { toFun := fun z => z.val false
      invFun := fun a => ⟨fun b => if b then -a else a, by
        change a + -a = 0
        exact add_neg_cancel a⟩
      left_inv := by
        intro z
        apply Subtype.ext
        funext b
        cases b
        · rfl
        · have hz : z.val false + z.val true = 0 := z.property
          have ht : z.val true = -z.val false := by
            simpa using congrArg (fun a => a - z.val false) hz
          exact ht.symm
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact ModuleCat.kernelIsoKer integralPairSum ≪≫ e.toModuleIso

/-- A space with exactly two path components has augmentation kernel `Z`. -/
def integralTwoComponentsAugmentationKernelIso
    (X : Type u) [TopologicalSpace X] (e : ZerothHomotopy X ≃ Bool) :
    kernel (integralHomologyZeroAugmentation X) ≅ integralCoefficient := by
  classical
  let Q : ZerothHomotopy X → ModuleCat.{u} Int := fun _ => integralCoefficient
  let eS : (∐ Q) ≅ ModuleCat.of Int (ZerothHomotopy X →₀ ULift.{u} Int) :=
    colimit.isoColimitCocone
      ⟨_, ModuleCat.finsuppCoconeIsColimit Int (ULift.{u} Int) (ZerothHomotopy X)⟩
  let eF : ModuleCat.of Int (ZerothHomotopy X →₀ ULift.{u} Int) ≅
      ModuleCat.of Int (Bool → ULift.{u} Int) :=
    ((Finsupp.domLCongr (R := Int) (M := ULift.{u} Int) e).trans
      (Finsupp.linearEquivFunOnFinite Int (ULift.{u} Int) Bool)).toModuleIso
  let eH := (TopCat.of X).singularHomology₀Iso integralCoefficient
  let E := eH ≪≫ eS ≪≫ eF
  have hsum : (CategoryStruct.comp (eS.hom ) ( (CategoryStruct.comp (eF.hom ) ( integralPairSum)))) = Limits.Sigma.desc (fun _ => 𝟙 integralCoefficient) := by
    apply Sigma.hom_ext
    intro i
    have hi : (CategoryStruct.comp (Sigma.ι Q i ) ( eS.hom)) =
        ModuleCat.ofHom (Finsupp.lsingle i (R := Int) (M := ULift.{u} Int)) :=
      colimit.isoColimitCocone_ι_hom _ _
    rw [← Category.assoc, hi, Sigma.ι_desc]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    change ((Finsupp.linearEquivFunOnFinite Int (ULift.{u} Int) Bool)
        ((Finsupp.domLCongr (R := Int) (M := ULift.{u} Int) e) (Finsupp.single i a))) false +
      ((Finsupp.linearEquivFunOnFinite Int (ULift.{u} Int) Bool)
        ((Finsupp.domLCongr (R := Int) (M := ULift.{u} Int) e) (Finsupp.single i a))) true = a
    rw [Finsupp.domLCongr_single, Finsupp.linearEquivFunOnFinite_single]
    cases e i <;> simp
  have hE : (CategoryStruct.comp (integralHomologyZeroAugmentation X ) ( (Iso.refl integralCoefficient).hom)) =
      (CategoryStruct.comp (E.hom ) ( integralPairSum)) := by
    rw [Iso.refl_hom, Category.comp_id]
    change integralHomologyZeroAugmentation X = (CategoryStruct.comp (((CategoryStruct.comp (eH.hom ) ( (CategoryStruct.comp (eS.hom ) ( eF.hom))))) ) ( integralPairSum))
    rw [Category.assoc, Category.assoc, hsum]
    exact ((TopCat.of X).singularHomology₀Iso_sigma_desc_id integralCoefficient).symm
  exact kernel.mapIso _ _ E (Iso.refl _) hE ≪≫ integralPairSumKernelIso

def integralZerothHomotopyEquivOfTotallyDisconnected
    (X : Type u) [TopologicalSpace X] [TotallyDisconnectedSpace X] :
    ZerothHomotopy X ≃ X where
  toFun := ZerothHomotopy.lift id (by
    intro x y p
    have h := TotallyDisconnectedSpace.eq_of_continuous p p.continuous 0 1
    simpa using h)
  invFun := ZerothHomotopy.mk
  left_inv := by
    intro q
    obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective q
    rfl
  right_inv := fun _ => rfl

def integralRealUnitSphereEquivBool : Metric.sphere (0 : Real) 1 ≃ Bool where
  toFun x := if x.val = 1 then true else false
  invFun b := ⟨if b then 1 else -1, by cases b <;> simp⟩
  left_inv x := by
    have hxnorm : |x.val| = 1 := by
      have hx : dist x.val (0 : Real) = 1 := x.property
      rw [Real.dist_eq, sub_zero] at hx
      exact hx
    have hx : x.val = 1 ∨ x.val = -1 := abs_eq_abs.mp (by simpa using hxnorm)
    apply Subtype.ext
    rcases hx with hx | hx <;> norm_num [hx]
  right_inv b := by cases b <;> norm_num

def integralZeroSphereEquivBool :
    Metric.sphere (0 : EuclideanSpace Real (Fin 1)) 1 ≃ Bool := by
  let e := (OrthonormalBasis.singleton (Fin 1) Real).repr.symm
  let eS : Metric.sphere (0 : EuclideanSpace Real (Fin 1)) 1 ≃ Metric.sphere (0 : Real) 1 :=
    e.toEquiv.subtypeEquiv (fun x => by
      simp only [Metric.mem_sphere, dist_zero_right]
      change (‖x‖ = 1) ↔ ‖e x‖ = 1
      rw [e.norm_map]
      rfl)
  exact eS.trans integralRealUnitSphereEquivBool

/-- The zero-sphere supplies the explicit integral base of sphere homology. -/
def integralZeroSphereAugmentationKernelIso :
    kernel (integralHomologyZeroAugmentation
      (Metric.sphere (0 : EuclideanSpace Real (Fin 1)) 1)) ≅ integralCoefficient := by
  let S := Metric.sphere (0 : EuclideanSpace Real (Fin 1)) 1
  let : Finite S := Finite.of_equiv Bool integralZeroSphereEquivBool.symm
  exact integralTwoComponentsAugmentationKernelIso S
    ((integralZerothHomotopyEquivOfTotallyDisconnected S).trans integralZeroSphereEquivBool)

end Poincare.Topology

end FzIntegralZeroSphere

noncomputable section FzIntegralSmallChains

/-!
# Small integral singular chains

Small chains are the integer span of singular simplices whose entire image
lies in one member of the supplied family. The differential and inclusion
are restrictions of the actual singular-chain maps.
-/


open CategoryTheory
open scoped BigOperators

universe u v

namespace Poincare.Topology

variable {X : Type u} [TopologicalSpace X] {I : Type v}

def IntegralSmallSimplex (U : I → Set X) {n : Nat}
    (s : C(integralSimplex n, X)) : Prop :=
  ∃ i, Set.range s ⊆ U i

def integralSmallChains (U : I → Set X) (n : Nat) :
    Submodule Int ((integralChains X).X n) :=
  Submodule.span Int (Set.range (fun s : {s : C(integralSimplex n, X) //
    IntegralSmallSimplex U s} => integralSingularGenerator s.val (ULift.up 1)))

def integralSmallChainComplex (U : I → Set X) :
    ChainComplex (ModuleCat.{u} Int) Nat := by
  have hpres (i j : Nat) (c : integralSmallChains U i) :
      (integralChains X).d i j c.val ∈ integralSmallChains U j := by
    by_cases hij : (ComplexShape.down Nat).Rel i j
    · change j + 1 = i at hij
      subst i
      have hle : integralSmallChains U (j + 1) ≤
          (integralSmallChains U j).comap ((integralChains X).d (j + 1) j).hom := by
        apply Submodule.span_le.mpr
        rintro _ ⟨s, rfl⟩
        change (integralChains X).d (j + 1) j
          (integralSingularGenerator s.val (ULift.up 1)) ∈ integralSmallChains U j
        let ev : (integralCoefficient.{u} ⟶ (integralChains X).X j) →+
            (integralChains X).X j :=
          { toFun := fun f => f (ULift.up 1)
            map_zero' := rfl
            map_add' := fun _ _ => rfl }
        have he := congrArg ev (integralSingularGenerator_boundary s.val)
        rw [map_sum] at he
        change (integralChains X).d (j + 1) j
          (integralSingularGenerator s.val (ULift.up 1)) = _ at he
        rw [he]
        apply Submodule.sum_mem
        intro k _
        rw [map_zsmul]
        apply (integralSmallChains U j).toAddSubgroup.zsmul_mem
        change integralSingularGenerator (s.val.comp (integralSimplexFace j k))
          (ULift.up 1) ∈ integralSmallChains U j
        apply Submodule.subset_span
        refine ⟨⟨s.val.comp (integralSimplexFace j k), ?_⟩, rfl⟩
        rcases s.property with ⟨a, ha⟩
        refine ⟨a, ?_⟩
        rintro _ ⟨z, rfl⟩
        exact ha ⟨integralSimplexFace j k z, rfl⟩
      exact hle c.property
    · rw [(integralChains X).shape i j hij]
      exact (integralSmallChains U j).zero_mem
  let C : Nat → ModuleCat.{u} Int := fun n =>
    letI : Module Int (integralSmallChains U n) := (integralSmallChains U n).module
    ModuleCat.of Int (integralSmallChains U n)
  let d (i j : Nat) : C i ⟶ C j := by
    letI : Module Int (integralSmallChains U i) := (integralSmallChains U i).module
    letI : Module Int (integralSmallChains U j) := (integralSmallChains U j).module
    exact ModuleCat.ofHom (LinearMap.codRestrict (integralSmallChains U j)
      (((integralChains X).d i j).hom.domRestrict (integralSmallChains U i)) (hpres i j))
  refine { X := C, d := d, shape := ?_, d_comp_d' := ?_ }
  · intro i j hij
    apply ConcreteCategory.hom_ext
    intro c
    apply Subtype.ext
    change (integralChains X).d i j c.val = 0
    rw [(integralChains X).shape i j hij]
    rfl
  · intro i j k _ _
    apply ConcreteCategory.hom_ext
    intro c
    apply Subtype.ext
    change (integralChains X).d j k ((integralChains X).d i j c.val) = 0
    exact congrArg (fun f : (integralChains X).X i ⟶ (integralChains X).X k =>
      f c.val) ((integralChains X).d_comp_d i j k)

def integralSmallChainInclusion (U : I → Set X) :
    integralSmallChainComplex U ⟶ integralChains X where
  f n := by
    letI : Module Int (integralSmallChains U n) := (integralSmallChains U n).module
    exact ModuleCat.ofHom (integralSmallChains U n).subtype
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    rfl

theorem integralSmallChainInclusion_mono (U : I → Set X) :
    Mono (integralSmallChainInclusion U) := by
  apply HomologicalComplex.mono_of_mono_f
  intro n
  apply (ModuleCat.mono_iff_injective _).mpr
  intro a b h
  exact Subtype.ext h

end Poincare.Topology

end FzIntegralSmallChains

noncomputable section FzIntegralChainSupport

/-!
# Support of integral singular chains

These identities express the sum and intersection used in singular excision
in the actual free modules on continuous singular simplices.
-/


open CategoryTheory
open scoped BigOperators

universe u v

namespace Poincare.Topology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {I : Type v}

theorem integralChainCoordinates_map (f : C(X, Y)) (n : Nat)
    (c : (integralChains X).X n) :
    integralChainCoordinates Y n ((integralChainsFunctor.map (TopCat.ofHom f)).f n c) =
      Finsupp.mapDomain (fun s => f.comp s) (integralChainCoordinates X n c) := by
  let EX := integralChainCoordinates X n
  let EY := integralChainCoordinates Y n
  let q := (integralChainsFunctor.map (TopCat.ofHom f)).f n
  have he : EY.toLinearMap.comp (q.hom.comp EX.symm.toLinearMap) =
      Finsupp.lmapDomain (ULift.{u} Int) Int (fun s => f.comp s) := by
    apply Finsupp.lhom_ext
    intro s a
    have hs : EX.symm (Finsupp.single s a) = integralSingularGenerator s a := by
      apply EX.injective
      rw [EX.apply_symm_apply]
      exact (integralChainCoordinates_generator s a).symm
    change EY (q (EX.symm (Finsupp.single s a))) =
      Finsupp.mapDomain (fun s => f.comp s) (Finsupp.single s a)
    rw [hs]
    have hq : q (integralSingularGenerator s a) = integralSingularGenerator (f.comp s) a :=
      congrArg (fun k => k a) (integralSingularGenerator_map s f)
    rw [hq, integralChainCoordinates_generator, Finsupp.mapDomain_single]
  have hec := LinearMap.congr_fun he (EX c)
  change EY (q (EX.symm (EX c))) = Finsupp.mapDomain (fun s => f.comp s) (EX c) at hec
  simpa only [EX.symm_apply_apply] using hec

theorem integralSingularGenerator_mem_small (U : I → Set X) {n : Nat}
    (s : C(integralSimplex n, X)) (hs : IntegralSmallSimplex U s)
    (a : ULift.{u} Int) : integralSingularGenerator s a ∈ integralSmallChains U n := by
  have ha : a = a.down • (ULift.up 1 : ULift.{u} Int) := by
    apply ULift.ext
    simp
  rw [ha, map_zsmul]
  apply (integralSmallChains U n).toAddSubgroup.zsmul_mem
  exact Submodule.subset_span ⟨⟨s, hs⟩, rfl⟩

theorem integralSmallChains_of_support (U : I → Set X) (n : Nat)
    (c : (integralChains X).X n)
    (hc : ∀ s ∈ (integralChainCoordinates X n c).support, IntegralSmallSimplex U s) :
    c ∈ integralSmallChains U n := by
  rw [integral_chain_finite_representation n c]
  apply Submodule.sum_mem
  intro s hs
  exact integralSingularGenerator_mem_small U s (hc s hs) _

theorem integralSmallChains_eq_top_of_univ (U : I → Set X) (i : I)
    (hi : U i = Set.univ) (n : Nat) : integralSmallChains U n = ⊤ := by
  apply top_unique
  intro c _
  apply integralSmallChains_of_support U n c
  intro s _
  exact ⟨i, by rw [hi]; exact Set.subset_univ _⟩

theorem integralSmallChainInclusion_isIso_of_univ (U : I → Set X) (i : I)
    (hi : U i = Set.univ) : IsIso (integralSmallChainInclusion U) := by
  have hdeg (n : Nat) : IsIso ((integralSmallChainInclusion U).f n) := by
    let : Mono ((integralSmallChainInclusion U).f n) :=
      (ModuleCat.mono_iff_injective _).mpr (fun _ _ h => Subtype.ext h)
    let : Epi ((integralSmallChainInclusion U).f n) :=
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
    LinearMap.range ((integralSubspaceChains A).f n).hom ≤ integralSmallChains U n := by
  rintro _ ⟨c, rfl⟩
  apply integralSmallChains_of_support
  intro s hs
  let v : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hcoord := integralChainCoordinates_map v n c
  change integralChainCoordinates X n ((integralSubspaceChains A).f n c) = _ at hcoord
  rw [hcoord] at hs
  obtain ⟨t, rfl⟩ := Finsupp.mem_range_of_mapDomain_ne_zero (Finsupp.mem_support_iff.mp hs)
  refine ⟨i, ?_⟩
  rintro _ ⟨z, rfl⟩
  exact hi (t z).property

theorem integralSingularGenerator_mem_subspace (A : Set X) {n : Nat}
    (s : C(integralSimplex n, X)) (hs : Set.range s ⊆ A) (a : ULift.{u} Int) :
    integralSingularGenerator s a ∈ LinearMap.range ((integralSubspaceChains A).f n).hom := by
  classical
  apply (integral_subspace_range_iff A n _).mpr
  rw [integralChainCoordinates_generator]
  intro t ht
  have hts : t = s := by
    by_contra hne
    exact (Finsupp.mem_support_iff.mp ht) (Finsupp.single_eq_of_ne hne)
  exact hts ▸ hs

theorem integralSubspaceChains_range_preimage (A B : Set X) (n : Nat)
    (c : (integralChains B).X n) :
    (integralSubspaceChains B).f n c ∈ LinearMap.range ((integralSubspaceChains A).f n).hom ↔
      c ∈ LinearMap.range
        ((integralSubspaceChains ((Subtype.val : B → X) ⁻¹' A)).f n).hom := by
  let v : C(B, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let g : C(integralSimplex n, B) → C(integralSimplex n, X) := fun s => v.comp s
  have hg : Function.Injective g := by
    intro s t h
    ext z
    exact congrArg (fun q : C(integralSimplex n, X) => q z) h
  rw [integral_subspace_range_iff, integral_subspace_range_iff]
  have hcoord := integralChainCoordinates_map v n c
  change integralChainCoordinates X n ((integralSubspaceChains B).f n c) =
    Finsupp.mapDomain g (integralChainCoordinates B n c) at hcoord
  rw [hcoord]
  constructor
  · intro h s hs x hx
    have hmem : g s ∈ (Finsupp.mapDomain g (integralChainCoordinates B n c)).support := by
      rw [Finsupp.mem_support_iff, Finsupp.mapDomain_apply hg]
      exact Finsupp.mem_support_iff.mp hs
    obtain ⟨z, rfl⟩ := hx
    exact h (g s) hmem ⟨z, rfl⟩
  · intro h s hs x hx
    obtain ⟨t, rfl⟩ := Finsupp.mem_range_of_mapDomain_ne_zero (Finsupp.mem_support_iff.mp hs)
    have ht : t ∈ (integralChainCoordinates B n c).support := by
      rw [Finsupp.mem_support_iff, Finsupp.mapDomain_apply hg] at hs
      exact Finsupp.mem_support_iff.mpr hs
    obtain ⟨z, rfl⟩ := hx
    exact h t ht ⟨z, rfl⟩

theorem integralSmallChains_two_eq_sup (A B : Set X) (n : Nat) :
    integralSmallChains (fun b : Bool => if b then A else B) n =
      LinearMap.range ((integralSubspaceChains A).f n).hom ⊔
        LinearMap.range ((integralSubspaceChains B).f n).hom := by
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

end FzIntegralChainSupport

noncomputable section FzIntegralOrderedChains

/-!
# Integral chains on ordered vertex tuples

The index counts vertices. The empty tuple supplies the auxiliary
augmentation used by the cone formula and the finite subdivision recursion.
-/


open scoped BigOperators

universe u v w

namespace Poincare.Topology

abbrev integralOrderedChains (V : Type u) (k : Nat) :=
  (Fin k → V) →₀ Int

def integralOrderedBoundary (V : Type u) (k : Nat) :
    integralOrderedChains V (k + 1) →ₗ[Int] integralOrderedChains V k :=
  ∑ i : Fin (k + 1), ((-1 : Int) ^ i.val) •
    Finsupp.lmapDomain Int Int (fun v : Fin (k + 1) → V => v ∘ i.succAbove)

def integralOrderedCone {V : Type u} (k : Nat) (b : V) :
    integralOrderedChains V k →ₗ[Int] integralOrderedChains V (k + 1) :=
  Finsupp.lmapDomain Int Int
    (fun v : Fin k → V => Fin.cons (α := fun _ : Fin (k + 1) => V) b v)

def integralOrderedMap {V : Type u} {W : Type v} (k : Nat) (f : V → W) :
    integralOrderedChains V k →ₗ[Int] integralOrderedChains W k :=
  Finsupp.lmapDomain Int Int (fun v : Fin k → V => f ∘ v)

theorem integralOrderedBoundary_single {V : Type u} (k : Nat)
    (v : Fin (k + 1) → V) (a : Int) :
    integralOrderedBoundary V k (Finsupp.single v a) =
      ∑ i : Fin (k + 1), ((-1 : Int) ^ i.val) •
        Finsupp.single (v ∘ i.succAbove) a := by
  simp [integralOrderedBoundary, Finsupp.lmapDomain_apply]

theorem integralOrderedCone_single {V : Type u} (k : Nat) (b : V)
    (v : Fin k → V) (a : Int) :
    integralOrderedCone k b (Finsupp.single v a) =
      Finsupp.single (Fin.cons (α := fun _ : Fin (k + 1) => V) b v) a := by
  simp [integralOrderedCone, Finsupp.lmapDomain_apply]

theorem integralOrderedMap_single {V : Type u} {W : Type v} (k : Nat)
    (f : V → W) (v : Fin k → V) (a : Int) :
    integralOrderedMap k f (Finsupp.single v a) = Finsupp.single (f ∘ v) a := by
  simp [integralOrderedMap, Finsupp.lmapDomain_apply]

theorem integralOrderedBoundary_cone_zero {V : Type u} (b : V)
    (c : integralOrderedChains V 0) :
    integralOrderedBoundary V 0 (integralOrderedCone 0 b c) = c := by
  have h : (integralOrderedBoundary V 0).comp (integralOrderedCone 0 b) =
      LinearMap.id := by
    apply Finsupp.lhom_ext
    intro v a
    change integralOrderedBoundary V 0 (integralOrderedCone 0 b (Finsupp.single v a)) =
      Finsupp.single v a
    rw [integralOrderedCone_single, integralOrderedBoundary_single, Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_smul]
    exact congrArg (fun t : Fin 0 → V => Finsupp.single t a) (Subsingleton.elim _ _)
  exact LinearMap.congr_fun h c

theorem integralOrderedBoundary_cone_succ {V : Type u} (k : Nat) (b : V)
    (c : integralOrderedChains V (k + 1)) :
    integralOrderedBoundary V (k + 1) (integralOrderedCone (k + 1) b c) =
      c - integralOrderedCone k b (integralOrderedBoundary V k c) := by
  have h : (integralOrderedBoundary V (k + 1)).comp (integralOrderedCone (k + 1) b) =
      LinearMap.id - (integralOrderedCone k b).comp (integralOrderedBoundary V k) := by
    apply Finsupp.lhom_ext
    intro v a
    change integralOrderedBoundary V (k + 1)
        (integralOrderedCone (k + 1) b (Finsupp.single v a)) =
      Finsupp.single v a - integralOrderedCone k b
        (integralOrderedBoundary V k (Finsupp.single v a))
    have hzero :
        Fin.cons (α := fun _ : Fin (k + 2) => V) b v ∘
          (0 : Fin (k + 2)).succAbove = v := by
      funext i
      rfl
    have hremove (i : Fin (k + 1)) : i.removeNth v = v ∘ i.succAbove := by
      funext j
      rfl
    rw [integralOrderedCone_single, integralOrderedBoundary_single,
      integralOrderedBoundary_single, map_sum, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_smul, hzero, Fin.val_succ, pow_succ,
      mul_neg, mul_one, neg_smul, map_smul, integralOrderedCone_single,
      Fin.cons_comp_succ_succAbove, hremove, ← Finset.sum_neg_distrib,
      sub_eq_add_neg]
  exact LinearMap.congr_fun h c

theorem integralOrderedBoundary_boundary {V : Type u} (k : Nat)
    (c : integralOrderedChains V (k + 2)) :
    integralOrderedBoundary V k (integralOrderedBoundary V (k + 1) c) = 0 := by
  induction k with
  | zero =>
      have h : (integralOrderedBoundary V 0).comp (integralOrderedBoundary V 1) = 0 := by
        apply Finsupp.lhom_ext
        intro v a
        change integralOrderedBoundary V 0
          (integralOrderedBoundary V 1 (Finsupp.single v a)) = 0
        have hv : Finsupp.single v a =
            integralOrderedCone 1 (v 0) (Finsupp.single (Fin.tail v) a) := by
          rw [integralOrderedCone_single, Fin.cons_self_tail]
        rw [hv, integralOrderedBoundary_cone_succ, map_sub,
          integralOrderedBoundary_cone_zero, sub_self]
      exact LinearMap.congr_fun h c
  | succ k ih =>
      have h : (integralOrderedBoundary V (k + 1)).comp
          (integralOrderedBoundary V (k + 2)) = 0 := by
        apply Finsupp.lhom_ext
        intro v a
        change integralOrderedBoundary V (k + 1)
          (integralOrderedBoundary V (k + 2) (Finsupp.single v a)) = 0
        have hv : Finsupp.single v a =
            integralOrderedCone (k + 2) (v 0) (Finsupp.single (Fin.tail v) a) := by
          rw [integralOrderedCone_single, Fin.cons_self_tail]
        rw [hv, integralOrderedBoundary_cone_succ, map_sub,
          integralOrderedBoundary_cone_succ, ih, map_zero, sub_zero, sub_self]
      exact LinearMap.congr_fun h c

theorem integralOrderedMap_boundary {V : Type u} {W : Type v} (k : Nat)
    (f : V → W) (c : integralOrderedChains V (k + 1)) :
    integralOrderedMap k f (integralOrderedBoundary V k c) =
      integralOrderedBoundary W k (integralOrderedMap (k + 1) f c) := by
  have h : (integralOrderedMap k f).comp (integralOrderedBoundary V k) =
      (integralOrderedBoundary W k).comp (integralOrderedMap (k + 1) f) := by
    apply Finsupp.lhom_ext
    intro v a
    change integralOrderedMap k f (integralOrderedBoundary V k (Finsupp.single v a)) =
      integralOrderedBoundary W k (integralOrderedMap (k + 1) f (Finsupp.single v a))
    rw [integralOrderedBoundary_single, map_sum, integralOrderedMap_single,
      integralOrderedBoundary_single]
    simp only [map_smul, integralOrderedMap_single, Function.comp_assoc]
  exact LinearMap.congr_fun h c

theorem integralOrderedMap_cone {V : Type u} {W : Type v} (k : Nat)
    (f : V → W) (b : V) (c : integralOrderedChains V k) :
    integralOrderedMap (k + 1) f (integralOrderedCone k b c) =
      integralOrderedCone k (f b) (integralOrderedMap k f c) := by
  have h : (integralOrderedMap (k + 1) f).comp (integralOrderedCone k b) =
      (integralOrderedCone k (f b)).comp (integralOrderedMap k f) := by
    apply Finsupp.lhom_ext
    intro v a
    change integralOrderedMap (k + 1) f (integralOrderedCone k b (Finsupp.single v a)) =
      integralOrderedCone k (f b) (integralOrderedMap k f (Finsupp.single v a))
    rw [integralOrderedCone_single, integralOrderedMap_single,
      integralOrderedMap_single, integralOrderedCone_single]
    apply congrArg (fun t : Fin (k + 1) → W => Finsupp.single t a)
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  exact LinearMap.congr_fun h c

end Poincare.Topology

end FzIntegralOrderedChains

noncomputable section FzIntegralOrderedSubdivision

/-!
# Subdivision and prism on ordered integral chains

Both maps use the augmented vertex-count grading. Their recursions require
only a center of each nonempty tuple; geometric properties of the center
are explicit hypotheses of the naturality and support statements.
-/


open scoped BigOperators

universe u v

namespace Poincare.Topology

def integralOrderedSubdivision {V : Type u}
    (b : ∀ n : Nat, (Fin (n + 1) → V) → V) (k : Nat) :
    integralOrderedChains V k →ₗ[Int] integralOrderedChains V k :=
  Nat.rec (motive := fun k => integralOrderedChains V k →ₗ[Int] integralOrderedChains V k)
    LinearMap.id
    (fun k S => Finsupp.lsum Int (fun v : Fin (k + 1) → V =>
      (LinearMap.id : Int →ₗ[Int] Int).smulRight
        (integralOrderedCone k (b k v)
          (S (integralOrderedBoundary V k (Finsupp.single v 1)))))) k

def integralOrderedPrism {V : Type u}
    (b : ∀ n : Nat, (Fin (n + 1) → V) → V) (k : Nat) :
    integralOrderedChains V k →ₗ[Int] integralOrderedChains V (k + 1) :=
  Nat.rec (motive := fun k =>
      integralOrderedChains V k →ₗ[Int] integralOrderedChains V (k + 1))
    0
    (fun k T => Finsupp.lsum Int (fun v : Fin (k + 1) → V =>
      (LinearMap.id : Int →ₗ[Int] Int).smulRight
        (integralOrderedCone (k + 1) (b k v)
          (Finsupp.single v 1 -
            integralOrderedSubdivision b (k + 1) (Finsupp.single v 1) -
            T (integralOrderedBoundary V k (Finsupp.single v 1)))))) k

variable {V : Type u}
variable (b : ∀ n : Nat, (Fin (n + 1) → V) → V)

theorem integralOrderedSubdivision_zero :
    integralOrderedSubdivision b 0 = LinearMap.id := rfl

theorem integralOrderedSubdivision_single_succ (k : Nat)
    (v : Fin (k + 1) → V) :
    integralOrderedSubdivision b (k + 1) (Finsupp.single v 1) =
      integralOrderedCone k (b k v)
        (integralOrderedSubdivision b k
          (integralOrderedBoundary V k (Finsupp.single v 1))) := by
  simp [integralOrderedSubdivision, Finsupp.lsum_single, LinearMap.smulRight_apply]

theorem integralOrderedPrism_zero : integralOrderedPrism b 0 = 0 := rfl

theorem integralOrderedPrism_single_succ (k : Nat)
    (v : Fin (k + 1) → V) :
    integralOrderedPrism b (k + 1) (Finsupp.single v 1) =
      integralOrderedCone (k + 1) (b k v)
        (Finsupp.single v 1 -
          integralOrderedSubdivision b (k + 1) (Finsupp.single v 1) -
          integralOrderedPrism b k
            (integralOrderedBoundary V k (Finsupp.single v 1))) := by
  simp [integralOrderedPrism, Finsupp.lsum_single, LinearMap.smulRight_apply]

theorem integralOrderedSubdivision_one
    (hb : ∀ v : Fin 1 → V, b 0 v = v 0) :
    integralOrderedSubdivision b 1 = LinearMap.id := by
  apply Finsupp.lhom_ext'
  intro v
  apply LinearMap.ext_ring
  change integralOrderedSubdivision b 1 (Finsupp.single v 1) = Finsupp.single v 1
  rw [integralOrderedSubdivision_single_succ, integralOrderedSubdivision_zero]
  change integralOrderedCone 0 (b 0 v)
    (integralOrderedBoundary V 0 (Finsupp.single v 1)) = Finsupp.single v 1
  rw [integralOrderedBoundary_single, Fin.sum_univ_one]
  simp only [Fin.val_zero, pow_zero, one_smul, integralOrderedCone_single, hb]
  apply congrArg (fun t : Fin 1 → V => Finsupp.single t (1 : Int))
  funext i
  have hi : i = 0 := Fin.eq_zero i
  subst i
  rfl

theorem integralOrderedPrism_one
    (hb : ∀ v : Fin 1 → V, b 0 v = v 0) :
    integralOrderedPrism b 1 = 0 := by
  apply Finsupp.lhom_ext'
  intro v
  apply LinearMap.ext_ring
  change integralOrderedPrism b 1 (Finsupp.single v 1) = 0
  rw [integralOrderedPrism_single_succ, integralOrderedSubdivision_one b hb,
    integralOrderedPrism_zero]
  simp

theorem integralOrderedSubdivision_boundary (k : Nat)
    (c : integralOrderedChains V (k + 1)) :
    integralOrderedBoundary V k (integralOrderedSubdivision b (k + 1) c) =
      integralOrderedSubdivision b k (integralOrderedBoundary V k c) := by
  induction k with
  | zero =>
      have h : (integralOrderedBoundary V 0).comp (integralOrderedSubdivision b 1) =
          (integralOrderedSubdivision b 0).comp (integralOrderedBoundary V 0) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change integralOrderedBoundary V 0
          (integralOrderedSubdivision b 1 (Finsupp.single v 1)) =
            integralOrderedSubdivision b 0
              (integralOrderedBoundary V 0 (Finsupp.single v 1))
        rw [integralOrderedSubdivision_single_succ, integralOrderedBoundary_cone_zero]
      exact LinearMap.congr_fun h c
  | succ k ih =>
      have h : (integralOrderedBoundary V (k + 1)).comp
          (integralOrderedSubdivision b (k + 2)) =
          (integralOrderedSubdivision b (k + 1)).comp
            (integralOrderedBoundary V (k + 1)) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change integralOrderedBoundary V (k + 1)
          (integralOrderedSubdivision b (k + 2) (Finsupp.single v 1)) =
            integralOrderedSubdivision b (k + 1)
              (integralOrderedBoundary V (k + 1) (Finsupp.single v 1))
        rw [integralOrderedSubdivision_single_succ, integralOrderedBoundary_cone_succ,
          ih, integralOrderedBoundary_boundary, map_zero, map_zero, sub_zero]
      exact LinearMap.congr_fun h c

theorem integralOrderedPrism_boundary (k : Nat)
    (c : integralOrderedChains V (k + 1)) :
    integralOrderedBoundary V (k + 1) (integralOrderedPrism b (k + 1) c) +
      integralOrderedPrism b k (integralOrderedBoundary V k c) =
        c - integralOrderedSubdivision b (k + 1) c := by
  induction k with
  | zero =>
      have h : (integralOrderedBoundary V 1).comp (integralOrderedPrism b 1) +
          (integralOrderedPrism b 0).comp (integralOrderedBoundary V 0) =
          LinearMap.id - integralOrderedSubdivision b 1 := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change integralOrderedBoundary V 1
            (integralOrderedPrism b 1 (Finsupp.single v 1)) +
          integralOrderedPrism b 0 (integralOrderedBoundary V 0 (Finsupp.single v 1)) =
            Finsupp.single v 1 - integralOrderedSubdivision b 1 (Finsupp.single v 1)
        rw [integralOrderedPrism_single_succ, integralOrderedPrism_zero]
        simp only [LinearMap.zero_apply, sub_zero, add_zero]
        have hz : integralOrderedBoundary V 0
            (Finsupp.single v 1 - integralOrderedSubdivision b 1 (Finsupp.single v 1)) =
            0 := by
          rw [map_sub, integralOrderedSubdivision_boundary, integralOrderedSubdivision_zero]
          exact sub_self _
        rw [integralOrderedBoundary_cone_succ, hz, map_zero, sub_zero]
      exact LinearMap.congr_fun h c
  | succ k ih =>
      have h : (integralOrderedBoundary V (k + 2)).comp
          (integralOrderedPrism b (k + 2)) +
          (integralOrderedPrism b (k + 1)).comp (integralOrderedBoundary V (k + 1)) =
          LinearMap.id - integralOrderedSubdivision b (k + 2) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change integralOrderedBoundary V (k + 2)
            (integralOrderedPrism b (k + 2) (Finsupp.single v 1)) +
          integralOrderedPrism b (k + 1)
            (integralOrderedBoundary V (k + 1) (Finsupp.single v 1)) =
          Finsupp.single v 1 - integralOrderedSubdivision b (k + 2) (Finsupp.single v 1)
        have ht := ih (integralOrderedBoundary V (k + 1) (Finsupp.single v 1))
        rw [integralOrderedBoundary_boundary, map_zero, add_zero] at ht
        have hz : integralOrderedBoundary V (k + 1)
            (Finsupp.single v 1 - integralOrderedSubdivision b (k + 2) (Finsupp.single v 1) -
              integralOrderedPrism b (k + 1)
                (integralOrderedBoundary V (k + 1) (Finsupp.single v 1))) = 0 := by
          rw [map_sub, map_sub, integralOrderedSubdivision_boundary, ht, sub_self]
        rw [integralOrderedPrism_single_succ, integralOrderedBoundary_cone_succ,
          hz, map_zero, sub_zero, sub_add_cancel]
      exact LinearMap.congr_fun h c

theorem integralOrderedSubdivision_map {W : Type v}
    (bW : ∀ n : Nat, (Fin (n + 1) → W) → W) (f : V → W)
    (hb : ∀ (n : Nat) (v : Fin (n + 1) → V), f (b n v) = bW n (f ∘ v))
    (k : Nat) (c : integralOrderedChains V k) :
    integralOrderedMap k f (integralOrderedSubdivision b k c) =
      integralOrderedSubdivision bW k (integralOrderedMap k f c) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have h : (integralOrderedMap (k + 1) f).comp (integralOrderedSubdivision b (k + 1)) =
          (integralOrderedSubdivision bW (k + 1)).comp (integralOrderedMap (k + 1) f) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change integralOrderedMap (k + 1) f
            (integralOrderedSubdivision b (k + 1) (Finsupp.single v 1)) =
          integralOrderedSubdivision bW (k + 1)
            (integralOrderedMap (k + 1) f (Finsupp.single v 1))
        rw [integralOrderedSubdivision_single_succ, integralOrderedMap_cone, ih,
          integralOrderedMap_boundary, integralOrderedMap_single,
          integralOrderedSubdivision_single_succ, hb]
      exact LinearMap.congr_fun h c

theorem integralOrderedPrism_map {W : Type v}
    (bW : ∀ n : Nat, (Fin (n + 1) → W) → W) (f : V → W)
    (hb : ∀ (n : Nat) (v : Fin (n + 1) → V), f (b n v) = bW n (f ∘ v))
    (k : Nat) (c : integralOrderedChains V k) :
    integralOrderedMap (k + 1) f (integralOrderedPrism b k c) =
      integralOrderedPrism bW k (integralOrderedMap k f c) := by
  induction k with
  | zero => simp only [integralOrderedPrism_zero, LinearMap.zero_apply, map_zero]
  | succ k ih =>
      have h : (integralOrderedMap (k + 2) f).comp (integralOrderedPrism b (k + 1)) =
          (integralOrderedPrism bW (k + 1)).comp (integralOrderedMap (k + 1) f) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change integralOrderedMap (k + 2) f
            (integralOrderedPrism b (k + 1) (Finsupp.single v 1)) =
          integralOrderedPrism bW (k + 1)
            (integralOrderedMap (k + 1) f (Finsupp.single v 1))
        rw [integralOrderedPrism_single_succ, integralOrderedMap_cone,
          (integralOrderedMap (k + 1) f).map_sub,
          (integralOrderedMap (k + 1) f).map_sub,
          integralOrderedMap_single, integralOrderedSubdivision_map b bW f hb,
          ih, integralOrderedMap_boundary, integralOrderedMap_single,
          integralOrderedPrism_single_succ, hb]
      exact LinearMap.congr_fun h c

theorem integralOrderedSubdivision_support (A : Set V)
    (hA : ∀ (n : Nat) (v : Fin (n + 1) → V), Set.range v ⊆ A → b n v ∈ A)
    (k : Nat) (c : integralOrderedChains V k)
    (hc : ∀ v ∈ c.support, Set.range v ⊆ A) :
    ∀ v ∈ (integralOrderedSubdivision b k c).support, Set.range v ⊆ A := by
  classical
  induction k with
  | zero => exact hc
  | succ k ih =>
      have hfaces (v : Fin (k + 1) → V) (hv : Set.range v ⊆ A) :
          ∀ w ∈ (integralOrderedBoundary V k (Finsupp.single v 1)).support,
            Set.range w ⊆ A := by
        intro w hw
        rw [integralOrderedBoundary_single] at hw
        obtain ⟨i, _, hwi⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hw)
        have heq : w = v ∘ i.succAbove :=
          ((Finsupp.mem_support_single _ _ _).mp (Finsupp.support_smul hwi)).1
        subst w
        rintro _ ⟨j, rfl⟩
        exact hv ⟨i.succAbove j, rfl⟩
      intro w hw
      change w ∈ (c.sum (fun v a => a • integralOrderedCone k (b k v)
        (integralOrderedSubdivision b k
          (integralOrderedBoundary V k (Finsupp.single v 1))))).support at hw
      obtain ⟨v, hvc, hw⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum hw)
      have hwcone := Finsupp.support_smul hw
      change w ∈ (Finsupp.mapDomain
        (fun t : Fin k → V => Fin.cons (α := fun _ : Fin (k + 1) => V) (b k v) t)
        (integralOrderedSubdivision b k
          (integralOrderedBoundary V k (Finsupp.single v 1)))).support at hwcone
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hwcone)
      have htA : Set.range t ⊆ A :=
        ih _ (hfaces v (hc v hvc)) t ht
      rintro _ ⟨j, rfl⟩
      refine Fin.cases ?_ (fun i => ?_) j
      · exact hA k v (hc v hvc)
      · exact htA ⟨i, rfl⟩

end Poincare.Topology

end FzIntegralOrderedSubdivision

noncomputable section FzIntegralSimplexSubdivisionGeometry

/-!
# Geometry of integral simplex subdivision

The mean and affine maps use the ambient real coordinates of the actual
standard simplex. The mesh estimates concern every supported ordered tuple,
including repeated vertices and zero-dimensional simplices.
-/


open scoped BigOperators

namespace Poincare.Topology

def integralSimplexVertices (n : Nat) : Fin (n + 1) → integralSimplex n :=
  fun i => stdSimplex.vertex (S := Real) i

def integralSimplexBarycenter (d n : Nat)
    (v : Fin (n + 1) → integralSimplex d) : integralSimplex d := by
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

def integralSimplexAffine {d n : Nat}
    (v : Fin (n + 1) → integralSimplex d) :
    C(integralSimplex n, integralSimplex d) where
  toFun x := ⟨∑ i, x.val i • (v i).val,
    (convex_stdSimplex Real (Fin (d + 1))).sum_mem
      (fun i _ => x.property.1 i) x.property.2 (fun i _ => (v i).property)⟩
  continuous_toFun := Continuous.subtype_mk
    (continuous_finsetSum Finset.univ (fun i _ =>
      ((continuous_apply i).comp continuous_subtype_val).smul continuous_const)) _

theorem integralSimplexBarycenter_val (d n : Nat)
    (v : Fin (n + 1) → integralSimplex d) :
    (integralSimplexBarycenter d n v).val =
      ((n + 1 : Real)⁻¹) • ∑ i, (v i).val := rfl

theorem integralSimplexBarycenter_one (d : Nat) (v : Fin 1 → integralSimplex d) :
    integralSimplexBarycenter d 0 v = v 0 := by
  apply Subtype.ext
  simp [integralSimplexBarycenter_val]

theorem integralSimplexAffine_apply {d n : Nat}
    (v : Fin (n + 1) → integralSimplex d) (x : integralSimplex n) :
    (integralSimplexAffine v x).val = ∑ i, x.val i • (v i).val := rfl

theorem integralSimplexAffine_vertex {d n : Nat}
    (v : Fin (n + 1) → integralSimplex d) (i : Fin (n + 1)) :
    integralSimplexAffine v (integralSimplexVertices n i) = v i := by
  apply Subtype.ext
  funext j
  simp [integralSimplexAffine, integralSimplexVertices, stdSimplex.vertex,
    Pi.single_apply]

theorem integralSimplexAffine_vertices (n : Nat) :
    integralSimplexAffine (integralSimplexVertices n) = ContinuousMap.id _ := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  funext j
  simp [integralSimplexAffine, integralSimplexVertices, stdSimplex.vertex,
    Pi.single_apply]

theorem integralSimplexAffine_comp {d n k : Nat}
    (v : Fin (n + 1) → integralSimplex d)
    (w : Fin (k + 1) → integralSimplex n) :
    (integralSimplexAffine v).comp (integralSimplexAffine w) =
      integralSimplexAffine (fun i => integralSimplexAffine v (w i)) := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  simp only [ContinuousMap.comp_apply, integralSimplexAffine_apply]
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem integralSimplexAffine_barycenter {d n k : Nat}
    (v : Fin (n + 1) → integralSimplex d)
    (w : Fin (k + 1) → integralSimplex n) :
    integralSimplexAffine v (integralSimplexBarycenter n k w) =
      integralSimplexBarycenter d k (fun i => integralSimplexAffine v (w i)) := by
  apply Subtype.ext
  simp only [integralSimplexAffine_apply, integralSimplexBarycenter_val]
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem integralSimplexAffine_face {d n : Nat}
    (v : Fin (n + 2) → integralSimplex d) (i : Fin (n + 2)) :
    (integralSimplexAffine v).comp (integralSimplexFace n i) =
      integralSimplexAffine (v ∘ i.succAbove) := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  simp only [ContinuousMap.comp_apply, integralSimplexAffine_apply]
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
    (v : Fin (n + 1) → integralSimplex d) (D : Real) (hD : 0 ≤ D)
    (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (z : integralSimplex d)
    (hz : z.val ∈ convexHull Real (Set.range (fun i => (v i).val))) :
    dist (integralSimplexBarycenter d n v) z ≤ (n : Real) / (n + 1) * D := by
  have _ := hD
  have hn : (n + 1 : Real) ≠ 0 := by positivity
  have hmean (j : Fin (n + 1)) :
      (integralSimplexBarycenter d n v).val - (v j).val =
        (n + 1 : Real)⁻¹ • ∑ i, ((v i).val - (v j).val) := by
    rw [integralSimplexBarycenter_val]
    funext l
    simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_sub, Pi.mul_apply,
      Pi.add_apply, Pi.natCast_apply, Pi.one_apply, ← mul_assoc,
      inv_mul_cancel₀ hn, one_mul]
  have hvertex (j : Fin (n + 1)) :
      dist (integralSimplexBarycenter d n v).val (v j).val ≤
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
      Metric.closedBall (integralSimplexBarycenter d n v).val
        ((n : Real) / (n + 1) * D) := by
    apply convexHull_min _ (convex_closedBall _ _)
    rintro _ ⟨j, rfl⟩
    simpa only [Metric.mem_closedBall, dist_comm] using hvertex j
  change dist (integralSimplexBarycenter d n v).val z.val ≤ _
  rw [dist_comm]
  exact hball hz

theorem integralSimplexAffine_dist_le {d n : Nat}
    (v : Fin (n + 1) → integralSimplex d) (D : Real) (hD : 0 ≤ D)
    (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (x y : integralSimplex n) : dist (integralSimplexAffine v x)
      (integralSimplexAffine v y) ≤ D := by
  have _ := hD
  have hmem (z : integralSimplex n) :
      (integralSimplexAffine v z).val ∈
        convexHull Real (Set.range (fun i => (v i).val)) := by
    rw [integralSimplexAffine_apply]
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
    (v : Fin (n + 1) → integralSimplex d) (D : Real) (hD : 0 ≤ D)
    (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (w : Fin (n + 1) → integralSimplex d)
    (hw : w ∈ (integralOrderedSubdivision (integralSimplexBarycenter d)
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
      rw [integralOrderedSubdivision_single_succ] at hw
      change w ∈ (Finsupp.mapDomain
        (fun t : Fin (n + 1) → integralSimplex d =>
          Fin.cons (α := fun _ : Fin (n + 2) => integralSimplex d)
            (integralSimplexBarycenter d (n + 1) v) t)
        (integralOrderedSubdivision (integralSimplexBarycenter d) (n + 1)
          (integralOrderedBoundary (integralSimplex d) (n + 1)
            (Finsupp.single v 1)))).support at hw
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hw)
      rw [integralOrderedBoundary_single, map_sum] at ht
      simp only [map_smul] at ht
      obtain ⟨a, _, hta⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum ht)
      have hta' := Finsupp.support_smul hta
      have hface (i j : Fin (n + 1)) :
          dist ((v ∘ a.succAbove) i) ((v ∘ a.succAbove) j) ≤ D :=
        hv (a.succAbove i) (a.succAbove j)
      have htail := ih (v ∘ a.succAbove) D hD hface t hta'
      let A : Set (integralSimplex d) :=
        {p | p.val ∈ convexHull Real (Set.range (fun i => (v i).val))}
      have hA (m : Nat) (u : Fin (m + 1) → integralSimplex d)
          (hu : Set.range u ⊆ A) : integralSimplexBarycenter d m u ∈ A := by
        change (integralSimplexBarycenter d m u).val ∈
          convexHull Real (Set.range (fun i => (v i).val))
        rw [integralSimplexBarycenter_val, Finset.smul_sum]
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
        integralOrderedSubdivision_support (integralSimplexBarycenter d)
          A hA (n + 1) _ hunit t hta'
      have hcenter (j : Fin (n + 1)) :
          dist (integralSimplexBarycenter d (n + 1) v) (t j) ≤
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
    (r : Nat) (v : Fin (n + 1) → integralSimplex d)
    (D : Real) (hD : 0 ≤ D) (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (w : Fin (n + 1) → integralSimplex d)
    (hw : w ∈ (((integralOrderedSubdivision (integralSimplexBarycenter d)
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
      let c := ((integralOrderedSubdivision (integralSimplexBarycenter d)
        (n + 1)) ^ r) (Finsupp.single v 1)
      change w ∈ (c.sum (fun u a => a • integralOrderedCone n
        (integralSimplexBarycenter d n u)
        (integralOrderedSubdivision (integralSimplexBarycenter d) n
          (integralOrderedBoundary (integralSimplex d) n
            (Finsupp.single u 1))))).support at hw
      obtain ⟨u, hu, hwu⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum hw)
      have hwu' : w ∈ (integralOrderedSubdivision (integralSimplexBarycenter d)
          (n + 1) (Finsupp.single u 1)).support := by
        rw [integralOrderedSubdivision_single_succ]
        exact Finsupp.support_smul hwu
      have huD := ih u hu
      have hbound := integralSimplexSubdivision_mesh u
        (((n : Real) / (n + 1)) ^ r * D) (by positivity) huD w hwu'
      simpa only [pow_succ', mul_assoc] using hbound

end Poincare.Topology

end FzIntegralSimplexSubdivisionGeometry

noncomputable section FzIntegralTupleRealization

/-!
# Realization of ordered tuples in actual integral singular chains

Each tuple realizes as its affine singular simplex. Integer linear
extension preserves boundaries, affine changes of model and small support.
-/


open CategoryTheory
open scoped BigOperators

universe u v

namespace Poincare.Topology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {I : Type v}

def integralTupleRealization (d n : Nat) (s : C(integralSimplex d, X)) :
    integralOrderedChains (integralSimplex d) (n + 1) →ₗ[Int]
      (integralChains X).X n :=
  letI : MulAction Int ((integralChains X).X n) :=
    ((integralChains X).X n).isModule.toDistribMulAction.toMulAction
  Finsupp.lsum (N := (integralChains X).X n) Int
    (fun v : Fin (n + 1) → integralSimplex d =>
      (LinearMap.id : Int →ₗ[Int] Int).smulRight (M := (integralChains X).X n)
        (integralSingularGenerator (s.comp (integralSimplexAffine v)) (ULift.up 1)))

theorem integralTupleRealization_single (d n : Nat)
    (s : C(integralSimplex d, X))
    (v : Fin (n + 1) → integralSimplex d) (a : Int) :
    integralTupleRealization d n s (Finsupp.single v a) =
      a • integralSingularGenerator (s.comp (integralSimplexAffine v)) (ULift.up 1) := by
  simp only [integralTupleRealization, Finsupp.lsum_single,
    LinearMap.smulRight_apply, LinearMap.id_apply]
  exact int_smul_eq_zsmul ((integralChains X).X n).isModule a _

theorem integralTupleRealization_boundary (d n : Nat)
    (s : C(integralSimplex d, X))
    (c : integralOrderedChains (integralSimplex d) (n + 2)) :
    (integralChains X).d (n + 1) n (integralTupleRealization d (n + 1) s c) =
      integralTupleRealization d n s
        (integralOrderedBoundary (integralSimplex d) (n + 1) c) := by
  have h : ((integralChains X).d (n + 1) n).hom.comp
        (integralTupleRealization d (n + 1) s) =
      (integralTupleRealization d n s).comp
        (integralOrderedBoundary (integralSimplex d) (n + 1)) := by
    apply Finsupp.lhom_ext'
    intro v
    apply LinearMap.ext_ring
    change (integralChains X).d (n + 1) n
        (integralTupleRealization d (n + 1) s (Finsupp.single v 1)) =
      integralTupleRealization d n s
        (integralOrderedBoundary (integralSimplex d) (n + 1) (Finsupp.single v 1))
    rw [integralTupleRealization_single, one_smul,
      integralOrderedBoundary_single, map_sum]
    simp only [map_zsmul, integralTupleRealization_single, one_smul]
    let ev : (integralCoefficient.{u} ⟶ (integralChains X).X n) →+
        (integralChains X).X n :=
      { toFun := fun f => f (ULift.up 1)
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hg := congrArg ev
      (integralSingularGenerator_boundary (s.comp (integralSimplexAffine v)))
    rw [map_sum] at hg
    change (integralChains X).d (n + 1) n
      (integralSingularGenerator (s.comp (integralSimplexAffine v)) (ULift.up 1)) = _ at hg
    rw [hg]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul]
    apply congrArg (fun x : (integralChains X).X n => ((-1 : Int) ^ i.val) • x)
    change integralSingularGenerator
        (s.comp ((integralSimplexAffine v).comp (integralSimplexFace n i)))
          (ULift.up 1) =
      integralSingularGenerator (s.comp (integralSimplexAffine (v ∘ i.succAbove)))
        (ULift.up 1)
    rw [integralSimplexAffine_face]
  exact LinearMap.congr_fun h c

theorem integralTupleRealization_affine {d e : Nat} (n : Nat)
    (v : Fin (d + 1) → integralSimplex e) (s : C(integralSimplex e, X))
    (c : integralOrderedChains (integralSimplex d) (n + 1)) :
    integralTupleRealization d n (s.comp (integralSimplexAffine v)) c =
      integralTupleRealization e n s
        (integralOrderedMap (n + 1) (integralSimplexAffine v) c) := by
  have h : integralTupleRealization d n (s.comp (integralSimplexAffine v)) =
      (integralTupleRealization e n s).comp
        (integralOrderedMap (n + 1) (integralSimplexAffine v)) := by
    apply Finsupp.lhom_ext
    intro w a
    change integralTupleRealization d n (s.comp (integralSimplexAffine v))
        (Finsupp.single w a) =
      integralTupleRealization e n s
        (integralOrderedMap (n + 1) (integralSimplexAffine v) (Finsupp.single w a))
    rw [integralOrderedMap_single, integralTupleRealization_single,
      integralTupleRealization_single]
    apply congrArg (fun x : (integralChains X).X n => a • x)
    change integralSingularGenerator
        (s.comp ((integralSimplexAffine v).comp (integralSimplexAffine w)))
          (ULift.up 1) =
      integralSingularGenerator
        (s.comp (integralSimplexAffine ((integralSimplexAffine v) ∘ w))) (ULift.up 1)
    rw [integralSimplexAffine_comp]
    rfl
  exact LinearMap.congr_fun h c

theorem integralTupleRealization_small (U : I → Set X) (d n : Nat)
    (s : C(integralSimplex d, X)) (hs : IntegralSmallSimplex U s)
    (c : integralOrderedChains (integralSimplex d) (n + 1)) :
    integralTupleRealization d n s c ∈ integralSmallChains U n := by
  classical
  have hgen (v : Fin (n + 1) → integralSimplex d) (a : Int) :
      integralTupleRealization d n s (Finsupp.single v a) ∈
        integralSmallChains U n := by
    rw [integralTupleRealization_single]
    apply (integralSmallChains U n).toAddSubgroup.zsmul_mem
    apply Submodule.subset_span
    refine ⟨⟨s.comp (integralSimplexAffine v), ?_⟩, rfl⟩
    rcases hs with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact hi ⟨integralSimplexAffine v z, rfl⟩
  rw [← Finsupp.sum_single c]
  change integralTupleRealization d n s
    (∑ v ∈ c.support, Finsupp.single v (c v)) ∈ integralSmallChains U n
  rw [map_sum]
  apply Submodule.sum_mem
  intro v _
  exact hgen v (c v)

end Poincare.Topology

end FzIntegralTupleRealization

noncomputable section FzIntegralSubdivision

/-!
# Barycentric subdivision of actual integral singular chains

The signed ordered operators are realized on each singular simplex.
Their prism, support bounds and geometric mesh control the actual iterates.
-/


open CategoryTheory
open scoped BigOperators Simplicial

universe u v

namespace Poincare.Topology

def integralBarycentricSubdivision (X : Type u) [TopologicalSpace X] :
    integralChains X ⟶ integralChains X := by
  classical
  let R (n : Nat) (s : C(integralSimplex n, X)) :=
    integralTupleRealization n n s
      (integralOrderedSubdivision (integralSimplexBarycenter n) (n + 1)
        (Finsupp.single (integralSimplexVertices n) 1))
  let F (n : Nat) : (integralChains X).X n ⟶ (integralChains X).X n :=
    letI : MulAction Int ((integralChains X).X n) :=
      ((integralChains X).X n).isModule.toDistribMulAction.toMulAction
    ModuleCat.ofHom
      ((Finsupp.lsum (N := (integralChains X).X n) Int
        (fun s : C(integralSimplex n, X) =>
          (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
            (M := (integralChains X).X n) (R n s))).comp
        (integralChainCoordinates X n).toLinearMap)
  have hF (n : Nat) (s : C(integralSimplex n, X)) (a : ULift.{u} Int) :
      F n (integralSingularGenerator s a) = a.down • R n s := by
    let : MulAction Int ((integralChains X).X n) :=
      ((integralChains X).X n).isModule.toDistribMulAction.toMulAction
    change (Finsupp.lsum (N := (integralChains X).X n) Int
      (fun t : C(integralSimplex n, X) =>
        (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
          (M := (integralChains X).X n) (R n t)))
      (integralChainCoordinates X n (integralSingularGenerator s a)) = _
    rw [integralChainCoordinates_generator, Finsupp.lsum_single,
      LinearMap.smulRight_apply]
    exact int_smul_eq_zsmul ((integralChains X).X n).isModule a.down _
  have hface (n : Nat) (s : C(integralSimplex (n + 1), X)) (i : Fin (n + 2)) :
      R n (s.comp (integralSimplexFace n i)) =
        integralTupleRealization (n + 1) n s
          (integralOrderedSubdivision (integralSimplexBarycenter (n + 1)) (n + 1)
            (Finsupp.single (integralSimplexVertices (n + 1) ∘ i.succAbove) 1)) := by
    let w := integralSimplexVertices (n + 1) ∘ i.succAbove
    have hw : integralSimplexAffine w = integralSimplexFace n i := by
      simpa only [w, integralSimplexAffine_vertices, ContinuousMap.id_comp] using
        (integralSimplexAffine_face (integralSimplexVertices (n + 1)) i).symm
    have hb (k : Nat) (v : Fin (k + 1) → integralSimplex n) :
        integralSimplexAffine w (integralSimplexBarycenter n k v) =
          integralSimplexBarycenter (n + 1) k (integralSimplexAffine w ∘ v) :=
      integralSimplexAffine_barycenter w v
    have hvertex : integralSimplexAffine w ∘ integralSimplexVertices n = w := by
      funext j
      exact integralSimplexAffine_vertex w j
    dsimp only [R]
    rw [← hw, integralTupleRealization_affine,
      integralOrderedSubdivision_map (integralSimplexBarycenter n)
        (integralSimplexBarycenter (n + 1)) (integralSimplexAffine w) hb,
      integralOrderedMap_single, hvertex]
  have hunit (n : Nat) (s : C(integralSimplex (n + 1), X)) :
      (integralChains X).d (n + 1) n
          (F (n + 1) (integralSingularGenerator s (ULift.up 1))) =
        F n ((integralChains X).d (n + 1) n
          (integralSingularGenerator s (ULift.up 1))) := by
    let ev : (integralCoefficient.{u} ⟶ (integralChains X).X n) →+
        (integralChains X).X n :=
      { toFun := fun f => f (ULift.up 1)
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hd := congrArg ev (integralSingularGenerator_boundary s)
    rw [map_sum] at hd
    change (integralChains X).d (n + 1) n
      (integralSingularGenerator s (ULift.up 1)) = _ at hd
    rw [hF, one_smul, hd, map_sum]
    dsimp only [R]
    rw [integralTupleRealization_boundary, integralOrderedSubdivision_boundary,
      integralOrderedBoundary_single, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [map_zsmul]
    have hFi : F n (ev (integralSingularGenerator (s.comp (integralSimplexFace n i)))) =
        R n (s.comp (integralSimplexFace n i)) := by
      change F n (integralSingularGenerator (s.comp (integralSimplexFace n i)) (ULift.up 1)) = _
      exact (hF n _ (ULift.up 1)).trans (one_zsmul _)
    exact congrArg (fun c : (integralChains X).X n => ((-1 : Int) ^ i.val) • c)
      ((hface n s i).symm.trans hFi.symm)
  refine { f := F, comm' := ?_ }
  intro i j hij
  change j + 1 = i at hij
  subst i
  apply SSet.chainComplex_hom_ext
  intro x
  obtain ⟨s, rfl⟩ :=
    ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋j + 1⦌)).symm.surjective x
  change (CategoryStruct.comp (integralSingularGenerator s ) ( ((CategoryStruct.comp (F (j + 1) ) ( (integralChains X).d (j + 1) j))))) =
    (CategoryStruct.comp (integralSingularGenerator s ) ( ((CategoryStruct.comp ((integralChains X).d (j + 1) j ) ( F j)))))
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  have ha : a = a.down • (ULift.up 1 : ULift.{u} Int) := by
    apply ULift.ext
    simp
  change (integralChains X).d (j + 1) j (F (j + 1) (integralSingularGenerator s a)) =
    F j ((integralChains X).d (j + 1) j (integralSingularGenerator s a))
  rw [ha]
  simp only [map_zsmul]
  exact congrArg (fun c : (integralChains X).X j => a.down • c) (hunit j s)

def integralSubdivisionPrism (X : Type u) [TopologicalSpace X] :
    Homotopy (𝟙 (integralChains X)) (integralBarycentricSubdivision X) := by
  classical
  let R (n : Nat) (s : C(integralSimplex n, X)) :=
    integralTupleRealization n (n + 1) s
      (integralOrderedPrism (integralSimplexBarycenter n) (n + 1)
        (Finsupp.single (integralSimplexVertices n) 1))
  let T (n : Nat) : (integralChains X).X n ⟶ (integralChains X).X (n + 1) :=
    letI : MulAction Int ((integralChains X).X (n + 1)) :=
      ((integralChains X).X (n + 1)).isModule.toDistribMulAction.toMulAction
    ModuleCat.ofHom
      ((Finsupp.lsum (N := (integralChains X).X (n + 1)) Int
        (fun s : C(integralSimplex n, X) =>
          (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
            (M := (integralChains X).X (n + 1)) (R n s))).comp
        (integralChainCoordinates X n).toLinearMap)
  let P (i j : Nat) : (integralChains X).X i ⟶ (integralChains X).X j :=
    if h : i + 1 = j then (CategoryStruct.comp (T i ) ( eqToHom (congrArg (fun k => (integralChains X).X k) h)))
    else 0
  have hT (n : Nat) (s : C(integralSimplex n, X)) (a : ULift.{u} Int) :
      T n (integralSingularGenerator s a) = a.down • R n s := by
    let : MulAction Int ((integralChains X).X (n + 1)) :=
      ((integralChains X).X (n + 1)).isModule.toDistribMulAction.toMulAction
    change (Finsupp.lsum (N := (integralChains X).X (n + 1)) Int
      (fun t : C(integralSimplex n, X) =>
        (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
          (M := (integralChains X).X (n + 1)) (R n t)))
      (integralChainCoordinates X n (integralSingularGenerator s a)) = _
    rw [integralChainCoordinates_generator, Finsupp.lsum_single,
      LinearMap.smulRight_apply]
    exact int_smul_eq_zsmul ((integralChains X).X (n + 1)).isModule a.down _
  have hS (n : Nat) (s : C(integralSimplex n, X)) :
      (integralBarycentricSubdivision X).f n (integralSingularGenerator s (ULift.up 1)) =
        integralTupleRealization n n s
          (integralOrderedSubdivision (integralSimplexBarycenter n) (n + 1)
            (Finsupp.single (integralSimplexVertices n) 1)) := by
    let Q (t : C(integralSimplex n, X)) :=
      integralTupleRealization n n t
        (integralOrderedSubdivision (integralSimplexBarycenter n) (n + 1)
          (Finsupp.single (integralSimplexVertices n) 1))
    let : MulAction Int ((integralChains X).X n) :=
      ((integralChains X).X n).isModule.toDistribMulAction.toMulAction
    change (Finsupp.lsum (N := (integralChains X).X n) Int
      (fun t : C(integralSimplex n, X) =>
        (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
          (M := (integralChains X).X n) (Q t)))
      (integralChainCoordinates X n (integralSingularGenerator s (ULift.up 1))) = Q s
    rw [integralChainCoordinates_generator, Finsupp.lsum_single,
      LinearMap.smulRight_apply]
    exact (int_smul_eq_zsmul ((integralChains X).X n).isModule 1 _).trans (one_zsmul _)
  have hface (n : Nat) (s : C(integralSimplex (n + 1), X)) (i : Fin (n + 2)) :
      R n (s.comp (integralSimplexFace n i)) =
        integralTupleRealization (n + 1) (n + 1) s
          (integralOrderedPrism (integralSimplexBarycenter (n + 1)) (n + 1)
            (Finsupp.single (integralSimplexVertices (n + 1) ∘ i.succAbove) 1)) := by
    let w := integralSimplexVertices (n + 1) ∘ i.succAbove
    have hw : integralSimplexAffine w = integralSimplexFace n i := by
      simpa only [w, integralSimplexAffine_vertices, ContinuousMap.id_comp] using
        (integralSimplexAffine_face (integralSimplexVertices (n + 1)) i).symm
    have hb (k : Nat) (v : Fin (k + 1) → integralSimplex n) :
        integralSimplexAffine w (integralSimplexBarycenter n k v) =
          integralSimplexBarycenter (n + 1) k (integralSimplexAffine w ∘ v) :=
      integralSimplexAffine_barycenter w v
    have hvertex : integralSimplexAffine w ∘ integralSimplexVertices n = w := by
      funext j
      exact integralSimplexAffine_vertex w j
    dsimp only [R]
    rw [← hw, integralTupleRealization_affine,
      integralOrderedPrism_map (integralSimplexBarycenter n)
        (integralSimplexBarycenter (n + 1)) (integralSimplexAffine w) hb,
      integralOrderedMap_single, hvertex]
  have hunit (n : Nat) (s : C(integralSimplex n, X)) :
      integralSingularGenerator s (ULift.up 1) =
        (dNext n P + prevD n P + (integralBarycentricSubdivision X).f n)
          (integralSingularGenerator s (ULift.up 1)) := by
    cases n with
    | zero =>
        have hzero : T 0 (integralSingularGenerator s (ULift.up 1)) = 0 := by
          rw [hT]
          dsimp only [R]
          rw [integralOrderedPrism_one _ (integralSimplexBarycenter_one 0),
            LinearMap.zero_apply, map_zero]
          exact one_zsmul _
        rw [dNext_eq_zero P 0 (by simp),
          prevD_eq P (show (ComplexShape.down Nat).Rel 1 0 from rfl)]
        simp only [P, dif_pos rfl, eqToHom_refl, Category.comp_id]
        change integralSingularGenerator s (ULift.up 1) =
          0 + (integralChains X).d 1 0 (T 0 (integralSingularGenerator s (ULift.up 1))) +
            (integralBarycentricSubdivision X).f 0 (integralSingularGenerator s (ULift.up 1))
        rw [hzero, map_zero, zero_add, zero_add, hS]
        rw [integralOrderedSubdivision_one _ (integralSimplexBarycenter_one 0)]
        simp only [LinearMap.id_apply, integralTupleRealization_single,
          one_smul, integralSimplexAffine_vertices, ContinuousMap.comp_id]
    | succ n =>
        let ev : (integralCoefficient.{u} ⟶ (integralChains X).X n) →+
            (integralChains X).X n :=
          { toFun := fun f => f (ULift.up 1)
            map_zero' := rfl
            map_add' := fun _ _ => rfl }
        have hd := congrArg ev (integralSingularGenerator_boundary s)
        rw [map_sum] at hd
        change (integralChains X).d (n + 1) n
          (integralSingularGenerator s (ULift.up 1)) = _ at hd
        have htd : T n ((integralChains X).d (n + 1) n
            (integralSingularGenerator s (ULift.up 1))) =
          integralTupleRealization (n + 1) (n + 1) s
            (integralOrderedPrism (integralSimplexBarycenter (n + 1)) (n + 1)
              (integralOrderedBoundary (integralSimplex (n + 1)) (n + 1)
                (Finsupp.single (integralSimplexVertices (n + 1)) 1))) := by
          rw [hd, map_sum, integralOrderedBoundary_single, map_sum, map_sum]
          apply Finset.sum_congr rfl
          intro i _
          simp only [map_zsmul]
          have hTi : T n (ev (integralSingularGenerator (s.comp (integralSimplexFace n i)))) =
              R n (s.comp (integralSimplexFace n i)) := by
            change T n
              (integralSingularGenerator (s.comp (integralSimplexFace n i)) (ULift.up 1)) = _
            exact (hT n _ (ULift.up 1)).trans (one_zsmul _)
          exact congrArg (fun c : (integralChains X).X (n + 1) =>
            ((-1 : Int) ^ i.val) • c) (hTi.trans (hface n s i))
        have hpr := congrArg (integralTupleRealization (n + 1) (n + 1) s)
          (integralOrderedPrism_boundary (integralSimplexBarycenter (n + 1))
            (n + 1) (Finsupp.single (integralSimplexVertices (n + 1)) 1))
        rw [map_add, map_sub, integralTupleRealization_single, one_smul,
          integralSimplexAffine_vertices, ContinuousMap.comp_id] at hpr
        rw [dNext_eq P (show (ComplexShape.down Nat).Rel (n + 1) n from rfl),
          prevD_eq P (show (ComplexShape.down Nat).Rel (n + 2) (n + 1) from rfl)]
        simp only [P, dif_pos rfl, eqToHom_refl, Category.comp_id]
        change integralSingularGenerator s (ULift.up 1) =
          T n ((integralChains X).d (n + 1) n (integralSingularGenerator s (ULift.up 1))) +
            (integralChains X).d (n + 2) (n + 1)
              (T (n + 1) (integralSingularGenerator s (ULift.up 1))) +
            (integralBarycentricSubdivision X).f (n + 1)
              (integralSingularGenerator s (ULift.up 1))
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
    change (CategoryStruct.comp (integralSingularGenerator s ) ( 𝟙 ((integralChains X).X n))) =
      (CategoryStruct.comp (integralSingularGenerator s ) (
        (dNext n P + prevD n P + (integralBarycentricSubdivision X).f n)))
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    have ha : a = a.down • (ULift.up 1 : ULift.{u} Int) := by
      apply ULift.ext
      simp
    change integralSingularGenerator s a =
      (dNext n P + prevD n P + (integralBarycentricSubdivision X).f n)
        (integralSingularGenerator s a)
    rw [ha]
    simp only [map_zsmul]
    exact congrArg (fun c : (integralChains X).X n => a.down • c) (hunit n s)

def integralSubdivisionIterate (X : Type u) [TopologicalSpace X] (k : Nat) :
    integralChains X ⟶ integralChains X :=
  let S : CategoryTheory.End (integralChains X) :=
    CategoryTheory.End.of (integralBarycentricSubdivision X)
  CategoryTheory.End.asHom (S ^ k)

def integralIteratedSubdivisionPrism (X : Type u) [TopologicalSpace X]
    (k : Nat) : Homotopy (𝟙 (integralChains X)) (integralSubdivisionIterate X k) := by
  classical
  let S : CategoryTheory.End (integralChains X) :=
    CategoryTheory.End.of (integralBarycentricSubdivision X)
  let T := integralSubdivisionPrism X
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
  have hc (r i : Nat) : 𝟙 ((integralChains X).X i) =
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
    (c : (integralChains X).X n) (hc : c ∈ integralSmallChains U n) :
    (integralBarycentricSubdivision X).f n c ∈ integralSmallChains U n := by
  have hle : integralSmallChains U n ≤
      (integralSmallChains U n).comap ((integralBarycentricSubdivision X).f n).hom := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s, rfl⟩
    change (integralBarycentricSubdivision X).f n
      (integralSingularGenerator s.val (ULift.up 1)) ∈ integralSmallChains U n
    have hS : (integralBarycentricSubdivision X).f n
        (integralSingularGenerator s.val (ULift.up 1)) =
      integralTupleRealization n n s.val
        (integralOrderedSubdivision (integralSimplexBarycenter n) (n + 1)
          (Finsupp.single (integralSimplexVertices n) 1)) := by
      let Q (t : C(integralSimplex n, X)) :=
        integralTupleRealization n n t
          (integralOrderedSubdivision (integralSimplexBarycenter n) (n + 1)
            (Finsupp.single (integralSimplexVertices n) 1))
      let : MulAction Int ((integralChains X).X n) :=
        ((integralChains X).X n).isModule.toDistribMulAction.toMulAction
      change (Finsupp.lsum (N := (integralChains X).X n) Int
        (fun t : C(integralSimplex n, X) =>
          (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
            (M := (integralChains X).X n) (Q t)))
        (integralChainCoordinates X n (integralSingularGenerator s.val (ULift.up 1))) = Q s.val
      rw [integralChainCoordinates_generator, Finsupp.lsum_single,
        LinearMap.smulRight_apply]
      exact (int_smul_eq_zsmul ((integralChains X).X n).isModule 1 _).trans (one_zsmul _)
    rw [hS]
    exact integralTupleRealization_small U n n s.val s.property _
  exact hle hc

theorem integralIteratedSubdivisionPrism_small (U : I → Set X) (k i j : Nat)
    (c : (integralChains X).X i) (hc : c ∈ integralSmallChains U i) :
    (integralIteratedSubdivisionPrism X k).hom i j c ∈ integralSmallChains U j := by
  let S : CategoryTheory.End (integralChains X) :=
    CategoryTheory.End.of (integralBarycentricSubdivision X)
  have hpow (r n : Nat) (c : (integralChains X).X n)
      (hc : c ∈ integralSmallChains U n) :
      (CategoryTheory.End.asHom (S ^ r)).f n c ∈ integralSmallChains U n := by
    induction r with
    | zero => simpa using hc
    | succ r ih =>
        rw [pow_succ', CategoryTheory.End.mul_def]
        exact integralSubdivision_small U n _ ih
  have hT (a b : Nat) (c : (integralChains X).X a)
      (hc : c ∈ integralSmallChains U a) :
      (integralSubdivisionPrism X).hom a b c ∈ integralSmallChains U b := by
    by_cases hab : a + 1 = b
    · subst b
      have hle : integralSmallChains U a ≤ (integralSmallChains U (a + 1)).comap
          ((integralSubdivisionPrism X).hom a (a + 1)).hom := by
        apply Submodule.span_le.mpr
        rintro _ ⟨s, rfl⟩
        change (integralSubdivisionPrism X).hom a (a + 1)
          (integralSingularGenerator s.val (ULift.up 1)) ∈ integralSmallChains U (a + 1)
        have hgen : (integralSubdivisionPrism X).hom a (a + 1)
            (integralSingularGenerator s.val (ULift.up 1)) =
          integralTupleRealization a (a + 1) s.val
            (integralOrderedPrism (integralSimplexBarycenter a) (a + 1)
              (Finsupp.single (integralSimplexVertices a) 1)) := by
          let Q (t : C(integralSimplex a, X)) :=
            integralTupleRealization a (a + 1) t
              (integralOrderedPrism (integralSimplexBarycenter a) (a + 1)
                (Finsupp.single (integralSimplexVertices a) 1))
          let : MulAction Int ((integralChains X).X (a + 1)) :=
            ((integralChains X).X (a + 1)).isModule.toDistribMulAction.toMulAction
          simp only [integralSubdivisionPrism, dif_pos rfl, eqToHom_refl]
          change (Finsupp.lsum (N := (integralChains X).X (a + 1)) Int
            (fun t : C(integralSimplex a, X) =>
              (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
                (M := (integralChains X).X (a + 1)) (Q t)))
            (integralChainCoordinates X a (integralSingularGenerator s.val (ULift.up 1))) = Q s.val
          rw [integralChainCoordinates_generator, Finsupp.lsum_single,
            LinearMap.smulRight_apply]
          exact (int_smul_eq_zsmul ((integralChains X).X (a + 1)).isModule 1 _).trans (one_zsmul _)
        rw [hgen]
        exact integralTupleRealization_small U a (a + 1) s.val s.property _
      exact hle hc
    · rw [(integralSubdivisionPrism X).zero a b hab]
      exact (integralSmallChains U b).zero_mem
  change ((∑ r ∈ Finset.range k,
    (CategoryStruct.comp ((CategoryTheory.End.asHom (S ^ r)).f i ) ( (integralSubdivisionPrism X).hom i j))).hom) c ∈ _
  rw [ModuleCat.hom_sum, LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro r _
  exact hT i j _ (hpow r i c hc)

theorem integral_subdivision_eventually_small (U : I → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcover : (⋃ i, U i) = Set.univ)
    (n : Nat) (c : (integralChains X).X n) :
    ∃ k : Nat, (integralSubdivisionIterate X k).f n c ∈ integralSmallChains U n := by
  let S : CategoryTheory.End (integralChains X) :=
    CategoryTheory.End.of (integralBarycentricSubdivision X)
  have hS (m : Nat) (s : C(integralSimplex m, X)) :
      (integralBarycentricSubdivision X).f m (integralSingularGenerator s (ULift.up 1)) =
        integralTupleRealization m m s
          (integralOrderedSubdivision (integralSimplexBarycenter m) (m + 1)
            (Finsupp.single (integralSimplexVertices m) 1)) := by
    let Q (t : C(integralSimplex m, X)) :=
      integralTupleRealization m m t
        (integralOrderedSubdivision (integralSimplexBarycenter m) (m + 1)
          (Finsupp.single (integralSimplexVertices m) 1))
    let : MulAction Int ((integralChains X).X m) :=
      ((integralChains X).X m).isModule.toDistribMulAction.toMulAction
    change (Finsupp.lsum (N := (integralChains X).X m) Int
      (fun t : C(integralSimplex m, X) =>
        (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
          (M := (integralChains X).X m) (Q t)))
      (integralChainCoordinates X m (integralSingularGenerator s (ULift.up 1))) = Q s
    rw [integralChainCoordinates_generator, Finsupp.lsum_single,
      LinearMap.smulRight_apply]
    exact (int_smul_eq_zsmul ((integralChains X).X m).isModule 1 _).trans (one_zsmul _)
  -- This identifies the actual chain-map iterate with the geometric ordered iterate.
  have hreal (d m : Nat) (s : C(integralSimplex d, X))
      (b : integralOrderedChains (integralSimplex d) (m + 1)) :
      (integralBarycentricSubdivision X).f m (integralTupleRealization d m s b) =
        integralTupleRealization d m s
          (integralOrderedSubdivision (integralSimplexBarycenter d) (m + 1) b) := by
    have he : ((integralBarycentricSubdivision X).f m).hom.comp
          (integralTupleRealization d m s) =
        (integralTupleRealization d m s).comp
          (integralOrderedSubdivision (integralSimplexBarycenter d) (m + 1)) := by
      apply Finsupp.lhom_ext'
      intro w
      apply LinearMap.ext_ring
      change (integralBarycentricSubdivision X).f m
          (integralTupleRealization d m s (Finsupp.single w 1)) =
        integralTupleRealization d m s
          (integralOrderedSubdivision (integralSimplexBarycenter d) (m + 1)
            (Finsupp.single w 1))
      have hb (k : Nat) (v : Fin (k + 1) → integralSimplex m) :
          integralSimplexAffine w (integralSimplexBarycenter m k v) =
            integralSimplexBarycenter d k (integralSimplexAffine w ∘ v) :=
        integralSimplexAffine_barycenter w v
      have hvertex : integralSimplexAffine w ∘ integralSimplexVertices m = w := by
        funext i
        exact integralSimplexAffine_vertex w i
      rw [integralTupleRealization_single, one_smul, hS,
        integralTupleRealization_affine,
        integralOrderedSubdivision_map (integralSimplexBarycenter m)
          (integralSimplexBarycenter d) (integralSimplexAffine w) hb,
        integralOrderedMap_single, hvertex]
    exact LinearMap.congr_fun he b
  have hiter (r d m : Nat) (s : C(integralSimplex d, X))
      (b : integralOrderedChains (integralSimplex d) (m + 1)) :
      (CategoryTheory.End.asHom (S ^ r)).f m (integralTupleRealization d m s b) =
        integralTupleRealization d m s
          ((integralOrderedSubdivision (integralSimplexBarycenter d) (m + 1) ^ r) b) := by
    induction r with
    | zero => rfl
    | succ r ih =>
        rw [pow_succ', CategoryTheory.End.mul_def]
        change (integralBarycentricSubdivision X).f m
            ((CategoryTheory.End.asHom (S ^ r)).f m (integralTupleRealization d m s b)) = _
        rw [ih, hreal, pow_succ', Module.End.mul_apply]
  have hpow (r m : Nat) (b : (integralChains X).X m)
      (hb : b ∈ integralSmallChains U m) :
      (CategoryTheory.End.asHom (S ^ r)).f m b ∈ integralSmallChains U m := by
    induction r with
    | zero => simpa using hb
    | succ r ih =>
        rw [pow_succ', CategoryTheory.End.mul_def]
        exact integralSubdivision_small U m _ ih
  have hgen (s : C(integralSimplex n, X)) :
      ∃ r : Nat, (CategoryTheory.End.asHom (S ^ r)).f n
        (integralSingularGenerator s (ULift.up 1)) ∈ integralSmallChains U n := by
    cases n with
    | zero =>
        have hx : s (integralSimplexVertices 0 0) ∈ ⋃ i, U i := by
          rw [hcover]
          exact Set.mem_univ _
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
        have hs : IntegralSmallSimplex U s := by
          refine ⟨i, ?_⟩
          rintro _ ⟨z, rfl⟩
          simpa only [Subsingleton.elim z (integralSimplexVertices 0 0)] using hi
        refine ⟨0, ?_⟩
        change integralSingularGenerator s (ULift.up 1) ∈ integralSmallChains U 0
        exact Submodule.subset_span ⟨⟨s, hs⟩, rfl⟩
    | succ m =>
        let V : I → Set (integralSimplex (m + 1)) := fun i => s ⁻¹' U i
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
        let b := (integralOrderedSubdivision (integralSimplexBarycenter (m + 1))
          (m + 2) ^ r) (Finsupp.single (integralSimplexVertices (m + 1)) 1)
        have hvertices (i j : Fin (m + 2)) :
            dist (integralSimplexVertices (m + 1) i)
              (integralSimplexVertices (m + 1) j) ≤ 1 := by
          exact (Metric.dist_le_diam_of_mem
            (isCompact_stdSimplex Real (Fin (m + 2))).isBounded
            (integralSimplexVertices (m + 1) i).property
            (integralSimplexVertices (m + 1) j).property).trans diam_stdSimplex_le
        have hsmall (w : Fin (m + 2) → integralSimplex (m + 1)) (hw : w ∈ b.support) :
            IntegralSmallSimplex U (s.comp (integralSimplexAffine w)) := by
          have hmesh : ∀ i j, dist (w i) (w j) ≤ q ^ r := by
            simpa only [q, mul_one] using
              integralSimplexSubdivision_iterate_mesh r (integralSimplexVertices (m + 1))
                1 zero_le_one hvertices w hw
          obtain ⟨i, hi⟩ := hball (w 0) (Set.mem_univ _)
          refine ⟨i, ?_⟩
          rintro _ ⟨z, rfl⟩
          apply hi
          change dist (integralSimplexAffine w z) (w 0) < δ
          have hd := integralSimplexAffine_dist_le w (q ^ r) (pow_nonneg hq0 r)
            hmesh z (integralSimplexVertices (m + 1) 0)
          rw [integralSimplexAffine_vertex] at hd
          exact hd.trans_lt hr
        have hbase : integralTupleRealization (m + 1) (m + 1) s
            (Finsupp.single (integralSimplexVertices (m + 1)) 1) =
              integralSingularGenerator s (ULift.up 1) := by
          rw [integralTupleRealization_single, one_smul,
            integralSimplexAffine_vertices, ContinuousMap.comp_id]
        refine ⟨r, ?_⟩
        rw [← hbase, hiter]
        change integralTupleRealization (m + 1) (m + 1) s b ∈ integralSmallChains U (m + 1)
        rw [← Finsupp.sum_single b]
        change integralTupleRealization (m + 1) (m + 1) s
          (∑ w ∈ b.support, Finsupp.single w (b w)) ∈ integralSmallChains U (m + 1)
        rw [map_sum]
        apply Submodule.sum_mem
        intro w hw
        rw [integralTupleRealization_single]
        apply (integralSmallChains U (m + 1)).toAddSubgroup.zsmul_mem
        exact Submodule.subset_span ⟨⟨_, hsmall w hw⟩, rfl⟩
  choose count hcount using hgen
  let k := (integralChainCoordinates X n c).support.sup count
  refine ⟨k, ?_⟩
  change (CategoryTheory.End.asHom (S ^ k)).f n c ∈ integralSmallChains U n
  rw [integral_chain_finite_representation n c, map_sum]
  apply Submodule.sum_mem
  intro s hs
  let a := integralChainCoordinates X n c s
  have ha : a = a.down • (ULift.up 1 : ULift.{u} Int) := by
    apply ULift.ext
    simp
  change (CategoryTheory.End.asHom (S ^ k)).f n (integralSingularGenerator s a) ∈ _
  rw [ha]
  simp only [map_zsmul]
  apply (integralSmallChains U n).toAddSubgroup.zsmul_mem
  have hle : count s ≤ k := Finset.le_sup hs
  have hk : k = (k - count s) + count s := (Nat.sub_add_cancel hle).symm
  rw [hk, pow_add, CategoryTheory.End.mul_def]
  exact hpow (k - count s) n _ (hcount s)

end Poincare.Topology

end FzIntegralSubdivision

noncomputable section FzIntegralSmallHomology

/-!
# Small chains compute integral singular homology

The proof works with elements of the actual cycle and homology modules.
Subdivision provides small representatives, and the subdivision prism turns
an ambient bounding chain into a small bounding chain. This includes degree zero.
-/


open CategoryTheory Limits

universe u v

namespace Poincare.Topology

theorem integralHomologyπ_eq_zero_iff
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

theorem integralSmall_boundary
    {X : Type u} [TopologicalSpace X] {I : Type v}
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = Set.univ) (n : Nat)
    (c : (integralChains X).X n)
    (hc : (integralChains X).d n (n - 1) c = 0)
    (hsmall : c ∈ integralSmallChains U n)
    (b : (integralChains X).X (n + 1))
    (hb : (integralChains X).d (n + 1) n b = c) :
    ∃ b' : (integralChains X).X (n + 1),
      b' ∈ integralSmallChains U (n + 1) ∧
      (integralChains X).d (n + 1) n b' = c := by
  obtain ⟨k, hk⟩ := integral_subdivision_eventually_small U hU hcover (n + 1) b
  let K := integralChains X
  let S := integralSubdivisionIterate X k
  let H := integralIteratedSubdivisionPrism X k
  refine ⟨S.f (n + 1) b + H.hom n (n + 1) c,
    (integralSmallChains U (n + 1)).add_mem hk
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
    IsIso (HomologicalComplex.homologyMap (integralSmallChainInclusion U) n) := by
  let K := integralChains X
  let L := integralSmallChainComplex U
  let f := integralSmallChainInclusion U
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
    let S := integralSubdivisionIterate X k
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
        (integralIteratedSubdivisionPrism X k).homologyMap_eq n |>.symm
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
    QuasiIso (integralSmallChainInclusion U) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact integralSmallChainInclusion_homology_isIso U hU hcover n

end Poincare.Topology

end FzIntegralSmallHomology

noncomputable section FzIntegralSmallRelativeChains

/-!
# Small relative integral chains

The small chains of a pair are the cokernel of the restricted-cover subspace
inclusion. The canonical map to relative singular chains is a quasi-isomorphism.
-/


open CategoryTheory Limits

universe u v

namespace Poincare.Topology

variable {X : Type u} [TopologicalSpace X] {I : Type v}

theorem integralSubspaceChains_small (U : I → Set X) (A : Set X)
    (n : Nat) (c : (integralChains A).X n)
    (hc : c ∈ integralSmallChains (fun i => (Subtype.val : A → X) ⁻¹' U i) n) :
    (integralSubspaceChains A).f n c ∈ integralSmallChains U n := by
  let V : I → Set A := fun i => (Subtype.val : A → X) ⁻¹' U i
  have hle : integralSmallChains V n ≤
      (integralSmallChains U n).comap ((integralSubspaceChains A).f n).hom := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s, rfl⟩
    let v : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
    have he := congrArg (fun q => q (ULift.up 1)) (integralSingularGenerator_map s.val v)
    change (integralSubspaceChains A).f n (integralSingularGenerator s.val (ULift.up 1)) =
      integralSingularGenerator (v.comp s.val) (ULift.up 1) at he
    change (integralSubspaceChains A).f n (integralSingularGenerator s.val (ULift.up 1))
      ∈ integralSmallChains U n
    rw [he]
    apply Submodule.subset_span
    refine ⟨⟨v.comp s.val, ?_⟩, rfl⟩
    obtain ⟨i, hi⟩ := s.property
    refine ⟨i, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact hi ⟨z, rfl⟩
  exact hle hc

/-- The subspace-chain inclusion restricted to small chains. -/
def integralSmallSubspaceChains (U : I → Set X) (A : Set X) :
    integralSmallChainComplex (fun i => (Subtype.val : A → X) ⁻¹' U i) ⟶
      integralSmallChainComplex U where
  f n := by
    let V : I → Set A := fun i => (Subtype.val : A → X) ⁻¹' U i
    letI : Module Int (integralSmallChains V n) := (integralSmallChains V n).module
    letI : Module Int (integralSmallChains U n) := (integralSmallChains U n).module
    exact ModuleCat.ofHom (LinearMap.codRestrict (integralSmallChains U n)
      (((integralSubspaceChains A).f n).hom.domRestrict (integralSmallChains V n))
      (fun c => integralSubspaceChains_small U A n c.val c.property))
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    apply Subtype.ext
    exact congrArg (fun q => q c.val) ((integralSubspaceChains A).comm i j)

theorem integralSmallSubspaceChains_inclusion (U : I → Set X) (A : Set X) :
    (CategoryStruct.comp (integralSmallSubspaceChains U A ) ( integralSmallChainInclusion U)) =
      (CategoryStruct.comp (integralSmallChainInclusion (fun i => (Subtype.val : A → X) ⁻¹' U i) ) (
        integralSubspaceChains A)) := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  rfl

theorem integralSmallSubspaceChains_mono (U : I → Set X) (A : Set X) :
    Mono (integralSmallSubspaceChains U A) := by
  let : Mono (integralSubspaceChains A) := integralSubspaceChains_mono A
  apply HomologicalComplex.mono_of_mono_f
  intro n
  apply (ModuleCat.mono_iff_injective _).mpr
  intro a b h
  apply Subtype.ext
  apply (ModuleCat.mono_iff_injective ((integralSubspaceChains A).f n)).mp inferInstance
  exact congrArg Subtype.val h

/-- The actual cokernel complex of small chains of the subspace. -/
abbrev integralSmallRelativeChains (U : I → Set X) (A : Set X) :
    ChainComplex (ModuleCat.{u} Int) Nat :=
  cokernel (integralSmallSubspaceChains U A)

abbrev integralSmallRelativeProjection (U : I → Set X) (A : Set X) :
    integralSmallChainComplex U ⟶ integralSmallRelativeChains U A :=
  cokernel.π (integralSmallSubspaceChains U A)

/-- The canonical relative comparison induced by the two small-chain inclusions. -/
def integralSmallRelativeComparison (U : I → Set X) (A : Set X) :
    integralSmallRelativeChains U A ⟶ integralRelativeChains A :=
  cokernel.map (integralSmallSubspaceChains U A) (integralSubspaceChains A)
    (integralSmallChainInclusion (fun i => (Subtype.val : A → X) ⁻¹' U i))
    (integralSmallChainInclusion U) (integralSmallSubspaceChains_inclusion U A)

theorem integralSmallRelativeComparison_projection (U : I → Set X) (A : Set X) :
    (CategoryStruct.comp (integralSmallRelativeProjection U A ) ( integralSmallRelativeComparison U A)) =
      (CategoryStruct.comp (integralSmallChainInclusion U ) ( integralRelativeProjection A)) :=
  cokernel.π_desc _ _ _

/-- Small relative chains compute relative integral homology for every open cover. -/
theorem integralSmallRelativeComparison_quasiIso
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = Set.univ) (A : Set X) :
    QuasiIso (integralSmallRelativeComparison U A) := by
  let V : I → Set A := fun i => (Subtype.val : A → X) ⁻¹' U i
  have hV : ∀ i, IsOpen (V i) := fun i => (hU i).preimage continuous_subtype_val
  have hcoverV : (⋃ i, V i) = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro a
    have ha : a.val ∈ ⋃ i, U i := by rw [hcover]; exact Set.mem_univ _
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  let S := ShortComplex.cokernelSequence (integralSmallSubspaceChains U A)
  have hS : S.ShortExact :=
    { exact := ShortComplex.cokernelSequence_exact _
      mono_f := integralSmallSubspaceChains_mono U A }
  let φ : S ⟶ integralPairSequence A :=
    { τ₁ := integralSmallChainInclusion V
      τ₂ := integralSmallChainInclusion U
      τ₃ := integralSmallRelativeComparison U A
      comm₁₂ := integralSmallSubspaceChains_inclusion U A
      comm₂₃ := (integralSmallRelativeComparison_projection U A).symm }
  exact HomologicalComplex.HomologySequence.quasiIso_τ₃ φ hS
    (integralPairSequence_shortExact A)
    (integralSmallChainInclusion_quasiIso V hV hcoverV)
    (integralSmallChainInclusion_quasiIso U hU hcover)

theorem integralSmallRelativeComparison_homology_isIso
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = Set.univ) (A : Set X) (n : Nat) :
    IsIso (HomologicalComplex.homologyMap (integralSmallRelativeComparison U A) n) := by
  let := integralSmallRelativeComparison_quasiIso U hU hcover A
  infer_instance

end Poincare.Topology

end FzIntegralSmallRelativeChains

noncomputable section FzIntegralExcision

/-!
# Integral singular excision for an open cover

The map of pairs `(B, A intersect B) -> (X, A)` induces an isomorphism when
the two open subspaces cover `X`. The proof identifies its small-chain factor
as a degreewise cokernel isomorphism using singular-simplex support.
-/


open CategoryTheory Limits

universe u

namespace Poincare.Topology

theorem integralCokernelMap_isIso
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
      (integralRelativeMap (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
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
  let jA := integralSmallChainInclusion UA
  let jB := integralSmallChainInclusion UB
  let j := integralSmallChainInclusion U
  let : IsIso jA := integralSmallChainInclusion_isIso_of_univ UA true hUA
  let : IsIso jB := integralSmallChainInclusion_isIso_of_univ UB false hUB
  let f := integralSubspaceChains AB
  let g := integralSmallSubspaceChains U A
  let q := (CategoryStruct.comp (inv jB ) ( integralSmallSubspaceChains U B))
  let a : C(AB, A) := ⟨fun x => ⟨x.val.val, x.property⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  let t := integralChainsFunctor.map (TopCat.ofHom a)
  let p := (CategoryStruct.comp (t ) ( inv jA))
  have hg : (CategoryStruct.comp (g ) ( j)) = (CategoryStruct.comp (jA ) ( integralSubspaceChains A)) :=
    integralSmallSubspaceChains_inclusion U A
  have hq : (CategoryStruct.comp (q ) ( j)) = integralSubspaceChains B := by
    dsimp only [q]
    rw [Category.assoc, integralSmallSubspaceChains_inclusion U B,
      ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
  have ht : (CategoryStruct.comp (f ) ( integralSubspaceChains B)) = (CategoryStruct.comp (t ) ( integralSubspaceChains A)) := by
    change (CategoryStruct.comp (integralChainsFunctor.map _ ) ( integralChainsFunctor.map _)) =
      (CategoryStruct.comp (integralChainsFunctor.map _ ) ( integralChainsFunctor.map _))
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
  have hqval (m : Nat) (b : (integralChains B).X m) :
      j.f m (q.f m b) = (integralSubspaceChains B).f m b :=
    congrArg (fun k => k.f m b) hq
  have hgval (m : Nat) (a' : (integralSmallChainComplex UA).X m) :
      j.f m (g.f m a') = (integralSubspaceChains A).f m (jA.f m a') :=
    congrArg (fun k => k.f m a') hg
  have hspan (m : Nat) (d : (integralSmallChainComplex U).X m) :
      ∃ (b : (integralChains B).X m) (c : (integralSmallChainComplex UA).X m),
        q.f m b + g.f m c = d := by
    have hd : d.val ∈ LinearMap.range ((integralSubspaceChains A).f m).hom ⊔
        LinearMap.range ((integralSubspaceChains B).f m).hom := by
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
  have hinter (m : Nat) (b : (integralChains B).X m)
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
  let c := integralSmallRelativeComparison U A
  have hr : (CategoryStruct.comp (integralRelativeProjection AB ) ( r)) = (CategoryStruct.comp (q ) ( integralSmallRelativeProjection U A)) :=
    cokernel.π_desc _ _ _
  have hfactor : (CategoryStruct.comp (r ) ( c)) = integralRelativeMap
      (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
      (A := AB) (B := A) (fun _ hb => hb) := by
    apply (cancel_epi (integralRelativeProjection AB)).mp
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

end FzIntegralExcision

noncomputable section FzIntegralCoverHomology

/-!
# Integral homology of a cover by two contractible subspaces

Excision and the homology sequence give the positive-degree suspension
isomorphism. In degree one the result is the actual kernel of the inclusion
on degree-zero homology, so disconnected overlaps remain visible.
-/


open CategoryTheory Limits

universe u

namespace Poincare.Topology

variable {X : Type u} [TopologicalSpace X]

theorem integralSubspaceChains_homology_mono_of_contractible
    (A : Set X) [ContractibleSpace A] (n : Nat) :
    Mono (HomologicalComplex.homologyMap (integralSubspaceChains A) n) := by
  obtain ⟨a, ⟨H⟩⟩ := id_nullhomotopic A
  let i : TopCat.of A ⟶ TopCat.of X :=
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let q : TopCat.of X ⟶ TopCat.of A := TopCat.ofHom (ContinuousMap.const X a)
  let HT : TopCat.Homotopy (𝟙 (TopCat.of A)) ((CategoryStruct.comp (i ) ( q))) := H
  have he := HT.congr_homologyMap_singularChainComplexFunctor integralCoefficient n
  change HomologicalComplex.homologyMap (integralChainsFunctor.map (𝟙 _)) n =
    HomologicalComplex.homologyMap (integralChainsFunctor.map ((CategoryStruct.comp (i ) ( q)))) n at he
  rw [CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id,
    CategoryTheory.Functor.map_comp, HomologicalComplex.homologyMap_comp] at he
  exact mono_of_mono_fac he.symm

/-- Collapsing a contractible subspace preserves all positive integral homology. -/
theorem integralToRelativeHomology_isIso_of_contractible
    (A : Set X) [ContractibleSpace A] (n : Nat) :
    IsIso (integralToRelativeHomology A (n + 1)) := by
  let S := integralPairSequence_shortExact A
  have hA := integral_contractible_homology_isZero A (n + 1) (by omega)
  let : Mono (integralToRelativeHomology A (n + 1)) :=
    (S.homology_exact₂ (n + 1)).mono_g (hA.eq_of_src _ _)
  let : Mono (HomologicalComplex.homologyMap (integralSubspaceChains A) n) :=
    integralSubspaceChains_homology_mono_of_contractible A n
  have hδ : S.δ (n + 1) n rfl = 0 := by
    apply (cancel_mono (HomologicalComplex.homologyMap (integralSubspaceChains A) n)).mp
    exact (S.δ_comp (n + 1) n rfl).trans zero_comp.symm
  let : Epi (integralToRelativeHomology A (n + 1)) :=
    (S.homology_exact₃ (n + 1) n rfl).epi_f hδ
  exact isIso_of_mono_of_epi _

/-- The degree shift associated to an open cover by two contractible subspaces. -/
def integralContractibleCoverHomologyIso
    (A B : Set X) [ContractibleSpace A] [ContractibleSpace B]
    (hA : IsOpen A) (hB : IsOpen B) (hcover : A ∪ B = Set.univ) (n : Nat) :
    integralHomology X (n + 2) ≅
      integralHomology ((Subtype.val : B → X) ⁻¹' A) (n + 1) := by
  let AB : Set B := (Subtype.val : B → X) ⁻¹' A
  let e := integralRelativeMap (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
    (A := AB) (B := A) (fun _ hb => hb)
  let : IsIso (integralToRelativeHomology A (n + 2)) :=
    integralToRelativeHomology_isIso_of_contractible A (n + 1)
  let : IsIso (HomologicalComplex.homologyMap e (n + 2)) :=
    integral_open_cover_excision A B hA hB hcover (n + 2)
  exact asIso (integralToRelativeHomology A (n + 2)) ≪≫
    (asIso (HomologicalComplex.homologyMap e (n + 2))).symm ≪≫
    (integralPairSequence_shortExact AB).δIso (n + 2) (n + 1) rfl
      (integral_contractible_homology_isZero B (n + 2) (by omega))
      (integral_contractible_homology_isZero B (n + 1) (by omega))

/-- The degree-one group of a contractible cover is the kernel of the
overlap inclusion on degree-zero integral homology. -/
def integralContractibleCoverHomologyOneIso
    (A B : Set X) [ContractibleSpace A] [ContractibleSpace B]
    (hA : IsOpen A) (hB : IsOpen B) (hcover : A ∪ B = Set.univ) :
    integralHomology X 1 ≅ kernel (HomologicalComplex.homologyMap
      (integralSubspaceChains ((Subtype.val : B → X) ⁻¹' A)) 0) := by
  let AB : Set B := (Subtype.val : B → X) ⁻¹' A
  let e := integralRelativeMap (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
    (A := AB) (B := A) (fun _ hb => hb)
  let : IsIso (integralToRelativeHomology A 1) :=
    integralToRelativeHomology_isIso_of_contractible A 0
  let : IsIso (HomologicalComplex.homologyMap e 1) :=
    integral_open_cover_excision A B hA hB hcover 1
  let S := integralPairSequence_shortExact AB
  let : Mono (S.δ 1 0 rfl) :=
    S.mono_δ 1 0 rfl (integral_contractible_homology_isZero B 1 (by omega))
  exact asIso (integralToRelativeHomology A 1) ≪≫
    (asIso (HomologicalComplex.homologyMap e 1)).symm ≪≫
    (S.homology_exact₁ 1 0 rfl).fIsKernel.conePointUniqueUpToIso (limit.isLimit _)

end Poincare.Topology

end FzIntegralCoverHomology

noncomputable section FzIntegralHomologyEquiv

/-!
# Integral homology of homotopy equivalent spaces

The isomorphism consists of the actual maps on homology induced by the
two continuous maps of the equivalence.
-/


open CategoryTheory
open scoped ContinuousMap

universe u

namespace Poincare.Topology

def integralHomologyIsoOfHomotopyEquiv
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₕ Y) (n : Nat) : integralHomology X n ≅ integralHomology Y n where
  hom := HomologicalComplex.homologyMap
    (integralChainsFunctor.map (TopCat.ofHom h.toFun)) n
  inv := HomologicalComplex.homologyMap
    (integralChainsFunctor.map (TopCat.ofHom h.invFun)) n
  hom_inv_id := by
    rw [← HomologicalComplex.homologyMap_comp, ← CategoryTheory.Functor.map_comp]
    let H : TopCat.Homotopy ((CategoryStruct.comp (TopCat.ofHom h.toFun ) ( TopCat.ofHom h.invFun)))
        (𝟙 (TopCat.of X)) := Classical.choice h.left_inv
    simpa only [CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id] using
      H.congr_homologyMap_singularChainComplexFunctor integralCoefficient n
  inv_hom_id := by
    rw [← HomologicalComplex.homologyMap_comp, ← CategoryTheory.Functor.map_comp]
    let H : TopCat.Homotopy ((CategoryStruct.comp (TopCat.ofHom h.invFun ) ( TopCat.ofHom h.toFun)))
        (𝟙 (TopCat.of Y)) := Classical.choice h.right_inv
    simpa only [CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id] using
      H.congr_homologyMap_singularChainComplexFunctor integralCoefficient n

end Poincare.Topology

end FzIntegralHomologyEquiv

noncomputable section FzSphereOpenCover

/-!
# Contractible open covers of spheres

The two complements of antipodal points are Euclidean charts. Their
intersection retracts radially onto the sphere of one lower dimension.
-/


open Set Metric
open scoped Topology ContinuousMap unitInterval

universe u

namespace Poincare.Topology

/-- Radial normalization gives an equivalence with punctured space. -/
def puncturedSpaceSphereHomotopyEquiv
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
theorem exists_sphere_puncture_homeomorph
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
theorem exists_sphere_contractible_open_cover (n : Nat) :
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
  obtain ⟨hA, hz⟩ := exists_sphere_puncture_homeomorph (n + 1) p
  obtain ⟨hB, _⟩ := exists_sphere_puncture_homeomorph (n + 1) (-p)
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
    (puncturedSpaceSphereHomotopyEquiv (EuclideanSpace Real (Fin (n + 1))))⟩

end Poincare.Topology

end FzSphereOpenCover

noncomputable section FzIntegralSphereHomology

/-!
# Integral sphere homology by contractible open covers

The cover and intersection equivalence are constructed from stereographic
charts, and the homology isomorphism comes from canonical excision.
-/


open CategoryTheory Metric
open scoped ContinuousMap Topology

universe u

namespace Poincare.Topology

def intersectionPreimageHomeomorph
    {X : Type u} [TopologicalSpace X] (A B : Set X) :
    ↥(A ∩ B) ≃ₜ ((Subtype.val : B → X) ⁻¹' A) where
  toFun x := ⟨⟨x.val, x.property.2⟩, x.property.1⟩
  invFun x := ⟨x.val.val, x.property, x.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The actual top-degree recurrence for spheres of dimension at least two. -/
def integralSphereHomologySuccIso (n : Nat) :
    integralHomology (sphere (0 : EuclideanSpace Real (Fin (n + 3))) 1) (n + 2) ≅
      integralHomology (sphere (0 : EuclideanSpace Real (Fin (n + 2))) 1) (n + 1) := by
  apply Classical.choice
  obtain ⟨A, B, hA, hB, hcover, hAc, hBc, ⟨hAB⟩⟩ :=
    exists_sphere_contractible_open_cover (n + 1)
  let : ContractibleSpace A := hAc
  let : ContractibleSpace B := hBc
  exact ⟨integralContractibleCoverHomologyIso A B hA hB hcover n ≪≫
    integralHomologyIsoOfHomotopyEquiv
      (((intersectionPreimageHomeomorph A B).symm.toHomotopyEquiv).trans hAB) (n + 1)⟩

end Poincare.Topology

end FzIntegralSphereHomology

noncomputable section FzIntegralSphereBase

/-!
# The first integral sphere homology groups

The contractible two-chart cover of the circle reduces its degree-one group
to the reduced degree-zero group of the zero-sphere. The higher displayed
groups then follow by the closed sphere recurrence.
-/


open CategoryTheory Limits Metric
open scoped ContinuousMap Topology

universe u

namespace Poincare.Topology

def integralSphereH1Iso :
    integralHomology (sphere (0 : EuclideanSpace Real (Fin 2)) 1) 1 ≅
      integralCoefficient := by
  apply Classical.choice
  obtain ⟨A, B, hA, hB, hcover, hAc, hBc, ⟨hAB⟩⟩ :=
    exists_sphere_contractible_open_cover 0
  let : ContractibleSpace A := hAc
  let : ContractibleSpace B := hBc
  let AB : Set B := (Subtype.val : B → sphere (0 : EuclideanSpace Real (Fin 2)) 1) ⁻¹' A
  let eCover := integralContractibleCoverHomologyOneIso A B hA hB hcover
  let eInter : AB ≃ₕ sphere (0 : EuclideanSpace Real (Fin 1)) 1 :=
    ((intersectionPreimageHomeomorph A B).symm.toHomotopyEquiv).trans hAB
  let eH0 := integralHomologyIsoOfHomotopyEquiv eInter 0
  let iAB : C(AB, B) :=
    ⟨Subtype.val, continuous_subtype_val⟩
  let eKernelB := integralHomologyZeroMapKernelIso iAB
  let eKernelS :
      kernel (integralHomologyZeroAugmentation AB) ≅
        kernel (integralHomologyZeroAugmentation
          (sphere (0 : EuclideanSpace Real (Fin 1)) 1)) := by
    apply kernel.mapIso (integralHomologyZeroAugmentation AB)
      (integralHomologyZeroAugmentation
      (sphere (0 : EuclideanSpace Real (Fin 1)) 1)) eH0 (Iso.refl _)
    change (CategoryStruct.comp (integralHomologyZeroAugmentation AB ) ( 𝟙 _)) = _
    rw [Category.comp_id]
    exact (integralHomologyZeroAugmentation_natural eInter.toFun).symm
  exact ⟨eCover ≪≫ eKernelB ≪≫ eKernelS ≪≫
    integralZeroSphereAugmentationKernelIso⟩

end Poincare.Topology

end FzIntegralSphereBase

noncomputable section CoeffBridge

open CategoryTheory Limits AlgebraicTopology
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

end CoeffBridge

open AlgebraicTopology CategoryTheory Limits
open Poincare.Topology IntegralComparison
noncomputable section
namespace SphereTop
def sphereIso (k : ℕ) :
    integralHomology (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k+2))) 1) (k+1) ≅ integralCoefficient := by
  induction k with
  | zero => exact integralSphereH1Iso
  | succ k ih => exact integralSphereHomologySuccIso k ≪≫ ih
end SphereTop
end

section SphereHomologyFull

open CategoryTheory Limits Metric Poincare.Topology
open scoped ContinuousMap Topology

noncomputable def integralSphereHomologyShiftIso (m j : ℕ) :
    integralHomology (sphere (0 : EuclideanSpace ℝ (Fin (m + 3))) 1) (j + 2) ≅
      integralHomology (sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1) (j + 1) := by
  apply Classical.choice
  obtain ⟨A, B, hA, hB, hcover, hAc, hBc, ⟨hAB⟩⟩ :=
    exists_sphere_contractible_open_cover (m + 1)
  let : ContractibleSpace A := hAc
  let : ContractibleSpace B := hBc
  exact ⟨integralContractibleCoverHomologyIso A B hA hB hcover j ≪≫
    integralHomologyIsoOfHomotopyEquiv
      (((intersectionPreimageHomeomorph A B).symm.toHomotopyEquiv).trans hAB) (j + 1)⟩

theorem integralSphereH1_isZero (m : ℕ) :
    IsZero (integralHomology (sphere (0 : EuclideanSpace ℝ (Fin (m + 3))) 1) 1) := by
  obtain ⟨A, B, hA, hB, hcover, hAc, hBc, ⟨hAB⟩⟩ :=
    exists_sphere_contractible_open_cover (m + 1)
  let : ContractibleSpace A := hAc
  let : ContractibleSpace B := hBc
  let AB : Set B := (Subtype.val : B → sphere (0 : EuclideanSpace ℝ (Fin (m + 3))) 1) ⁻¹' A
  let eCover := integralContractibleCoverHomologyOneIso A B hA hB hcover
  let eInter : AB ≃ₕ sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1 :=
    ((intersectionPreimageHomeomorph A B).symm.toHomotopyEquiv).trans hAB
  let eH0 := integralHomologyIsoOfHomotopyEquiv eInter 0
  let iAB : C(AB, B) := ⟨Subtype.val, continuous_subtype_val⟩
  let eKernelB := integralHomologyZeroMapKernelIso iAB
  let eKernelS :
      kernel (integralHomologyZeroAugmentation AB) ≅
        kernel (integralHomologyZeroAugmentation (sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1)) := by
    apply kernel.mapIso (integralHomologyZeroAugmentation AB)
      (integralHomologyZeroAugmentation (sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1)) eH0 (Iso.refl _)
    change (CategoryStruct.comp (integralHomologyZeroAugmentation AB) (𝟙 _)) = _
    rw [Category.comp_id]
    exact (integralHomologyZeroAugmentation_natural eInter.toFun).symm
  have hpc : PathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1) :=
    isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere
      (Module.one_lt_rank_of_one_lt_finrank (by simp)) _ zero_le_one)
  have : IsIso (integralHomologyZeroAugmentation (sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1)) :=
    integralHomologyZeroAugmentation_isIso _
  have hz : IsZero (kernel (integralHomologyZeroAugmentation (sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1))) :=
    IsZero.of_iso (isZero_zero _) (kernel.ofMono _)
  exact hz.of_iso (eCover ≪≫ eKernelB ≪≫ eKernelS)

theorem integralSphereHomology_isZero_of_lt :
    ∀ (k n : ℕ), 0 < k → k < n →
      IsZero (integralHomology (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) k)
  | 0, _, hk, _ => (Nat.lt_irrefl 0 hk).elim
  | 1, n, _, hlt => by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      exact integralSphereH1_isZero m
  | j + 2, n, _, hlt => by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      exact (integralSphereHomology_isZero_of_lt (j + 1) (m + 1) (by omega) (by omega)).of_iso
        (integralSphereHomologyShiftIso m j)

end SphereHomologyFull


section ExcisionStepSection

open CategoryTheory Limits Poincare.Topology
open scoped ContinuousMap

namespace OMA.ExcisionStep

theorem rel_ball_isZero {Y : Type} [TopologicalSpace Y] [ContractibleSpace Y] (AB : Set Y)
    (n' : ℕ) (e : AB ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n' + 1))) 1) (hn : 2 ≤ n')
    (j : ℕ) (hj1 : 1 ≤ j) (hj : j ≤ n') : IsZero (integralRelativeHomology AB j) := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have S := integralPairSequence_shortExact AB
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · have hpc : PathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n' + 1))) 1) :=
      isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere
        (Module.one_lt_rank_of_one_lt_finrank (by simp; omega)) _ zero_le_one)
    have : IsIso (integralHomologyZeroAugmentation
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n' + 1))) 1)) :=
      integralHomologyZeroAugmentation_isIso _
    have hAB : IsIso (integralHomologyZeroAugmentation AB) := by
      rw [← integralHomologyZeroAugmentation_natural e.toFun]
      exact (inferInstance : IsIso (CategoryStruct.comp (integralHomologyIsoOfHomotopyEquiv e 0).hom
        (integralHomologyZeroAugmentation
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n' + 1))) 1))))
    have hm : Mono (HomologicalComplex.homologyMap (integralSubspaceChains AB) 0) := by
      have h := integralHomologyZeroAugmentation_natural
        (⟨Subtype.val, continuous_subtype_val⟩ : C(AB, Y))
      have : Mono (CategoryStruct.comp (HomologicalComplex.homologyMap (integralSubspaceChains AB) 0)
          (integralHomologyZeroAugmentation Y)) := by
        rw [show CategoryStruct.comp (HomologicalComplex.homologyMap (integralSubspaceChains AB) 0)
          (integralHomologyZeroAugmentation Y) = integralHomologyZeroAugmentation AB from h]
        infer_instance
      exact mono_of_mono _ (integralHomologyZeroAugmentation Y)
    have hδ : S.δ 1 0 rfl = 0 := by
      apply (cancel_mono (HomologicalComplex.homologyMap (integralSubspaceChains AB) 0)).mp
      exact (S.δ_comp 1 0 rfl).trans zero_comp.symm
    have hE := (S.homology_exact₃ 1 0 rfl).epi_f hδ
    exact @IsZero.of_epi _ _ _ _ _ _ hE (integral_contractible_homology_isZero Y 1 (by omega))
  · have hz : IsZero (integralHomology AB i) :=
      (integralSphereHomology_isZero_of_lt i n' hi (by omega)).of_iso
        (integralHomologyIsoOfHomotopyEquiv e i)
    exact hz.of_iso (S.δIso (i + 1) i rfl
      (integral_contractible_homology_isZero Y (i + 1) (by omega))
      (integral_contractible_homology_isZero Y i (by omega)))

theorem rel_point_isZero {X : Type} [TopologicalSpace X] (A B : Set X) (hA : IsOpen A)
    (hB : IsOpen B) (hcover : A ∪ B = Set.univ) (hBc : ContractibleSpace B) (n' : ℕ)
    (e : ((Subtype.val : B → X) ⁻¹' A) ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n' + 1))) 1)
    (hn : 2 ≤ n') (j : ℕ) (hj1 : 1 ≤ j) (hj : j ≤ n') : IsZero (integralRelativeHomology A j) := by
  have := integral_open_cover_excision A B hA hB hcover j
  exact (rel_ball_isZero _ n' e hn j hj1 hj).of_iso (asIso (HomologicalComplex.homologyMap
      (integralRelativeMap (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
        (A := (Subtype.val : B → X) ⁻¹' A) (B := A) (fun _ hb => hb)) j)).symm

theorem punctured_iso {X : Type} [TopologicalSpace X] (A : Set X) (k : ℕ)
    (h0 : IsZero (integralRelativeHomology A k))
    (h1 : IsZero (integralRelativeHomology A (k + 1))) :
    IsIso (HomologicalComplex.homologyMap (integralSubspaceChains A) k) := by
  have S := integralPairSequence_shortExact A
  have : Mono (HomologicalComplex.homologyMap (integralSubspaceChains A) k) :=
    (S.homology_exact₁ (k + 1) k rfl).mono_g (h1.eq_of_src _ _)
  have : Epi (HomologicalComplex.homologyMap (integralSubspaceChains A) k) :=
    (S.homology_exact₂ k).epi_f (h0.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

end OMA.ExcisionStep

end ExcisionStepSection


/- Relative homology of Euclidean space modulo the complement of a compact convex set. The
namespace OMA.AboveDim is copied from AboveDim.lean. -/

open CategoryTheory Limits Metric Poincare.Topology
open scoped ContinuousMap

namespace OMA.AboveDim

theorem sphere_isZero_of_gt : ∀ (m k : ℕ), m < k →
    IsZero (integralHomology (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) k)
  | 0, k, h => by
      have : Finite (sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :=
        Finite.of_equiv Bool integralZeroSphereEquivBool.symm
      exact AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
        (ModuleCat.{0} Int) k integralCoefficient
        (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)) (Nat.ne_of_gt h)
  | m + 1, k, h => by
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
      obtain ⟨A, B, hA, hB, hcover, hAc, hBc, ⟨hAB⟩⟩ :=
        exists_sphere_contractible_open_cover m
      have : ContractibleSpace A := hAc
      have : ContractibleSpace B := hBc
      exact (sphere_isZero_of_gt m (j + 1) (by omega)).of_iso
        (integralContractibleCoverHomologyIso A B hA hB hcover j ≪≫
          integralHomologyIsoOfHomotopyEquiv
            (((intersectionPreimageHomeomorph A B).symm.toHomotopyEquiv).trans hAB) (j + 1))

theorem rel_ball_isZero_gt {Y : Type} [TopologicalSpace Y] [ContractibleSpace Y] (AB : Set Y)
    (m : ℕ) (e : AB ≃ₕ sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
    (j : ℕ) (hj : m + 1 < j) : IsZero (integralRelativeHomology AB j) := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have S := integralPairSequence_shortExact AB
  have hz : IsZero (integralHomology AB i) :=
    (sphere_isZero_of_gt m i (by omega)).of_iso (integralHomologyIsoOfHomotopyEquiv e i)
  exact hz.of_iso (S.δIso (i + 1) i rfl
    (integral_contractible_homology_isZero Y (i + 1) (by omega))
    (integral_contractible_homology_isZero Y i (by omega)))

theorem rel_point_isZero_gt (m : ℕ) {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) X] (p : X) (j : ℕ) (hj : m + 1 < j) :
    IsZero (integralRelativeHomology (({p} : Set X)ᶜ) j) := by
  obtain ⟨B, hB, hpB, hBc, ⟨e⟩⟩ := OMA.ChartBall.exists_chart_ball (m + 1) X p
  have hA : IsOpen (({p} : Set X)ᶜ) := isOpen_compl_singleton
  have hcover : (({p} : Set X)ᶜ) ∪ B = Set.univ := by
    ext x
    by_cases hx : x = p
    · subst hx
      simp [hpB]
    · simp [hx]
  have := integral_open_cover_excision (({p} : Set X)ᶜ) B hA hB hcover j
  have : ContractibleSpace B := hBc
  exact (rel_ball_isZero_gt _ m e j hj).of_iso (asIso (HomologicalComplex.homologyMap
    (integralRelativeMap (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
      (A := (Subtype.val : B → X) ⁻¹' (({p} : Set X)ᶜ)) (B := (({p} : Set X)ᶜ))
      (fun _ hb => hb)) j)).symm

end OMA.AboveDim

namespace OMA.ConvexPair

open CategoryTheory Limits Poincare.Topology

theorem star_out {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set E) (hc : Convex ℝ K) (x : E) (hx : x ∈ K) (y : E) (hy : y ∉ K)
    (s : ℝ) (hs : 1 ≤ s) : x + s • (y - x) ∉ K := by
  intro h
  apply hy
  have hs0 : 0 < s := by linarith
  have := hc.add_smul_sub_mem hx h (t := s⁻¹) ⟨by positivity, inv_le_one_of_one_le₀ hs⟩
  convert this using 1
  simp [smul_smul, inv_mul_cancel₀ hs0.ne']

theorem far_out {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set E) (x : E) (R : ℝ) (hR : K ⊆ Metric.ball x R) (y : E) (hy : y ≠ x)
    (s : ℝ) (hs : R / ‖y - x‖ ≤ s) : x + s • (y - x) ∉ K := by
  intro h
  have hd := hR h
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul] at hd
  have hn : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy)
  rw [div_le_iff₀ hn] at hs
  have : R ≤ |s| * ‖y - x‖ := hs.trans (mul_le_mul_of_nonneg_right (le_abs_self s) hn.le)
  rw [Real.norm_eq_abs] at hd
  linarith

theorem compl_convex_homotopyEquiv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set E) (hK : IsCompact K) (hc : Convex ℝ K) (x : E) (hx : x ∈ K) :
    ∃ e : ↥(Kᶜ) ≃ₕ ↥(({x} : Set E)ᶜ), ∀ y : ↥(Kᶜ), (e.toFun y : E) = (y : E) := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball x
  let P : Set E := ({x} : Set E)ᶜ
  have hne (y : P) : (y : E) ≠ x := fun h => y.property (Set.mem_singleton_iff.mpr h)
  have hn (y : P) : ‖(y : E) - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hne y))
  let g : P → ℝ := fun y => max 1 (R / ‖(y : E) - x‖)
  have hg : Continuous g := continuous_const.max
    (continuous_const.div ((continuous_subtype_val.sub continuous_const).norm) hn)
  have hg1 (y : P) : 1 ≤ g y := le_max_left _ _
  have hgR (y : P) : R / ‖(y : E) - x‖ ≤ g y := le_max_right _ _
  let c : unitInterval × P → ℝ := fun z => (z.1 : ℝ) + (1 - (z.1 : ℝ)) * g z.2
  have hcc : Continuous c := (continuous_subtype_val.comp continuous_fst).add
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      (hg.comp continuous_snd))
  have hc1 (z : unitInterval × P) : 1 ≤ c z := by
    have h1 := hg1 z.2
    have h2 := z.1.2.2
    have h3 : 0 ≤ (1 - (z.1 : ℝ)) * (g z.2 - 1) := mul_nonneg (by linarith) (by linarith)
    simp only [c]
    nlinarith
  let F : unitInterval × P → E := fun z => x + c z • ((z.2 : E) - x)
  have hF : Continuous F := continuous_const.add
    (hcc.smul ((continuous_subtype_val.comp continuous_snd).sub continuous_const))
  have hFP (z : unitInterval × P) : F z ∈ P := by
    intro h
    have h' : x + c z • ((z.2 : E) - x) = x := Set.mem_singleton_iff.mp h
    have h0 : c z • ((z.2 : E) - x) = 0 := by simpa using h'
    rcases smul_eq_zero.mp h0 with h1 | h1
    · linarith [hc1 z]
    · exact hne z.2 (sub_eq_zero.mp h1)
  have hFK (z : unitInterval × P) (hz : (z.2 : E) ∉ K) : F z ∉ K :=
    OMA.ConvexPair.star_out K hc x hx _ hz _ (hc1 z)
  have hF0 (y : P) : F (0, y) ∉ K := by
    apply OMA.ConvexPair.far_out K x R hR _ (hne y)
    simpa [c] using hgR y
  have hKP (y : ↥(Kᶜ)) : (y : E) ∈ P := fun h => y.2 (by rw [Set.mem_singleton_iff.mp h]; exact hx)
  let i : C(↥(Kᶜ), P) := ⟨fun y => ⟨y, hKP y⟩, continuous_subtype_val.subtype_mk _⟩
  let r : C(P, ↥(Kᶜ)) := ⟨fun y => ⟨F (0, y), hF0 y⟩,
    (hF.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  let H1 : ContinuousMap.Homotopy (r.comp i) (ContinuousMap.id _) :=
    { toFun := fun z => ⟨F (z.1, i z.2), hFK (z.1, i z.2) z.2.2⟩
      continuous_toFun :=
        (hF.comp (continuous_fst.prodMk (i.continuous.comp continuous_snd))).subtype_mk _
      map_zero_left y := rfl
      map_one_left y := by
        apply Subtype.ext
        change F (1, i y) = y
        simp [F, c, i] }
  let H2 : ContinuousMap.Homotopy (i.comp r) (ContinuousMap.id _) :=
    { toFun := fun z => ⟨F z, hFP z⟩
      continuous_toFun := hF.subtype_mk _
      map_zero_left y := rfl
      map_one_left y := by
        apply Subtype.ext
        change F (1, y) = y
        simp [F, c] }
  exact ⟨⟨i, r, ⟨H1⟩, ⟨H2⟩⟩, fun y => rfl⟩

theorem rel_convex_iso {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set E) (hK : IsCompact K) (hc : Convex ℝ K) (x : E) (hx : x ∈ K) (j : ℕ) :
    IsIso (HomologicalComplex.homologyMap (integralRelativeMap (ContinuousMap.id E)
      (A := Kᶜ) (B := ({x} : Set E)ᶜ) (fun y hy hyx => hy ((Set.mem_singleton_iff.mp hyx : y = x) ▸ hx))) j) := by
  obtain ⟨e, he⟩ := compl_convex_homotopyEquiv K hK hc x hx
  let hf : Set.MapsTo (ContinuousMap.id E) Kᶜ ({x} : Set E)ᶜ := fun y hy hyx => hy ((Set.mem_singleton_iff.mp hyx : y = x) ▸ hx)
  let i : C(↥(Kᶜ), ↥(({x} : Set E)ᶜ)) := ⟨fun a => ⟨ContinuousMap.id E a, hf a.property⟩,
    ((ContinuousMap.id E).continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hei : e.toFun = i := ContinuousMap.ext (fun y => Subtype.ext (he y))
  let φ : integralPairSequence (Kᶜ) ⟶ integralPairSequence (({x} : Set E)ᶜ) :=
    { τ₁ := integralChainsFunctor.map (TopCat.ofHom i)
      τ₂ := integralChainsFunctor.map (TopCat.ofHom (ContinuousMap.id E))
      τ₃ := integralRelativeMap (ContinuousMap.id E) hf
      comm₁₂ := by
        simp only [integralPairSequence, ShortComplex.cokernelSequence, integralSubspaceChains,
          ← Functor.map_comp]
        rfl
      comm₂₃ := (integralRelativeMap_projection (ContinuousMap.id E) hf).symm }
  have q1 : QuasiIso φ.τ₁ := by
    rw [quasiIso_iff]
    intro n
    rw [quasiIsoAt_iff_isIso_homologyMap]
    change IsIso (HomologicalComplex.homologyMap
      (integralChainsFunctor.map (TopCat.ofHom i)) n)
    rw [← hei]
    exact (integralHomologyIsoOfHomotopyEquiv e n).isIso_hom
  have q2 : QuasiIso φ.τ₂ := by
    have h : integralChainsFunctor.map (TopCat.ofHom (ContinuousMap.id E)) = 𝟙 _ := by
      exact CategoryTheory.Functor.map_id _ _
    change QuasiIso (integralChainsFunctor.map (TopCat.ofHom (ContinuousMap.id E)))
    rw [h]
    infer_instance
  have := HomologicalComplex.HomologySequence.quasiIso_τ₃ φ
    (integralPairSequence_shortExact _) (integralPairSequence_shortExact _) q1 q2
  change IsIso (HomologicalComplex.homologyMap φ.τ₃ j)
  infer_instance

theorem rel_convex_isZero_gt (m : ℕ) (K : Set (EuclideanSpace ℝ (Fin (m + 1)))) (hK : IsCompact K)
    (hc : Convex ℝ K) (hne : K.Nonempty) (j : ℕ) (hj : m + 1 < j) :
    IsZero (integralRelativeHomology (Kᶜ) j) := by
  obtain ⟨x, hx⟩ := hne
  have := rel_convex_iso K hK hc x hx j
  exact (OMA.AboveDim.rel_point_isZero_gt m x j hj).of_iso (asIso (HomologicalComplex.homologyMap (integralRelativeMap (ContinuousMap.id _)
      (A := Kᶜ) (B := ({x} : Set _)ᶜ) (fun y hy hyx => hy ((Set.mem_singleton_iff.mp hyx : y = x) ▸ hx))) j))

end OMA.ConvexPair

/-
Compact approximation of relative singular homology classes modulo the complement of a compact set.
-/

open CategoryTheory Limits Poincare.Topology

namespace OMA.CompactApprox

theorem exists_finite_closedBall_cover {E : Type} [PseudoMetricSpace E] (K C : Set E)
    (hK : IsCompact K) (hC : IsClosed C) (hKC : Disjoint K C) :
    ∃ F : Finset (E × ℝ), K ⊆ ⋃ c ∈ F, Metric.closedBall c.1 c.2 ∧
      Disjoint (⋃ c ∈ F, Metric.closedBall c.1 c.2) C ∧ ∀ c ∈ F, c.1 ∈ K ∧ 0 < c.2 := by
  classical
  have hr : ∀ x ∈ K, ∃ r : ℝ, 0 < r ∧ Metric.closedBall x r ⊆ Cᶜ := by
    intro x hx
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hC.isOpen_compl x
      (Set.disjoint_left.mp hKC hx)
    exact ⟨ε / 2, half_pos hε,
      (Metric.closedBall_subset_ball (half_lt_self hε)).trans hb⟩
  choose r hr0 hrC using fun x : K => hr x.1 x.2
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : K => Metric.ball x.1 (r x))
    (fun _ => Metric.isOpen_ball) (by
      intro x hx
      exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hr0 _)⟩)
  refine ⟨t.image (fun i => (i.1, r i)), ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp (ht hx)
    exact Set.mem_iUnion₂.mpr ⟨(i.1, r i), Finset.mem_image_of_mem _ hi,
      Metric.ball_subset_closedBall hxi⟩
  · rw [Set.disjoint_left]
    intro y hy
    obtain ⟨c, hc, hyc⟩ := Set.mem_iUnion₂.mp hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc
    exact hrC i hyc
  · intro c hc
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc
    exact ⟨i.2, hr0 i⟩

theorem rel_class_compact_boundary {X : Type} [TopologicalSpace X] (A : Set X) (j : ℕ)
    (α : (integralRelativeHomology A j : ModuleCat.{0} Int)) :
    ∃ C : Set X, IsCompact C ∧ C ⊆ A ∧ ∀ A' : Set X, C ⊆ A' → (hA' : A' ⊆ A) →
      α ∈ LinearMap.range (HomologicalComplex.homologyMap
        (integralRelativeMap (ContinuousMap.id X) (A := A') (B := A) hA') j).hom := by
  classical
  let K := integralChains X
  let R := integralRelativeChains A
  let k := (ComplexShape.down ℕ).next j
  obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective (R.homologyπ j)).mp inferInstance α
  have hSj := (integralPairSequence_shortExact A).map_of_exact (HomologicalComplex.eval _ _ j)
  have hSk := (integralPairSequence_shortExact A).map_of_exact (HomologicalComplex.eval _ _ k)
  obtain ⟨c, hc⟩ := (ModuleCat.epi_iff_surjective ((integralRelativeProjection A).f j)).mp
    hSj.epi_g (R.iCycles j z)
  let b := K.d j k c
  have hb0 : (integralRelativeProjection A).f k b = 0 := by
    have he := congrArg (fun q => q c) ((integralRelativeProjection A).comm j k)
    change R.d j k ((integralRelativeProjection A).f j c) =
      (integralRelativeProjection A).f k (K.d j k c) at he
    rw [← he, hc]
    exact congrArg (fun q => q z) (R.iCycles_d j k)
  obtain ⟨a, ha⟩ := (ShortComplex.moduleCat_exact_iff_ker_sub_range _).mp hSk.exact hb0
  have hsupp := (integral_subspace_range_iff A k b).mp ⟨a, ha⟩
  refine ⟨⋃ s ∈ (integralChainCoordinates X k b).support, Set.range s,
    (Finset.finite_toSet _).isCompact_biUnion (fun s _ => isCompact_range s.continuous),
    Set.iUnion₂_subset hsupp, ?_⟩
  intro A' hCA' hA'
  let R' := integralRelativeChains A'
  let π' := integralRelativeProjection A'
  obtain ⟨a', ha'⟩ := (integral_subspace_range_iff A' k b).mpr
    (fun s hs x hx => hCA' (Set.mem_iUnion₂.mpr ⟨s, hs, hx⟩))
  let c' := π'.f j c
  have h0 : CategoryStruct.comp ((integralSubspaceChains A').f k) (π'.f k) = 0 := by
    rw [← HomologicalComplex.comp_f, cokernel.condition, HomologicalComplex.zero_f]
  have hc'0 : (R'.sc j).g c' = 0 := by
    have he := congrArg (fun q => q c) (π'.comm j k)
    change R'.d j k (π'.f j c) = π'.f k (K.d j k c) at he
    change R'.d j k (π'.f j c) = 0
    rw [he]
    change π'.f k b = 0
    rw [← ha']
    exact congrArg (fun q => q a') h0
  let w := (R'.sc j).cyclesMk c' hc'0
  have hw : R'.iCycles j w = c' := (R'.sc j).i_cyclesMk c' hc'0
  let g := integralRelativeMap (ContinuousMap.id X) (A := A') (B := A) hA'
  have hπ : R.homologyπ j (HomologicalComplex.cyclesMap g j w) =
      HomologicalComplex.homologyMap g j (R'.homologyπ j w) :=
    (congrArg (fun q => q w) (HomologicalComplex.homologyπ_naturality (φ := g) (i := j))).symm
  have hcyc : HomologicalComplex.cyclesMap g j w = z := by
    apply (ModuleCat.mono_iff_injective (R.iCycles j)).mp inferInstance
    have hi : R.iCycles j (HomologicalComplex.cyclesMap g j w) = g.f j (R'.iCycles j w) :=
      congrArg (fun q => q w) (HomologicalComplex.cyclesMap_i g j)
    rw [hi, hw, ← hc]
    have hm := congrArg (fun φ : integralChains X ⟶ integralRelativeChains A => φ.f j c)
      (integralRelativeMap_projection (ContinuousMap.id X) hA')
    rw [TopCat.ofHom_id, CategoryTheory.Functor.map_id, Category.id_comp,
      HomologicalComplex.comp_f] at hm
    exact hm
  refine ⟨R'.homologyπ j w, ?_⟩
  change HomologicalComplex.homologyMap g j (R'.homologyπ j w) = α
  rw [← hπ, hcyc, hz]

theorem rel_compact_approx {E : Type} [MetricSpace E] (K : Set E) (hK : IsCompact K) (j : ℕ)
    (α : (integralRelativeHomology (Kᶜ) j : ModuleCat.{0} Int)) :
    ∃ F : Finset (E × ℝ), ∃ hsub : (⋃ c ∈ F, Metric.closedBall c.1 c.2)ᶜ ⊆ Kᶜ,
      (∀ c ∈ F, c.1 ∈ K ∧ 0 < c.2) ∧
      α ∈ LinearMap.range (HomologicalComplex.homologyMap
        (integralRelativeMap (ContinuousMap.id E) (A := (⋃ c ∈ F, Metric.closedBall c.1 c.2)ᶜ)
          (B := Kᶜ) hsub) j).hom := by
  obtain ⟨C, hC, hCK, hA⟩ := rel_class_compact_boundary (Kᶜ) j α
  obtain ⟨F, hKF, hFC, hF⟩ := exists_finite_closedBall_cover K C hK hC.isClosed
    (Set.subset_compl_iff_disjoint_left.mp hCK)
  have hsub : (⋃ c ∈ F, Metric.closedBall c.1 c.2)ᶜ ⊆ Kᶜ := Set.compl_subset_compl.mpr hKF
  exact ⟨F, hsub, hF, hA _ (Set.subset_compl_iff_disjoint_left.mpr hFC) hsub⟩

end OMA.CompactApprox

/-
Compact support of singular chains and of singular homology classes.
-/

open CategoryTheory Limits Poincare.Topology

namespace OMA.CompactSupport

variable {X : Type} [TopologicalSpace X]

/-- Every chain is carried by a compact set. -/
theorem chain_compact_support (n : ℕ) (c : (integralChains X).X n) :
    ∃ C : Set X, IsCompact C ∧ ∀ U : Set X, C ⊆ U →
      c ∈ LinearMap.range ((integralSubspaceChains U).f n).hom := by
  refine ⟨⋃ s ∈ (integralChainCoordinates X n c).support, Set.range s,
    (integralChainCoordinates X n c).support.isCompact_biUnion
      (fun s _ => isCompact_range s.continuous), fun U hU => ?_⟩
  rw [integral_subspace_range_iff]
  intro s hs
  exact (Set.subset_biUnion_of_mem (u := fun s : C(integralSimplex n, X) => Set.range s) hs).trans
    hU

/-- Every homology class comes from a set containing a given compact set. -/
theorem homology_compact_support_of_subset (j : ℕ)
    (z : (integralHomology X j : ModuleCat.{0} Int)) :
    ∃ C : Set X, IsCompact C ∧ ∀ U : Set X, C ⊆ U →
      z ∈ LinearMap.range (HomologicalComplex.homologyMap (integralSubspaceChains U) j).hom := by
  obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective
    ((integralChains X).homologyπ j)).mp inferInstance z
  obtain ⟨C, hC, hCU⟩ := chain_compact_support j ((integralChains X).iCycles j x)
  refine ⟨C, hC, fun U hU => ?_⟩
  obtain ⟨c', hc'⟩ := hCU U hU
  have : Mono (integralSubspaceChains U) := integralSubspaceChains_mono U
  have hinj : ∀ i, Function.Injective ((integralSubspaceChains U).f i) := fun i =>
    (ModuleCat.mono_iff_injective _).mp inferInstance
  let K := integralChains U
  let n' := (ComplexShape.down ℕ).next j
  have hd : (K.d j n').hom c' = 0 := by
    apply hinj
    have h1 := congrArg (fun g => g c')
      (ModuleCat.hom_ext_iff.mp ((integralSubspaceChains U).comm j n'))
    have h2 := congrArg (fun g => g x)
      (ModuleCat.hom_ext_iff.mp ((integralChains X).iCycles_d j n'))
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1 h2
    rw [map_zero]
    change ((integralSubspaceChains U).f n').hom ((K.d j n').hom c') = 0
    rw [← h1, hc', h2]
    rfl
  let y : K.cycles j := (K.sc j).moduleCatCyclesIso.inv ⟨c', hd⟩
  have hy : K.iCycles j y = c' :=
    (K.sc j).moduleCatCyclesIso_inv_iCycles_apply ⟨c', hd⟩
  have hmap : HomologicalComplex.cyclesMap (integralSubspaceChains U) j y = x := by
    have hi : Function.Injective ((integralChains X).iCycles j) :=
      (ModuleCat.mono_iff_injective _).mp inferInstance
    apply hi
    have := congrArg (fun g => g y)
      (ModuleCat.hom_ext_iff.mp (HomologicalComplex.cyclesMap_i (integralSubspaceChains U) j))
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at this
    rw [this, hy, hc']
  refine ⟨K.homologyπ j y, ?_⟩
  have := congrArg (fun g => g y)
    (ModuleCat.hom_ext_iff.mp (HomologicalComplex.homologyπ_naturality (integralSubspaceChains U) j))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at this
  exact this.trans (congrArg _ hmap)

/-- A homology class comes from an open set with compact closure containing a given compact set. -/
theorem homology_compact_support_superset [T2Space X] [LocallyCompactSpace X]
    (C0 : Set X) (hC0 : IsCompact C0) (j : ℕ)
    (z : (integralHomology X j : ModuleCat.{0} Int)) :
    ∃ U : Set X, IsOpen U ∧ C0 ⊆ U ∧ IsCompact (closure U) ∧
      z ∈ LinearMap.range (HomologicalComplex.homologyMap (integralSubspaceChains U) j).hom := by
  obtain ⟨C, hC, hCU⟩ := homology_compact_support_of_subset j z
  obtain ⟨U, hU, hsub, hcl⟩ := exists_isOpen_superset_and_isCompact_closure (hC0.union hC)
  exact ⟨U, hU, Set.subset_union_left.trans hsub, hcl,
    hCU U (Set.subset_union_right.trans hsub)⟩

/-- Every homology class comes from an open set with compact closure. -/
theorem homology_compact_support [T2Space X] [LocallyCompactSpace X] (j : ℕ)
    (z : (integralHomology X j : ModuleCat.{0} Int)) :
    ∃ U : Set X, IsOpen U ∧ IsCompact (closure U) ∧
      z ∈ LinearMap.range (HomologicalComplex.homologyMap (integralSubspaceChains U) j).hom := by
  obtain ⟨U, hU, -, hcl, hz⟩ := homology_compact_support_superset ∅ isCompact_empty j z
  exact ⟨U, hU, hcl, hz⟩

end OMA.CompactSupport

/-
The exact sequence of a triple for integral relative singular homology.
-/

open CategoryTheory Limits Poincare.Topology
open scoped ContinuousMap

namespace OMA.TripleSeq

/-- The third isomorphism theorem, as a short exact sequence of cokernels. -/
theorem third_iso_shortExact {C : Type*} [Category C] [Abelian C] {A B X : C} (f : A ⟶ B)
    (g : B ⟶ X) [Mono f] [Mono g] :
    (ShortComplex.mk (cokernel.map f (f ≫ g) (𝟙 A) g (by simp))
      (cokernel.map (f ≫ g) g f (𝟙 X) (by simp)) (by ext; simp)).ShortExact := by
  have hP : IsPushout g (cokernel.π f) (cokernel.π (f ≫ g))
      (cokernel.map f (f ≫ g) (𝟙 A) g (by simp)) := by
    refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk (by simp)
      (fun s => cokernel.desc (f ≫ g) s.inl (by
        rw [Category.assoc, s.condition, ← Category.assoc, cokernel.condition, zero_comp]))
      (fun s => by simp) (fun s => ?_) (fun s m h1 _ => ?_))
    · ext
      simp [← s.condition]
    · ext
      simpa using h1
  have hmono : Mono (cokernel.map f (f ≫ g) (𝟙 A) g (by simp)) := by
    rw [← hP.inr_isoPushout_inv]
    infer_instance
  refine { exact := ?_, mono_f := hmono, epi_g := ?_ }
  · refine ShortComplex.exact_of_g_is_cokernel _
      (CokernelCofork.IsColimit.ofπ _ _
        (fun k hk => cokernel.desc g (cokernel.π (f ≫ g) ≫ k) (by
          have := cokernel.π f ≫= hk
          simp only [comp_zero] at this
          rw [← this]
          simp))
        (fun k hk => by ext; simp)
        (fun k hk m hm => by
          subst hm
          ext
          simp))
  · have : Epi (cokernel.π (f ≫ g) ≫ cokernel.map (f ≫ g) g f (𝟙 X) (by simp)) := by
      simp only [cokernel.π_desc, cokernel.map, Category.id_comp]
      infer_instance
    exact epi_of_epi (cokernel.π (f ≫ g)) _

section Triple

variable {X : Type} [TopologicalSpace X] (V W : Set X) (hVW : V ⊆ W)

theorem rel_triple_comp_zero :
    (integralRelativeMap (⟨Subtype.val, continuous_subtype_val⟩ : C(↥W, X))
        (A := (Subtype.val : ↥W → X) ⁻¹' V) (B := V) (fun _ h => h) ≫
      integralRelativeMap (ContinuousMap.id X) (A := V) (B := W) hVW) = 0 := by
  apply coequalizer.hom_ext
  have h1 := integralRelativeMap_projection (⟨Subtype.val, continuous_subtype_val⟩ : C(↥W, X))
    (A := (Subtype.val : ↥W → X) ⁻¹' V) (B := V) (fun _ h => h)
  have h2 := integralRelativeMap_projection (ContinuousMap.id X) hVW
  rw [comp_zero]
  erw [reassoc_of% h1, h2, ← Category.assoc, ← Functor.map_comp]
  exact cokernel.condition (integralSubspaceChains W)

theorem rel_triple_shortExact :
    (ShortComplex.mk
      (integralRelativeMap (⟨Subtype.val, continuous_subtype_val⟩ : C(↥W, X))
        (A := (Subtype.val : ↥W → X) ⁻¹' V) (B := V) (fun _ h => h))
      (integralRelativeMap (ContinuousMap.id X) (A := V) (B := W) hVW)
      (rel_triple_comp_zero V W hVW)).ShortExact := by
  let V' : Set ↥W := (Subtype.val : ↥W → X) ⁻¹' V
  have : Mono (integralSubspaceChains V') := integralSubspaceChains_mono V'
  have : Mono (integralSubspaceChains W) := integralSubspaceChains_mono W
  have hT := third_iso_shortExact (integralSubspaceChains V') (integralSubspaceChains W)
  let φ : TopCat.of ↥V' ≅ TopCat.of ↥V :=
    { hom := TopCat.ofHom ⟨fun a => ⟨a.1.1, a.2⟩, by fun_prop⟩
      inv := TopCat.ofHom ⟨fun v => ⟨⟨v.1, hVW v.2⟩, v.2⟩, by fun_prop⟩ }
  have heq : (integralSubspaceChains V' ≫ integralSubspaceChains W) =
      (integralChainsFunctor.map φ.hom ≫ integralSubspaceChains V) := by
    simp only [integralSubspaceChains, ← Functor.map_comp]
    rfl
  have : IsIso (integralChainsFunctor.map φ.hom) := Iso.isIso_hom (integralChainsFunctor.mapIso φ)
  let e := cokernelIsoOfEq heq ≪≫ cokernelEpiComp (integralChainsFunctor.map φ.hom)
    (integralSubspaceChains V)
  refine ShortComplex.shortExact_of_iso ?_ hT
  refine ShortComplex.isoMk (Iso.refl _) e (Iso.refl _) ?_ ?_
  · apply coequalizer.hom_ext
    simp [e, integralRelativeMap, cokernel.map]
    exact cokernel.π_desc _ _ _
  · apply coequalizer.hom_ext
    simp [e, integralRelativeMap, cokernel.map]

include hVW in
/-- Exactness in the middle, zero form. -/
theorem rel_triple_isZero_mid (j : ℕ)
    (h1 : IsZero (integralRelativeHomology ((Subtype.val : ↥W → X) ⁻¹' V) j))
    (h2 : IsZero (integralRelativeHomology W j)) : IsZero (integralRelativeHomology V j) :=
  ((rel_triple_shortExact V W hVW).homology_exact₂ j).isZero_X₂ (h1.eq_of_src _ _)
    (h2.eq_of_tgt _ _)

include hVW in
/-- Left end, mono form. -/
theorem rel_triple_mono (j : ℕ) (h1 : IsZero (integralRelativeHomology W (j + 1))) :
    Mono (HomologicalComplex.homologyMap
      (integralRelativeMap (⟨Subtype.val, continuous_subtype_val⟩ : C(↥W, X))
        (A := (Subtype.val : ↥W → X) ⁻¹' V) (B := V) (fun _ h => h)) j) :=
  ((rel_triple_shortExact V W hVW).homology_exact₁ (j + 1) j rfl).mono_g (h1.eq_of_src _ _)

include hVW in
/-- Left end, zero form. -/
theorem rel_triple_isZero_left (j : ℕ)
    (h1 : IsZero (integralRelativeHomology W (j + 1)))
    (h2 : IsZero (integralRelativeHomology V j)) :
    IsZero (integralRelativeHomology ((Subtype.val : ↥W → X) ⁻¹' V) j) :=
  have := rel_triple_mono V W hVW j h1
  h2.of_mono (HomologicalComplex.homologyMap
      (integralRelativeMap (⟨Subtype.val, continuous_subtype_val⟩ : C(↥W, X))
        (A := (Subtype.val : ↥W → X) ⁻¹' V) (B := V) (fun _ h => h)) j)

/-- Right map, element form: a class of (X, V) that dies in (X, W) comes from (W, V'). -/
theorem rel_triple_exact (j : ℕ) :
    (ShortComplex.mk
      (HomologicalComplex.homologyMap (integralRelativeMap (⟨Subtype.val, continuous_subtype_val⟩ : C(↥W, X))
        (A := (Subtype.val : ↥W → X) ⁻¹' V) (B := V) (fun _ h => h)) j)
      (HomologicalComplex.homologyMap (integralRelativeMap (ContinuousMap.id X) (A := V) (B := W) hVW) j)
      (by rw [← HomologicalComplex.homologyMap_comp, rel_triple_comp_zero V W hVW,
        HomologicalComplex.homologyMap_zero])).Exact :=
  (rel_triple_shortExact V W hVW).homology_exact₂ j

end Triple

end OMA.TripleSeq

/- Wave 2 group P: pair tools and Mayer-Vietoris forms. -/

open CategoryTheory Limits Poincare.Topology

namespace OMA.W2

theorem rel_chain_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X, Y)) (g : C(Y, Z)) {A : Set X} {B : Set Y} {C : Set Z}
    (hf : Set.MapsTo f A B) (hg : Set.MapsTo g B C) :
    CategoryStruct.comp (integralRelativeMap f hf) (integralRelativeMap g hg) =
      integralRelativeMap (g.comp f) (hg.comp hf) := by
  apply coequalizer.hom_ext
  have h1 := integralRelativeMap_projection f hf
  have h2 := integralRelativeMap_projection g hg
  have h3 := integralRelativeMap_projection (g.comp f) (hg.comp hf)
  erw [reassoc_of% h1, h2, h3, ← Category.assoc, ← Functor.map_comp]
  rfl

theorem rel_map_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X, Y)) (g : C(Y, Z)) {A : Set X} {B : Set Y} {C : Set Z}
    (hf : Set.MapsTo f A B) (hg : Set.MapsTo g B C) (j : ℕ) :
    CategoryStruct.comp (HomologicalComplex.homologyMap (integralRelativeMap f hf) j)
      (HomologicalComplex.homologyMap (integralRelativeMap g hg) j) =
    HomologicalComplex.homologyMap (integralRelativeMap (g.comp f) (hg.comp hf)) j := by
  rw [← HomologicalComplex.homologyMap_comp, rel_chain_comp]

theorem rel_chain_id {X : Type} [TopologicalSpace X] (A : Set X) :
    integralRelativeMap (ContinuousMap.id X) (A := A) (B := A) (Set.mapsTo_id A) =
      𝟙 (integralRelativeChains A) := by
  apply coequalizer.hom_ext
  have h1 := integralRelativeMap_projection (ContinuousMap.id X) (Set.mapsTo_id A)
  erw [h1, Category.comp_id]
  erw [CategoryTheory.Functor.map_id, Category.id_comp]

theorem rel_map_id {X : Type} [TopologicalSpace X] (A : Set X) (j : ℕ) :
    HomologicalComplex.homologyMap
      (integralRelativeMap (ContinuousMap.id X) (A := A) (B := A) (Set.mapsTo_id A)) j =
    𝟙 (integralRelativeHomology A j) := by
  rw [rel_chain_id, HomologicalComplex.homologyMap_id]

theorem rel_map_congr {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X, Y)} {A : Set X} {B : Set Y} (hf : Set.MapsTo f A B) (hg : Set.MapsTo g A B)
    (h : f = g) : integralRelativeMap f hf = integralRelativeMap g hg := by
  subst h
  rfl

theorem rel_homeo_isIso {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (h : X ≃ₜ Y)
    (A : Set X) (B : Set Y) (hAB : Set.MapsTo h A B) (hBA : Set.MapsTo h.symm B A) (j : ℕ) :
    IsIso (HomologicalComplex.homologyMap
      (integralRelativeMap (⟨h, h.continuous⟩ : C(X, Y)) (A := A) (B := B) hAB) j) := by
  refine ⟨HomologicalComplex.homologyMap
      (integralRelativeMap (⟨h.symm, h.symm.continuous⟩ : C(Y, X)) (A := B) (B := A) hBA) j,
    ?_, ?_⟩
  · rw [rel_map_comp, rel_map_congr (g := ContinuousMap.id X) _ (Set.mapsTo_id A) (by ext x; simp), rel_map_id]
  · rw [rel_map_comp, rel_map_congr (g := ContinuousMap.id Y) _ (Set.mapsTo_id B) (by ext x; simp), rel_map_id]

theorem rel_univ_isZero {X : Type} [TopologicalSpace X] (j : ℕ) :
    IsZero (integralRelativeHomology (Set.univ : Set X) j) := by
  have : IsIso (integralSubspaceChains (Set.univ : Set X)) :=
    Iso.isIso_hom (integralChainsFunctor.mapIso
      (TopCat.isoOfHomeo (X := TopCat.of (Set.univ : Set X)) (Y := TopCat.of X)
        (Homeomorph.Set.univ X)))
  exact (HomologicalComplex.homologyFunctor _ _ j).map_isZero
    (isZero_cokernel_of_epi (integralSubspaceChains (Set.univ : Set X)))

theorem chains_empty_isZero {X : Type} [TopologicalSpace X] (n : ℕ) :
    IsZero ((integralChains (∅ : Set X)).X n) := by
  have : IsEmpty C(integralSimplex n, (∅ : Set X)) :=
    ⟨fun g => (g (stdSimplex.vertex 0)).2⟩
  have : Subsingleton ((integralChains (∅ : Set X)).X n) :=
    (integralChainCoordinates (∅ : Set X) n).toEquiv.subsingleton
  exact ModuleCat.isZero_of_subsingleton _

theorem rel_empty_isIso {X : Type} [TopologicalSpace X] (j : ℕ) :
    IsIso (integralToRelativeHomology (∅ : Set X) j) := by
  have hz : integralSubspaceChains (∅ : Set X) = 0 := by
    ext n : 1
    exact (chains_empty_isZero n).eq_of_src _ _
  have hm : Mono (integralRelativeProjection (∅ : Set X)) :=
    (integralPairSequence_shortExact (∅ : Set X)).exact.mono_g hz
  have : IsIso (integralRelativeProjection (∅ : Set X)) := isIso_of_mono_of_epi _
  infer_instance

/-- The piece of A ∪ B lying over A is homeomorphic to A. -/
def overA {X : Type} [TopologicalSpace X] (A B : Set X) :
    ↥((Subtype.val : ↥(A ∪ B) → X) ⁻¹' A) ≃ₜ ↥A where
  toFun b := ⟨b.1.1, b.2⟩
  invFun a := ⟨⟨a.1, Or.inl a.2⟩, a.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem overA_mapsTo {X : Type} [TopologicalSpace X] (A B : Set X) :
    Set.MapsTo (overA A B)
      ((Subtype.val : ↥((Subtype.val : ↥(A ∪ B) → X) ⁻¹' A) → ↥(A ∪ B)) ⁻¹'
        ((Subtype.val : ↥(A ∪ B) → X) ⁻¹' B))
      ((Subtype.val : ↥A → X) ⁻¹' (A ∩ B)) :=
  fun b hb => ⟨b.2, hb⟩

theorem overA_symm_mapsTo {X : Type} [TopologicalSpace X] (A B : Set X) :
    Set.MapsTo (overA A B).symm ((Subtype.val : ↥A → X) ⁻¹' (A ∩ B))
      ((Subtype.val : ↥((Subtype.val : ↥(A ∪ B) → X) ⁻¹' A) → ↥(A ∪ B)) ⁻¹'
        ((Subtype.val : ↥(A ∪ B) → X) ⁻¹' B)) :=
  fun _ ha => ha.2

theorem cover_univ {X : Type} [TopologicalSpace X] (A B : Set X) :
    (Subtype.val : ↥(A ∪ B) → X) ⁻¹' B ∪ (Subtype.val : ↥(A ∪ B) → X) ⁻¹' A = Set.univ := by
  ext w
  have := w.2
  simp only [Set.mem_union, Set.mem_preimage, Set.mem_univ, iff_true]
  exact Or.comm.mp this

theorem rel_inter_isZero {X : Type} [TopologicalSpace X] (A B : Set X) (hA : IsOpen A)
    (hB : IsOpen B) (j : ℕ)
    (h : IsZero (integralRelativeHomology (A ∪ B) (j + 1)))
    (hA0 : IsZero (integralRelativeHomology A j)) (hB0 : IsZero (integralRelativeHomology B j)) :
    IsZero (integralRelativeHomology (A ∩ B) j) := by
  have h1 := OMA.TripleSeq.rel_triple_isZero_left B (A ∪ B) Set.subset_union_right j h hB0
  have hE := integral_open_cover_excision ((Subtype.val : ↥(A ∪ B) → X) ⁻¹' B)
    ((Subtype.val : ↥(A ∪ B) → X) ⁻¹' A) (hB.preimage continuous_subtype_val)
    (hA.preimage continuous_subtype_val) (cover_univ A B) j
  have h2 := h1.of_iso (@asIso _ _ _ _ _ hE)
  have hP := rel_homeo_isIso (overA A B) _ _ (overA_mapsTo A B) (overA_symm_mapsTo A B) j
  have h3 := h2.of_iso (@asIso _ _ _ _ _ hP).symm
  exact OMA.TripleSeq.rel_triple_isZero_mid (A ∩ B) A Set.inter_subset_left j h3 hA0

theorem rel_inter_eq_zero {X : Type} [TopologicalSpace X] (A B : Set X) (hA : IsOpen A)
    (hB : IsOpen B) (j : ℕ)
    (h : IsZero (integralRelativeHomology (A ∪ B) (j + 1)))
    (α : (integralRelativeHomology (A ∩ B) j : ModuleCat.{0} Int))
    (h1 : (HomologicalComplex.homologyMap (integralRelativeMap (ContinuousMap.id X)
      (A := A ∩ B) (B := A) Set.inter_subset_left) j).hom α = 0)
    (h2 : (HomologicalComplex.homologyMap (integralRelativeMap (ContinuousMap.id X)
      (A := A ∩ B) (B := B) Set.inter_subset_right) j).hom α = 0) :
    α = 0 := by
  obtain ⟨β, hβ⟩ := (ShortComplex.moduleCat_exact_iff _).mp
    (OMA.TripleSeq.rel_triple_exact (A ∩ B) A Set.inter_subset_left j) α h1
  have hP := rel_homeo_isIso (overA A B) _ _ (overA_mapsTo A B) (overA_symm_mapsTo A B) j
  obtain ⟨γ, hγ⟩ := (ModuleCat.epi_iff_surjective _).mp (@IsIso.epi_of_iso _ _ _ _ _ hP) β
  have hE := integral_open_cover_excision ((Subtype.val : ↥(A ∪ B) → X) ⁻¹' B)
    ((Subtype.val : ↥(A ∪ B) → X) ⁻¹' A) (hB.preimage continuous_subtype_val)
    (hA.preimage continuous_subtype_val) (cover_univ A B) j
  have hM := OMA.TripleSeq.rel_triple_mono B (A ∪ B) Set.subset_union_right j h
  have key : CategoryStruct.comp
      (HomologicalComplex.homologyMap (integralRelativeMap
        (⟨Subtype.val, continuous_subtype_val⟩ : C(↥((Subtype.val : ↥(A ∪ B) → X) ⁻¹' A), ↥(A ∪ B)))
        (A := (Subtype.val : ↥((Subtype.val : ↥(A ∪ B) → X) ⁻¹' A) → ↥(A ∪ B)) ⁻¹'
          ((Subtype.val : ↥(A ∪ B) → X) ⁻¹' B))
        (B := (Subtype.val : ↥(A ∪ B) → X) ⁻¹' B) (fun _ hb => hb)) j)
      (HomologicalComplex.homologyMap (integralRelativeMap
        (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(A ∪ B), X))
        (A := (Subtype.val : ↥(A ∪ B) → X) ⁻¹' B) (B := B) (fun _ h => h)) j) =
      CategoryStruct.comp
        (HomologicalComplex.homologyMap (integralRelativeMap
          (⟨overA A B, (overA A B).continuous⟩ : C(_, ↥A)) (overA_mapsTo A B)) j)
        (CategoryStruct.comp
          (HomologicalComplex.homologyMap (integralRelativeMap
            (⟨Subtype.val, continuous_subtype_val⟩ : C(↥A, X))
            (A := (Subtype.val : ↥A → X) ⁻¹' (A ∩ B)) (B := A ∩ B) (fun _ h => h)) j)
          (HomologicalComplex.homologyMap (integralRelativeMap (ContinuousMap.id X)
            (A := A ∩ B) (B := B) Set.inter_subset_right) j)) := by
    erw [rel_map_comp, rel_map_comp, rel_map_comp]
    exact congrArg (fun f => HomologicalComplex.homologyMap f j)
      (rel_map_congr _ _ (by ext; rfl))
  have hk := congrArg (fun f => f.hom γ) key
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hk
  rw [hγ, hβ, h2] at hk
  have hγ0 := (ModuleCat.mono_iff_injective _).mp hM (hk.trans (map_zero _).symm)
  have hγ1 := (ModuleCat.mono_iff_injective _).mp inferInstance (hγ0.trans (map_zero _).symm)
  rw [← hβ, ← hγ, hγ1, map_zero, map_zero]

end OMA.W2

/-
Wave 2, group E: Lemma 3.27 for compact subsets of Euclidean space.
-/

open CategoryTheory Limits Poincare.Topology

namespace OMA.W2

/-- The relative map induced by the identity for an inclusion of subspaces. -/
noncomputable abbrev euclid_res {X : Type} [TopologicalSpace X] (A B : Set X) (h : A ⊆ B)
    (j : ℕ) : integralRelativeHomology A j ⟶ integralRelativeHomology B j :=
  HomologicalComplex.homologyMap (integralRelativeMap (ContinuousMap.id X) (A := A) (B := B) h) j

theorem euclid_res_comp {X : Type} [TopologicalSpace X] {A B C : Set X} (hAB : A ⊆ B)
    (hBC : B ⊆ C) (hAC : A ⊆ C) (j : ℕ) (α : (integralRelativeHomology A j : ModuleCat.{0} Int)) :
    (euclid_res B C hBC j).hom ((euclid_res A B hAB j).hom α) = (euclid_res A C hAC j).hom α := by
  rw [← ModuleCat.comp_apply]
  have := OMA.W2.rel_map_comp (ContinuousMap.id X) (ContinuousMap.id X)
    (A := A) (B := B) (C := C) hAB hBC j
  exact congrArg (fun f => f.hom α) this

theorem euclid_res_inj_of_eq {X : Type} [TopologicalSpace X] {A B : Set X} (hE : A = B)
    (h : A ⊆ B) (j : ℕ) : Function.Injective (euclid_res A B h j).hom := by
  subst hE
  have h1 : euclid_res A A h j = 𝟙 _ := OMA.W2.rel_map_id A j
  rw [h1]
  exact fun _ _ e => e

theorem euclid_eq_zero_of_isZero {X : Type} [TopologicalSpace X] {A : Set X} {j : ℕ}
    (hz : IsZero (integralRelativeHomology A j))
    (α : (integralRelativeHomology A j : ModuleCat.{0} Int)) : α = 0 := by
  have := ModuleCat.subsingleton_of_isZero hz
  exact Subsingleton.elim _ _

theorem euclid_pt_sub {X : Type} {K : Set X} {x : X} (hx : x ∈ K) : Kᶜ ⊆ ({x} : Set X)ᶜ :=
  Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr hx)

/-- Union of a list of sets. -/
def euclid_U {X : Type} : List (Set X) → Set X
  | [] => ∅
  | S :: L => S ∪ euclid_U L

theorem euclid_mem_U {X : Type} (L : List (Set X)) (x : X) :
    x ∈ euclid_U L ↔ ∃ S ∈ L, x ∈ S := by
  induction L with
  | nil => simp [euclid_U]
  | cons S L ih => simp [euclid_U, ih]

theorem euclid_U_map_inter {X : Type} (L : List (Set X)) (S : Set X) :
    euclid_U (L.map (· ∩ S)) = euclid_U L ∩ S := by
  induction L with
  | nil => simp [euclid_U]
  | cons T L ih => simp [euclid_U, ih, Set.union_inter_distrib_right]

theorem euclid_U_compact {X : Type} [TopologicalSpace X] (L : List (Set X))
    (hL : ∀ S ∈ L, IsCompact S) : IsCompact (euclid_U L) := by
  induction L with
  | nil => exact isCompact_empty
  | cons S L ih =>
    exact (hL S (by simp)).union (ih (fun T hT => hL T (by simp [hT])))

theorem euclid_single_a (m : ℕ) (S : Set (EuclideanSpace ℝ (Fin (m + 1)))) (hS : IsCompact S)
    (hc : Convex ℝ S) (j : ℕ) (hj : m + 1 < j) : IsZero (integralRelativeHomology (Sᶜ) j) := by
  rcases S.eq_empty_or_nonempty with he | hne
  · rw [he, Set.compl_empty]
    exact OMA.W2.rel_univ_isZero j
  · exact OMA.ConvexPair.rel_convex_isZero_gt m S hS hc hne j hj

theorem euclid_step1a (m : ℕ) : ∀ (n : ℕ) (L : List (Set (EuclideanSpace ℝ (Fin (m + 1))))),
    L.length = n → (∀ S ∈ L, IsCompact S ∧ Convex ℝ S) → ∀ j, m + 1 < j →
      IsZero (integralRelativeHomology ((euclid_U L)ᶜ) j) := by
  intro n
  induction n with
  | zero =>
    intro L hn _ j _
    rw [List.length_eq_zero_iff.mp hn]
    simp only [euclid_U, Set.compl_empty]
    exact OMA.W2.rel_univ_isZero j
  | succ n ih =>
    intro L hn hL j hj
    match L, hn with
    | S :: L', hn =>
      have hS := hL S (by simp)
      have hL' : ∀ T ∈ L', IsCompact T ∧ Convex ℝ T := fun T hT => hL T (by simp [hT])
      have hU := euclid_U_compact L' (fun T hT => (hL' T hT).1)
      have hlen : L'.length = n := by simpa using hn
      simp only [euclid_U]
      rw [Set.compl_union]
      refine OMA.W2.rel_inter_isZero _ _ hS.1.isClosed.isOpen_compl hU.isClosed.isOpen_compl
        j ?_ (euclid_single_a m S hS.1 hS.2 j hj) (ih L' hlen hL' j hj)
      rw [← Set.compl_inter, Set.inter_comm, ← euclid_U_map_inter]
      refine ih _ (by simpa using hlen) ?_ (j + 1) (by omega)
      intro T hT
      obtain ⟨T', hT', rfl⟩ := List.mem_map.mp hT
      exact ⟨(hL' T' hT').1.inter_right hS.1.isClosed, (hL' T' hT').2.inter hS.2⟩

theorem euclid_balls_eq {E : Type} [PseudoMetricSpace E] (F : Finset (E × ℝ)) :
    (⋃ c ∈ F, Metric.closedBall c.1 c.2) =
      euclid_U (F.toList.map (fun c => Metric.closedBall c.1 c.2)) := by
  ext x
  rw [euclid_mem_U]
  simp

theorem euclid_balls_hyp (m : ℕ) (F : Finset (EuclideanSpace ℝ (Fin (m + 1)) × ℝ)) :
    ∀ S ∈ F.toList.map (fun c => Metric.closedBall c.1 c.2), IsCompact S ∧ Convex ℝ S := by
  intro S hS
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hS
  exact ⟨isCompact_closedBall _ _, convex_closedBall _ _⟩

theorem euclid_rel_isZero_gt (m : ℕ) (K : Set (EuclideanSpace ℝ (Fin (m + 1))))
    (hK : IsCompact K) (j : ℕ) (hj : m + 1 < j) : IsZero (integralRelativeHomology (Kᶜ) j) := by
  rw [ModuleCat.isZero_iff_subsingleton]
  refine ⟨fun a b => ?_⟩
  suffices h0 : ∀ α : (integralRelativeHomology (Kᶜ) j : ModuleCat.{0} Int), α = 0 by
    rw [h0 a, h0 b]
  intro α
  obtain ⟨F, hsub, _, α', rfl⟩ := OMA.CompactApprox.rel_compact_approx K hK j α
  have hz : IsZero (integralRelativeHomology ((⋃ c ∈ F, Metric.closedBall c.1 c.2)ᶜ) j) := by
    rw [euclid_balls_eq]
    exact euclid_step1a m _ _ rfl (euclid_balls_hyp m F) j hj
  rw [euclid_eq_zero_of_isZero hz α', map_zero]

theorem euclid_single_b (m : ℕ) (S : Set (EuclideanSpace ℝ (Fin (m + 1)))) (hS : IsCompact S)
    (hc : Convex ℝ S) (α : (integralRelativeHomology (Sᶜ) (m + 1) : ModuleCat.{0} Int))
    (h : ∀ x (hx : x ∈ S), (euclid_res (Sᶜ) ({x}ᶜ) (euclid_pt_sub hx) (m + 1)).hom α = 0) :
    α = 0 := by
  rcases S.eq_empty_or_nonempty with he | ⟨x, hx⟩
  · have hz : IsZero (integralRelativeHomology (Sᶜ) (m + 1)) := by
      rw [he, Set.compl_empty]
      exact OMA.W2.rel_univ_isZero _
    exact euclid_eq_zero_of_isZero hz α
  · have hiso := OMA.ConvexPair.rel_convex_iso S hS hc x hx (m + 1)
    have hinj : Function.Injective (euclid_res (Sᶜ) ({x}ᶜ) (euclid_pt_sub hx) (m + 1)).hom :=
      (ModuleCat.mono_iff_injective _).mp inferInstance
    apply hinj
    rw [h x hx, map_zero]

theorem euclid_step1b (m : ℕ) : ∀ (n : ℕ) (L : List (Set (EuclideanSpace ℝ (Fin (m + 1))))),
    L.length = n → (∀ S ∈ L, IsCompact S ∧ Convex ℝ S) →
    ∀ C, C = euclid_U L → ∀ α : (integralRelativeHomology (Cᶜ) (m + 1) : ModuleCat.{0} Int),
      (∀ x (hx : x ∈ C), (euclid_res (Cᶜ) ({x}ᶜ) (euclid_pt_sub hx) (m + 1)).hom α = 0) →
        α = 0 := by
  intro n
  induction n with
  | zero =>
    intro L hn _ C hC α _
    obtain rfl := List.length_eq_zero_iff.mp hn
    subst hC
    have hz : IsZero (integralRelativeHomology ((euclid_U ([] : List (Set
        (EuclideanSpace ℝ (Fin (m + 1))))))ᶜ) (m + 1)) := by
      simp only [euclid_U, Set.compl_empty]
      exact OMA.W2.rel_univ_isZero _
    exact euclid_eq_zero_of_isZero hz α
  | succ n ih =>
    intro L hn hL C hC α h
    match L, hn with
    | S :: L', hn =>
      have hS := hL S (by simp)
      have hL' : ∀ T ∈ L', IsCompact T ∧ Convex ℝ T := fun T hT => hL T (by simp [hT])
      have hU := euclid_U_compact L' (fun T hT => (hL' T hT).1)
      have hlen : L'.length = n := by simpa using hn
      have hCe : C = S ∪ euclid_U L' := hC
      subst hCe
      have hsub : (S ∪ euclid_U L')ᶜ ⊆ Sᶜ ∩ (euclid_U L')ᶜ := (Set.compl_union _ _).le
      apply euclid_res_inj_of_eq (Set.compl_union _ _) hsub (m + 1)
      rw [map_zero]
      have hunion : IsZero (integralRelativeHomology (Sᶜ ∪ (euclid_U L')ᶜ) (m + 1 + 1)) := by
        rw [← Set.compl_inter, Set.inter_comm, ← euclid_U_map_inter]
        refine euclid_step1a m _ _ rfl ?_ (m + 1 + 1) (by omega)
        intro T hT
        obtain ⟨T', hT', rfl⟩ := List.mem_map.mp hT
        exact ⟨(hL' T' hT').1.inter_right hS.1.isClosed, (hL' T' hT').2.inter hS.2⟩
      refine OMA.W2.rel_inter_eq_zero _ _ hS.1.isClosed.isOpen_compl
        hU.isClosed.isOpen_compl (m + 1) hunion _ ?_ ?_
      · show (euclid_res _ _ Set.inter_subset_left (m + 1)).hom
          ((euclid_res _ _ hsub (m + 1)).hom α) = 0
        rw [euclid_res_comp _ _ (Set.compl_subset_compl.mpr Set.subset_union_left)]
        apply euclid_single_b m S hS.1 hS.2
        intro x hx
        rw [euclid_res_comp _ _ (euclid_pt_sub (K := S ∪ euclid_U L') (x := x) (Or.inl hx))]
        exact h x (Or.inl hx)
      · show (euclid_res _ _ Set.inter_subset_right (m + 1)).hom
          ((euclid_res _ _ hsub (m + 1)).hom α) = 0
        rw [euclid_res_comp _ _ (Set.compl_subset_compl.mpr Set.subset_union_right)]
        apply ih L' hlen hL' _ rfl
        intro x hx
        rw [euclid_res_comp _ _ (euclid_pt_sub (K := S ∪ euclid_U L') (x := x) (Or.inr hx))]
        exact h x (Or.inr hx)

theorem euclid_rel_eq_zero (m : ℕ) (K : Set (EuclideanSpace ℝ (Fin (m + 1))))
    (hK : IsCompact K) (α : (integralRelativeHomology (Kᶜ) (m + 1) : ModuleCat.{0} Int))
    (h : ∀ x (hx : x ∈ K), (HomologicalComplex.homologyMap (integralRelativeMap
      (ContinuousMap.id (EuclideanSpace ℝ (Fin (m + 1))))
      (A := Kᶜ) (B := ({x} : Set (EuclideanSpace ℝ (Fin (m + 1))))ᶜ)
      (fun y hy hyx => hy ((Set.mem_singleton_iff.mp hyx : y = x) ▸ hx))) (m + 1)).hom α = 0) :
    α = 0 := by
  obtain ⟨F, hsub, hF, α', rfl⟩ := OMA.CompactApprox.rel_compact_approx K hK (m + 1) α
  have h0 : α' = 0 := by
    refine euclid_step1b m _ _ rfl (euclid_balls_hyp m F) _ (euclid_balls_eq F) α' ?_
    intro y hy
    obtain ⟨c, hc, hyD⟩ := Set.mem_iUnion₂.mp hy
    have hcK := (hF c hc).1
    have hcD : c.1 ∈ Metric.closedBall c.1 c.2 := Metric.mem_closedBall_self (hF c hc).2.le
    have hK'D : (⋃ c ∈ F, Metric.closedBall c.1 c.2)ᶜ ⊆ (Metric.closedBall c.1 c.2)ᶜ :=
      Set.compl_subset_compl.mpr
        (fun z hz => Set.mem_iUnion₂.mpr ⟨c, hc, hz⟩)
    have hstep : (euclid_res _ _ (euclid_pt_sub (K := ⋃ c ∈ F, Metric.closedBall c.1 c.2)
        (x := c.1) (Set.mem_iUnion₂.mpr ⟨c, hc, hcD⟩)) (m + 1)).hom α' = 0 := by
      rw [← euclid_res_comp hsub (euclid_pt_sub hcK)]
      exact h c.1 hcK
    have hiso := OMA.ConvexPair.rel_convex_iso (Metric.closedBall c.1 c.2)
      (isCompact_closedBall _ _) (convex_closedBall _ _) c.1 hcD (m + 1)
    have hinj : Function.Injective
        (euclid_res _ _ (euclid_pt_sub (K := Metric.closedBall c.1 c.2) hcD) (m + 1)).hom :=
      (ModuleCat.mono_iff_injective _).mp inferInstance
    have hD : (euclid_res _ _ hK'D (m + 1)).hom α' = 0 := by
      apply hinj
      rw [map_zero, euclid_res_comp]
      exact hstep
    rw [← euclid_res_comp hK'D (euclid_pt_sub hyD), hD, map_zero]
  rw [h0, map_zero]

end OMA.W2

/-
Group M of wave 2: Hatcher Lemma 3.27 on a topological manifold, and local constancy of the
vanishing set of a top-degree class.
-/

open CategoryTheory Limits Poincare.Topology

namespace OMA.W2

theorem mfd_relMap_congr {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f g : C(X, Y)) (hfg : f = g) {A : Set X} {B : Set Y} (hf : Set.MapsTo f A B)
    (hg : Set.MapsTo g A B) (j : ℕ) :
    HomologicalComplex.homologyMap (integralRelativeMap f hf) j =
      HomologicalComplex.homologyMap (integralRelativeMap g hg) j := by
  subst hfg
  rfl

/-- The restriction map on relative homology for an inclusion of subspaces. -/
noncomputable def mfd_res {Y : Type} [TopologicalSpace Y] (A B : Set Y) (h : A ⊆ B) (j : ℕ) :
    integralRelativeHomology A j ⟶ integralRelativeHomology B j :=
  HomologicalComplex.homologyMap
    (integralRelativeMap (ContinuousMap.id Y) (A := A) (B := B) (fun _ hx => h hx)) j

theorem mfd_res_comp {Y : Type} [TopologicalSpace Y] (A B C : Set Y) (h1 : A ⊆ B) (h2 : B ⊆ C)
    (h3 : A ⊆ C) (j : ℕ) :
    CategoryStruct.comp (mfd_res A B h1 j) (mfd_res B C h2 j) = mfd_res A C h3 j := by
  exact (OMA.W2.rel_map_comp (ContinuousMap.id Y) (ContinuousMap.id Y)
    (fun _ hx => h1 hx) (fun _ hx => h2 hx) j).trans (mfd_relMap_congr _ _ rfl _ _ j)

theorem mfd_res_comp_apply {Y : Type} [TopologicalSpace Y] (A B C : Set Y) (h1 : A ⊆ B)
    (h2 : B ⊆ C) (h3 : A ⊆ C) (j : ℕ) (α : (integralRelativeHomology A j : ModuleCat.{0} Int)) :
    (mfd_res B C h2 j).hom ((mfd_res A B h1 j).hom α) = (mfd_res A C h3 j).hom α := by
  rw [← mfd_res_comp A B C h1 h2 h3 j]
  rfl

theorem mfd_eq_zero_of_isZero {M : ModuleCat.{0} Int} (hz : IsZero M) (α : M) : α = 0 := by
  have := congrArg (fun f => f.hom α) (hz.eq_of_src (𝟙 M) 0)
  simpa using this

section Chart

variable {X E : Type} [TopologicalSpace X] [TopologicalSpace E]
  (e : OpenPartialHomeomorph X E)

/-- The chart as a continuous map on its source. -/
noncomputable def mfd_g : C(e.source, E) :=
  ⟨fun u => e u, e.continuousOn.comp_continuous continuous_subtype_val (fun u => u.2)⟩

theorem mfd_g_mapsTo (S : Set X) (T : Set E) (hST : ∀ u ∈ e.source, u ∈ S ↔ e u ∈ T) :
    Set.MapsTo (mfd_g e) ((Subtype.val : e.source → X) ⁻¹' Sᶜ) Tᶜ :=
  fun u hu ht => hu ((hST u.1 u.2).mpr ht)

/-- Excision into the chart domain. -/
noncomputable def mfd_psi (S : Set X) (j : ℕ) :
    integralRelativeHomology ((Subtype.val : e.source → X) ⁻¹' Sᶜ) j ⟶
      integralRelativeHomology Sᶜ j :=
  HomologicalComplex.homologyMap
    (integralRelativeMap (⟨Subtype.val, continuous_subtype_val⟩ : C(e.source, X))
      (A := (Subtype.val : e.source → X) ⁻¹' Sᶜ) (B := Sᶜ) (fun _ hb => hb)) j

theorem mfd_psi_isIso (S : Set X) (hS : IsClosed S) (hSs : S ⊆ e.source) (j : ℕ) :
    IsIso (mfd_psi e S j) :=
  integral_open_cover_excision Sᶜ e.source hS.isOpen_compl e.open_source
    (Set.eq_univ_of_forall fun x => (em (x ∈ S)).elim (fun h => Or.inr (hSs h)) Or.inl) j

/-- The chart carried to Euclidean space. -/
noncomputable def mfd_phi (S : Set X) (T : Set E) (hST : ∀ u ∈ e.source, u ∈ S ↔ e u ∈ T)
    (j : ℕ) :
    integralRelativeHomology ((Subtype.val : e.source → X) ⁻¹' Sᶜ) j ⟶
      integralRelativeHomology Tᶜ j :=
  HomologicalComplex.homologyMap (integralRelativeMap (mfd_g e) (mfd_g_mapsTo e S T hST)) j

theorem mfd_phi_isIso (S : Set X) (T : Set E) (hST : ∀ u ∈ e.source, u ∈ S ↔ e u ∈ T)
    (hT : IsClosed T) (hTt : T ⊆ e.target) (j : ℕ) : IsIso (mfd_phi e S T hST j) := by
  let h := e.toHomeomorphSourceTarget
  have hAB : Set.MapsTo h ((Subtype.val : e.source → X) ⁻¹' Sᶜ)
      ((Subtype.val : e.target → E) ⁻¹' Tᶜ) :=
    fun u hu ht => hu ((hST u.1 u.2).mpr ht)
  have hBA : Set.MapsTo h.symm ((Subtype.val : e.target → E) ⁻¹' Tᶜ)
      ((Subtype.val : e.source → X) ⁻¹' Sᶜ) := by
    intro t ht hs
    apply ht
    have h1 := (hST _ (e.map_target t.2)).mp hs
    change e (e.symm t) ∈ T at h1
    rwa [e.right_inv t.2] at h1
  have i1 := OMA.W2.rel_homeo_isIso h _ _ hAB hBA j
  have i2 := integral_open_cover_excision Tᶜ e.target hT.isOpen_compl e.open_target
    (Set.eq_univ_of_forall fun x => (em (x ∈ T)).elim (fun h => Or.inr (hTt h)) Or.inl) j
  have hc := OMA.W2.rel_map_comp (⟨h, h.continuous⟩ : C(e.source, e.target))
    (⟨Subtype.val, continuous_subtype_val⟩ : C(e.target, E)) hAB (fun _ hb => hb) j
  unfold mfd_phi
  rw [mfd_relMap_congr (mfd_g e) ((⟨Subtype.val, continuous_subtype_val⟩ : C(e.target, E)).comp
    ⟨h, h.continuous⟩) (ContinuousMap.ext fun _ => rfl) _ (Set.MapsTo.comp (fun _ hb => hb) hAB) j,
    ← hc]
  infer_instance

theorem mfd_psi_nat (S S' : Set X) (hS : S' ⊆ S) (j : ℕ) :
    CategoryStruct.comp
      (mfd_res ((Subtype.val : e.source → X) ⁻¹' Sᶜ) ((Subtype.val : e.source → X) ⁻¹' S'ᶜ)
        (fun _ hu hu' => hu (hS hu')) j) (mfd_psi e S' j) =
    CategoryStruct.comp (mfd_psi e S j) (mfd_res Sᶜ S'ᶜ (fun _ hu hu' => hu (hS hu')) j) := by
  unfold mfd_res mfd_psi
  exact (OMA.W2.rel_map_comp _ _ _ _ j).trans ((mfd_relMap_congr _ _
    (by exact ContinuousMap.ext fun _ => rfl) _ _ j).trans (OMA.W2.rel_map_comp _ _ _ _ j).symm)

theorem mfd_phi_nat (S S' : Set X) (T T' : Set E) (hST : ∀ u ∈ e.source, u ∈ S ↔ e u ∈ T)
    (hST' : ∀ u ∈ e.source, u ∈ S' ↔ e u ∈ T') (hS : S' ⊆ S) (hT : T' ⊆ T) (j : ℕ) :
    CategoryStruct.comp
      (mfd_res ((Subtype.val : e.source → X) ⁻¹' Sᶜ) ((Subtype.val : e.source → X) ⁻¹' S'ᶜ)
        (fun _ hu hu' => hu (hS hu')) j) (mfd_phi e S' T' hST' j) =
    CategoryStruct.comp (mfd_phi e S T hST j) (mfd_res Tᶜ T'ᶜ (fun _ hu hu' => hu (hT hu')) j) := by
  unfold mfd_res mfd_phi
  exact (OMA.W2.rel_map_comp _ _ _ _ j).trans ((mfd_relMap_congr _ _
    (by exact ContinuousMap.ext fun _ => rfl) _ _ j).trans (OMA.W2.rel_map_comp _ _ _ _ j).symm)

end Chart


section Step1

variable (m : ℕ) {X : Type} [TopologicalSpace X] [T2Space X]
  (e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin (m + 1))))

theorem mfd_image_iff (K : Set X) (hKs : K ⊆ e.source) :
    ∀ u ∈ e.source, u ∈ K ↔ e u ∈ e '' K :=
  fun u hu => ⟨fun h => Set.mem_image_of_mem _ h, fun ⟨_, hv, hev⟩ => e.injOn (hKs hv) hu hev ▸ hv⟩

theorem mfd_single_iff (y : X) (hy : y ∈ e.source) :
    ∀ u ∈ e.source, u ∈ ({y} : Set X) ↔ e u ∈ ({e y} : Set (EuclideanSpace ℝ (Fin (m + 1)))) :=
  fun u hu => ⟨fun h => by rw [Set.mem_singleton_iff] at h ⊢; rw [h],
    fun h => e.injOn hu hy h⟩

theorem mfd_chart_isZero_gt (K : Set X) (hK : IsCompact K) (hKs : K ⊆ e.source) (j : ℕ)
    (hj : m + 1 < j) : IsZero (integralRelativeHomology (Kᶜ) j) := by
  have hKE : IsCompact (e '' K) := hK.image_of_continuousOn (e.continuousOn.mono hKs)
  have hST := mfd_image_iff m e K hKs
  have := mfd_psi_isIso e K hK.isClosed hKs j
  have := mfd_phi_isIso e K (e '' K) hST hKE.isClosed
    (Set.image_subset_iff.mpr fun x hx => e.map_source (hKs hx)) j
  exact ((OMA.W2.euclid_rel_isZero_gt m (e '' K) hKE j hj).of_iso
    (asIso (mfd_phi e K (e '' K) hST j))).of_iso (asIso (mfd_psi e K j)).symm

theorem mfd_chart_eq_zero (K : Set X) (hK : IsCompact K) (hKs : K ⊆ e.source)
    (α : (integralRelativeHomology (Kᶜ) (m + 1) : ModuleCat.{0} Int))
    (h : ∀ x (hx : x ∈ K), (mfd_res Kᶜ ({x} : Set X)ᶜ
      (fun y hy hyx => hy ((Set.mem_singleton_iff.mp hyx : y = x) ▸ hx)) (m + 1)).hom α = 0) :
    α = 0 := by
  have hKE : IsCompact (e '' K) := hK.image_of_continuousOn (e.continuousOn.mono hKs)
  have hST := mfd_image_iff m e K hKs
  have hKt : e '' K ⊆ e.target := Set.image_subset_iff.mpr fun x hx => e.map_source (hKs hx)
  have := mfd_psi_isIso e K hK.isClosed hKs (m + 1)
  have := mfd_phi_isIso e K (e '' K) hST hKE.isClosed hKt (m + 1)
  obtain ⟨β, rfl⟩ := (ModuleCat.epi_iff_surjective (mfd_psi e K (m + 1))).mp inferInstance α
  have hx' : ∀ x (hx : x ∈ K), (mfd_res (e '' K)ᶜ ({e x} : Set _)ᶜ
      (fun _ hu hu' => hu ((Set.singleton_subset_iff.mpr (Set.mem_image_of_mem e hx)) hu'))
      (m + 1)).hom ((mfd_phi e K (e '' K) hST (m + 1)).hom β) = 0 := by
    intro x hx
    have hSx := mfd_single_iff m e x (hKs hx)
    have hsub : ({x} : Set X) ⊆ K := Set.singleton_subset_iff.mpr hx
    have := mfd_psi_isIso e {x} isClosed_singleton (Set.singleton_subset_iff.mpr (hKs hx)) (m + 1)
    have hinj := (ModuleCat.mono_iff_injective (mfd_psi e {x} (m + 1))).mp inferInstance
    have h0 : (mfd_res ((Subtype.val : e.source → X) ⁻¹' Kᶜ)
        ((Subtype.val : e.source → X) ⁻¹' ({x} : Set X)ᶜ)
        (fun _ hu hu' => hu (hsub hu')) (m + 1)).hom β = 0 := by
      apply hinj
      rw [map_zero]
      have h1 := congrArg (fun f => f.hom β) (mfd_psi_nat e K {x} hsub (m + 1))
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1
      rw [h1]
      exact h x hx
    have h2 := congrArg (fun f => f.hom β) (mfd_phi_nat e K {x} (e '' K) {e x} hST hSx hsub
      (Set.singleton_subset_iff.mpr (Set.mem_image_of_mem e hx)) (m + 1))
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h2
    rw [← h2, h0, map_zero]
  have hγ := OMA.W2.euclid_rel_eq_zero m (e '' K) hKE
    ((mfd_phi e K (e '' K) hST (m + 1)).hom β) (fun y hy => by
      obtain ⟨x, hx, rfl⟩ := hy
      exact hx' x hx)
  have hinjφ := (ModuleCat.mono_iff_injective (mfd_phi e K (e '' K) hST (m + 1))).mp inferInstance
  rw [hinjφ (hγ.trans (map_zero _).symm), map_zero]

end Step1

section Step2

/-- The two conclusions of Lemma 3.27, phrased for an open set W (the complement of K). -/
def mfd_Good (m : ℕ) {X : Type} [TopologicalSpace X] (W : Set X) : Prop :=
  (∀ j, m + 1 < j → IsZero (integralRelativeHomology W j)) ∧
  ∀ α : (integralRelativeHomology W (m + 1) : ModuleCat.{0} Int),
    (∀ x (hx : x ∉ W), (mfd_res W ({x} : Set X)ᶜ
      (fun y hy hyx => hx ((Set.mem_singleton_iff.mp hyx : y = x) ▸ hy)) (m + 1)).hom α = 0) →
    α = 0

variable (m : ℕ) {X : Type} [TopologicalSpace X]

theorem mfd_Good_univ : mfd_Good m (Set.univ : Set X) :=
  ⟨fun j _ => OMA.W2.rel_univ_isZero j,
    fun α _ => mfd_eq_zero_of_isZero (OMA.W2.rel_univ_isZero (m + 1)) α⟩

theorem mfd_Good_inter (A B : Set X) (oA : IsOpen A) (oB : IsOpen B) (hA : mfd_Good m A)
    (hB : mfd_Good m B) (hAB : mfd_Good m (A ∪ B)) : mfd_Good m (A ∩ B) := by
  refine ⟨fun j hj => OMA.W2.rel_inter_isZero A B oA oB j (hAB.1 (j + 1) (by omega))
    (hA.1 j hj) (hB.1 j hj), fun α h => ?_⟩
  apply OMA.W2.rel_inter_eq_zero A B oA oB (m + 1) (hAB.1 (m + 1 + 1) (by omega)) α
  · apply hA.2
    intro x hx
    exact (mfd_res_comp_apply (A ∩ B) A ({x} : Set X)ᶜ Set.inter_subset_left _ _ (m + 1) α).trans
      (h x fun hx' => hx hx'.1)
  · apply hB.2
    intro x hx
    exact (mfd_res_comp_apply (A ∩ B) B ({x} : Set X)ᶜ Set.inter_subset_right _ _ (m + 1) α).trans
      (h x fun hx' => hx hx'.2)

variable [T2Space X]

theorem mfd_Good_chart (e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin (m + 1))))
    (K : Set X) (hK : IsCompact K) (hKs : K ⊆ e.source) : mfd_Good m Kᶜ :=
  ⟨mfd_chart_isZero_gt m e K hK hKs, fun α h =>
    mfd_chart_eq_zero m e K hK hKs α (fun x hx => h x (fun h' => h' hx))⟩

theorem mfd_Good_union (e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin (m + 1))))
    (t K : Set X) (ht : IsCompact t) (hts : t ⊆ e.source) (hK : IsClosed K)
    (ih : mfd_Good m Kᶜ) : mfd_Good m (t ∪ K)ᶜ := by
  rw [Set.compl_union]
  apply mfd_Good_inter m _ _ ht.isClosed.isOpen_compl hK.isOpen_compl
    (mfd_Good_chart m e t ht hts) ih
  rw [← Set.compl_inter]
  exact mfd_Good_chart m e _ (ht.inter_right hK) (Set.inter_subset_left.trans hts)

theorem mfd_Good_compact [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) X] (K : Set X)
    (hK : IsCompact K) : mfd_Good m Kᶜ := by
  haveI := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin (m + 1))) X
  have hN : ∀ x : X, ∃ N, N ∈ nhds x ∧
      N ⊆ (chartAt (EuclideanSpace ℝ (Fin (m + 1))) x).source ∧ IsCompact N := fun x => by
    obtain ⟨s, hs, hsub, hc⟩ := local_compact_nhds
      ((chartAt (EuclideanSpace ℝ (Fin (m + 1))) x).open_source.mem_nhds
        (mem_chart_source (EuclideanSpace ℝ (Fin (m + 1))) x))
    exact ⟨s, hs, hsub, hc⟩
  choose N hNn hNs hNc using hN
  obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover N (fun x _ => hNn x)
  have hKeq : K = ⋃ x ∈ t, K ∩ N x := by
    ext y
    simp only [Set.mem_iUnion]
    constructor
    · intro hy
      obtain ⟨x, hx, hyx⟩ := Set.mem_iUnion₂.mp (ht hy)
      exact ⟨x, hx, hy, hyx⟩
    · rintro ⟨x, -, hy, -⟩
      exact hy
  rw [hKeq]
  clear hKeq ht
  classical
  refine Finset.induction_on t ?_ ?_
  · simpa using mfd_Good_univ m (X := X)
  · intro a s _ ih
    rw [Finset.set_biUnion_insert]
    exact mfd_Good_union m (chartAt (EuclideanSpace ℝ (Fin (m + 1))) a) _ _
      (hK.inter_right (hNc a).isClosed) (Set.inter_subset_right.trans (hNs a))
      (isClosed_biUnion_finset fun x _ => hK.isClosed.inter (hNc x).isClosed) ih

end Step2

theorem mfd_rel_isZero_gt (m : ℕ) {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) X] (K : Set X) (hK : IsCompact K) (j : ℕ)
    (hj : m + 1 < j) : IsZero (integralRelativeHomology (Kᶜ) j) :=
  (mfd_Good_compact m K hK).1 j hj

theorem mfd_rel_eq_zero (m : ℕ) {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) X] (K : Set X) (hK : IsCompact K)
    (α : (integralRelativeHomology (Kᶜ) (m + 1) : ModuleCat.{0} Int))
    (h : ∀ x (hx : x ∈ K), (HomologicalComplex.homologyMap (integralRelativeMap
      (ContinuousMap.id X) (A := Kᶜ) (B := ({x} : Set X)ᶜ)
      (fun y hy hyx => hy ((Set.mem_singleton_iff.mp hyx : y = x) ▸ hx))) (m + 1)).hom α = 0) :
    α = 0 :=
  (mfd_Good_compact m K hK).2 α (fun x hx => h x (not_not.mp hx))

theorem mfd_proj_res {X : Type} [TopologicalSpace X] (A B : Set X) (h : A ⊆ B) (n : ℕ) :
    CategoryStruct.comp (integralToRelativeHomology A n) (mfd_res A B h n) =
      integralToRelativeHomology B n := by
  show CategoryStruct.comp (HomologicalComplex.homologyMap (integralRelativeProjection A) n)
    (HomologicalComplex.homologyMap (integralRelativeMap (ContinuousMap.id X) (A := A) (B := B)
      (fun _ hx => h hx)) n) = _
  rw [← HomologicalComplex.homologyMap_comp]
  have hp := integralRelativeMap_projection (ContinuousMap.id X) (A := A) (B := B)
    (fun _ hx => h hx)
  rw [show integralChainsFunctor.map (TopCat.ofHom (ContinuousMap.id X)) = 𝟙 _ from
    CategoryTheory.Functor.map_id _ _, Category.id_comp] at hp
  exact congrArg (fun f => HomologicalComplex.homologyMap f n) hp

theorem mfd_local_iso (m : ℕ) {X : Type} [TopologicalSpace X] [T2Space X]
    (e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin (m + 1)))) (D : Set X)
    (D' : Set (EuclideanSpace ℝ (Fin (m + 1)))) (hD : IsClosed D) (hDs : D ⊆ e.source)
    (hD' : IsCompact D') (hconv : Convex ℝ D') (hD't : D' ⊆ e.target)
    (hST : ∀ u ∈ e.source, u ∈ D ↔ e u ∈ D') (y : X) (hy : y ∈ D) :
    IsIso (mfd_res Dᶜ ({y} : Set X)ᶜ
      (fun z hz hzy => hz ((Set.mem_singleton_iff.mp hzy : z = y) ▸ hy)) (m + 1)) := by
  have hys := hDs hy
  have hSy := mfd_single_iff m e y hys
  have hsub : ({y} : Set X) ⊆ D := Set.singleton_subset_iff.mpr hy
  have hey : e y ∈ D' := (hST y hys).mp hy
  have hsub' : ({e y} : Set _) ⊆ D' := Set.singleton_subset_iff.mpr hey
  have := mfd_psi_isIso e D hD hDs (m + 1)
  have := mfd_psi_isIso e {y} isClosed_singleton (Set.singleton_subset_iff.mpr hys) (m + 1)
  have := mfd_phi_isIso e D D' hST hD'.isClosed hD't (m + 1)
  have := mfd_phi_isIso e {y} {e y} hSy isClosed_singleton
    (Set.singleton_subset_iff.mpr (e.map_source hys)) (m + 1)
  have : IsIso (mfd_res D'ᶜ ({e y} : Set _)ᶜ (fun _ hu hu' => hu (hsub' hu')) (m + 1)) :=
    OMA.ConvexPair.rel_convex_iso D' hD' hconv (e y) hey (m + 1)
  have h1 : IsIso (CategoryStruct.comp
      (mfd_res ((Subtype.val : e.source → X) ⁻¹' Dᶜ)
        ((Subtype.val : e.source → X) ⁻¹' ({y} : Set X)ᶜ) (fun _ hu hu' => hu (hsub hu')) (m + 1))
      (mfd_phi e {y} {e y} hSy (m + 1))) := by
    rw [mfd_phi_nat e D {y} D' {e y} hST hSy hsub hsub' (m + 1)]
    infer_instance
  have : IsIso (mfd_res ((Subtype.val : e.source → X) ⁻¹' Dᶜ)
      ((Subtype.val : e.source → X) ⁻¹' ({y} : Set X)ᶜ) (fun _ hu hu' => hu (hsub hu')) (m + 1)) :=
    IsIso.of_isIso_comp_right _ (mfd_phi e {y} {e y} hSy (m + 1))
  have h2 : IsIso (CategoryStruct.comp (mfd_psi e D (m + 1))
      (mfd_res Dᶜ ({y} : Set X)ᶜ (fun _ hu hu' => hu (hsub hu')) (m + 1))) := by
    rw [← mfd_psi_nat e D {y} hsub (m + 1)]
    infer_instance
  exact IsIso.of_isIso_comp_left (mfd_psi e D (m + 1)) _

theorem mfd_vanishing_isClopen (m : ℕ) {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) X]
    (z : (integralHomology X (m + 1) : ModuleCat.{0} Int)) :
    IsClopen {x : X | (integralToRelativeHomology (({x} : Set X)ᶜ) (m + 1)).hom z = 0} := by
  have key : ∀ x0 : X, ∃ D ∈ nhds x0, ∀ y ∈ D,
      ((integralToRelativeHomology (({y} : Set X)ᶜ) (m + 1)).hom z = 0 ↔
        (integralToRelativeHomology Dᶜ (m + 1)).hom z = 0) := by
    intro x0
    let e := chartAt (EuclideanSpace ℝ (Fin (m + 1))) x0
    have hx0 : x0 ∈ e.source := mem_chart_source _ x0
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp e.open_target (e x0) (e.map_source hx0)
    let D' := Metric.closedBall (e x0) (r / 2)
    have hD't : D' ⊆ e.target :=
      (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball
    let D := e.symm '' D'
    have hD'c : IsCompact D' := isCompact_closedBall _ _
    have hST : ∀ u ∈ e.source, u ∈ D ↔ e u ∈ D' := by
      intro u hu
      constructor
      · rintro ⟨d, hd, rfl⟩
        rwa [e.right_inv (hD't hd)]
      · intro h
        exact ⟨e u, h, e.left_inv hu⟩
    have hDs : D ⊆ e.source := by
      rintro _ ⟨d, hd, rfl⟩
      exact e.map_target (hD't hd)
    have hDc : IsCompact D := hD'c.image_of_continuousOn (e.continuousOn_symm.mono hD't)
    have hDn : D ∈ nhds x0 := by
      apply Filter.mem_of_superset ((e.isOpen_inter_preimage Metric.isOpen_ball).mem_nhds
        ⟨hx0, Metric.mem_ball_self (half_pos hr)⟩)
      rintro u ⟨hu, hub⟩
      exact (hST u hu).mpr (Metric.ball_subset_closedBall hub)
    refine ⟨D, hDn, fun y hy => ?_⟩
    have := mfd_local_iso m e D D' hDc.isClosed hDs hD'c (convex_closedBall _ _) hD't hST y hy
    have hinj := (ModuleCat.mono_iff_injective (mfd_res Dᶜ ({y} : Set X)ᶜ
      (fun z hz hzy => hz ((Set.mem_singleton_iff.mp hzy : z = y) ▸ hy)) (m + 1))).mp
      inferInstance
    have hc := congrArg (fun f => f.hom z) (mfd_proj_res Dᶜ ({y} : Set X)ᶜ
      (fun z hz hzy => hz ((Set.mem_singleton_iff.mp hzy : z = y) ▸ hy)) (m + 1))
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hc
    rw [← hc]
    exact ⟨fun h0 => hinj (h0.trans (map_zero _).symm), fun h0 => by rw [h0, map_zero]⟩
  constructor
  · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨D, hD, hDy⟩ := key x
    have hxD : x ∈ D := mem_of_mem_nhds hD
    exact Filter.mem_of_superset hD (fun y hy hy0 => hx ((hDy x hxD).mpr ((hDy y hy).mp hy0)))
  · rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨D, hD, hDy⟩ := key x
    have hxD : x ∈ D := mem_of_mem_nhds hD
    exact Filter.mem_of_superset hD (fun y hy => (hDy y hy).mpr ((hDy x hxD).mp hx))

end OMA.W2

/- Proposition 3.29 of Hatcher (group F). -/

open CategoryTheory Limits Poincare.Topology
open scoped ContinuousMap

namespace OMA.W2

theorem final_empty_isIso {Y : Type} [TopologicalSpace Y] (A : Set Y) (h : A = ∅) (j : ℕ) :
    IsIso (integralToRelativeHomology A j) := by
  subst h
  exact OMA.W2.rel_empty_isIso j

theorem final_support_mono {X : Type} [TopologicalSpace X] (U V : Set X) (hU : IsOpen U)
    (hV : IsOpen V) (hUV : Disjoint U V) (k : ℕ)
    (hW : IsZero (integralRelativeHomology (U ∪ V) (k + 1))) :
    Mono (HomologicalComplex.homologyMap
      (CategoryStruct.comp (integralSubspaceChains U) (integralRelativeProjection V)) k) := by
  let W := U ∪ V
  let V' : Set ↥W := (Subtype.val : ↥W → X) ⁻¹' V
  let U' : Set ↥W := (Subtype.val : ↥W → X) ⁻¹' U
  have hm1 := OMA.TripleSeq.rel_triple_mono V W Set.subset_union_right k hW
  have hcov : V' ∪ U' = Set.univ := by
    ext a
    simp only [V', U', Set.mem_union, Set.mem_preimage, Set.mem_univ, iff_true]
    rcases a.2 with h | h
    · exact Or.inr h
    · exact Or.inl h
  have hi2 := integral_open_cover_excision V' U' (hV.preimage continuous_subtype_val)
    (hU.preimage continuous_subtype_val) hcov k
  have hempty : (Subtype.val : ↥U' → ↥W) ⁻¹' V' = ∅ := by
    ext a
    simp only [V', Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
    exact fun h => Set.disjoint_left.mp hUV a.2 h
  have hi3 := final_empty_isIso _ hempty k
  let e : TopCat.of ↥U ≅ TopCat.of ↥U' :=
    { hom := TopCat.ofHom ⟨fun u => ⟨⟨u.1, Or.inl u.2⟩, u.2⟩, by fun_prop⟩
      inv := TopCat.ofHom ⟨fun a => ⟨a.1.1, a.2⟩, by fun_prop⟩ }
  have hi4 : IsIso (HomologicalComplex.homologyMap (integralChainsFunctor.map e.hom) k) :=
    Iso.isIso_hom ((HomologicalComplex.homologyFunctor _ _ k).mapIso (integralChainsFunctor.mapIso e))
  have h1 := integralRelativeMap_projection (⟨Subtype.val, continuous_subtype_val⟩ : C(↥U', ↥W))
    (A := (Subtype.val : ↥U' → ↥W) ⁻¹' V') (B := V') (fun _ hb => hb)
  have h2 := integralRelativeMap_projection (⟨Subtype.val, continuous_subtype_val⟩ : C(↥W, X))
    (A := (Subtype.val : ↥W → X) ⁻¹' V) (B := V) (fun _ h => h)
  have key : CategoryStruct.comp (integralSubspaceChains U) (integralRelativeProjection V) =
      CategoryStruct.comp (integralChainsFunctor.map e.hom)
        (CategoryStruct.comp (integralRelativeProjection ((Subtype.val : ↥U' → ↥W) ⁻¹' V'))
          (CategoryStruct.comp
            (integralRelativeMap (⟨Subtype.val, continuous_subtype_val⟩ : C(↥U', ↥W))
              (A := (Subtype.val : ↥U' → ↥W) ⁻¹' V') (B := V') (fun _ hb => hb))
            (integralRelativeMap (⟨Subtype.val, continuous_subtype_val⟩ : C(↥W, X))
              (A := (Subtype.val : ↥W → X) ⁻¹' V) (B := V) (fun _ h => h)))) := by
    rw [← Category.assoc (integralRelativeProjection _), h1, Category.assoc, h2,
      ← Category.assoc, ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
    rfl
  rw [key, HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp,
    HomologicalComplex.homologyMap_comp]
  infer_instance


theorem final_proj_relmap {X : Type} [TopologicalSpace X] (A B : Set X)
    (hf : Set.MapsTo (ContinuousMap.id X) A B) (j : ℕ)
    (z : (integralHomology X j : ModuleCat.{0} Int)) :
    (HomologicalComplex.homologyMap (integralRelativeMap (ContinuousMap.id X) (A := A) (B := B) hf)
      j).hom ((integralToRelativeHomology A j).hom z) = (integralToRelativeHomology B j).hom z := by
  rw [← ModuleCat.comp_apply, ← HomologicalComplex.homologyMap_comp, integralRelativeMap_projection]
  change (HomologicalComplex.homologyMap (CategoryStruct.comp
    (integralChainsFunctor.map (𝟙 (TopCat.of X))) (integralRelativeProjection B)) j).hom z = _
  rw [CategoryTheory.Functor.map_id, Category.id_comp]

theorem final_vanish_of_subset {X : Type} [TopologicalSpace X] (U A : Set X) (h : U ⊆ A) (j : ℕ)
    (zU : (integralHomology U j : ModuleCat.{0} Int)) :
    (integralToRelativeHomology A j).hom
      ((HomologicalComplex.homologyMap (integralSubspaceChains U) j).hom zU) = 0 := by
  have h0 : CategoryStruct.comp (integralSubspaceChains U) (integralRelativeProjection A) = 0 := by
    have e : integralSubspaceChains U = CategoryStruct.comp
        (integralChainsFunctor.map (TopCat.ofHom ⟨fun u : U => (⟨u.1, h u.2⟩ : A), by fun_prop⟩))
        (integralSubspaceChains A) := by
      simp only [integralSubspaceChains, ← Functor.map_comp]
      rfl
    rw [e, Category.assoc, cokernel.condition, comp_zero]
  rw [← ModuleCat.comp_apply, ← HomologicalComplex.homologyMap_comp, h0,
    HomologicalComplex.homologyMap_zero]
  rfl

theorem mfd_noncompact_isZero (m : ℕ) {N : Type} [TopologicalSpace N] [T2Space N]
    [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) N]
    (hN : ∀ x : N, ¬ IsCompact (connectedComponent x)) (k : ℕ) (hk : m + 1 ≤ k) :
    IsZero (integralHomology N k) := by
  have : LocallyCompactSpace N :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin (m + 1))) N
  have hall : ∀ z : (integralHomology N k : ModuleCat.{0} Int), z = 0 := by
    intro z
    obtain ⟨U, hU, hcl, zU, hzU⟩ := OMA.CompactSupport.homology_compact_support k z
    set Kbar := closure U with hKbar
    set V := Kbarᶜ with hVdef
    have hV : IsOpen V := isClosed_closure.isOpen_compl
    have hUV : Disjoint U V := Set.disjoint_compl_right_iff_subset.mpr subset_closure
    have hbd : IsCompact (U ∪ V)ᶜ := by
      refine hcl.of_isClosed_subset (hU.union hV).isClosed_compl ?_
      intro x hx
      by_contra hxK
      exact hx (Or.inr hxK)
    have hW : IsZero (integralRelativeHomology (U ∪ V) (k + 1)) := by
      have := OMA.W2.mfd_rel_isZero_gt m _ hbd (k + 1) (by omega)
      rwa [compl_compl] at this
    have hmono := final_support_mono U V hU hV hUV k hW
    have hinj : Function.Injective (HomologicalComplex.homologyMap
        (CategoryStruct.comp (integralSubspaceChains U) (integralRelativeProjection V)) k).hom :=
      (ModuleCat.mono_iff_injective _).mp hmono
    have hφ : (HomologicalComplex.homologyMap
        (CategoryStruct.comp (integralSubspaceChains U) (integralRelativeProjection V)) k).hom zU =
        (integralToRelativeHomology V k).hom z := by
      rw [← hzU, HomologicalComplex.homologyMap_comp]
      rfl
    suffices hζ : (integralToRelativeHomology V k).hom z = 0 by
      have h0 : zU = 0 := hinj (hφ.trans (hζ.trans (map_zero _).symm))
      rw [← hzU, h0, map_zero]
    rcases Nat.lt_or_eq_of_le hk with hlt | heq
    · have hZ := OMA.W2.mfd_rel_isZero_gt m Kbar hcl k hlt
      rw [hZ.eq_of_tgt (integralToRelativeHomology V k) 0]
      rfl
    · subst heq
      refine OMA.W2.mfd_rel_eq_zero m Kbar hcl _ (fun x hx => ?_)
      refine (final_proj_relmap Kbarᶜ ({x} : Set N)ᶜ _ (m + 1) z).trans ?_
      have hZ := OMA.W2.mfd_vanishing_isClopen m z
      have hout : ∀ y : N, y ∉ Kbar →
          y ∈ {x : N | (integralToRelativeHomology (({x} : Set N)ᶜ) (m + 1)).hom z = 0} := by
        intro y hy
        show (integralToRelativeHomology (({y} : Set N)ᶜ) (m + 1)).hom z = 0
        rw [← hzU]
        refine final_vanish_of_subset U _ ?_ _ zU
        intro u hu hyu
        rw [Set.mem_singleton_iff] at hyu
        exact hy (hyu ▸ subset_closure hu)
      have hnot : ¬ connectedComponent x ⊆ Kbar := fun hsub =>
        hN x (hcl.of_isClosed_subset isClosed_connectedComponent hsub)
      obtain ⟨y, hyC, hyK⟩ := Set.not_subset.mp hnot
      have hyZ := hout y hyK
      have hsub := hZ.connectedComponent_subset hyZ
      rw [← connectedComponent_eq hyC] at hsub
      exact hsub mem_connectedComponent
  have : Subsingleton (integralHomology N k : ModuleCat.{0} Int) :=
    ⟨fun a b => by rw [hall a, hall b]⟩
  exact ModuleCat.isZero_of_subsingleton _

end OMA.W2

theorem OMA.W2.h2_statement : ∀ (n : ℕ), 1 ≤ n → ∀ (N : Type) [TopologicalSpace N] [T2Space N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N],
    (∀ x : N, ¬ IsCompact (connectedComponent x)) →
    ∀ k : ℕ, n ≤ k →
      IsZero (((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat k).obj
        (AddCommGrpCat.of ℤ)).obj (TopCat.of N)) := by
  intro n hn N _ _ _ hN k hk
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hz := OMA.W2.mfd_noncompact_isZero m hN k hk
  exact (IntegralComparison.U.map_isZero hz).of_iso (IntegralComparison.homologyIso (TopCat.of N) k)

open CategoryTheory Limits Poincare.Topology
namespace OMA.H3

section AGlue

variable {X : Type} [TopologicalSpace X] (A B : Set X)

/-- The inclusion of A into A ∪ B, as subspaces. -/
def a_incl : C(↥A, ↥(A ∪ B)) := ⟨fun x => ⟨x.1, Or.inl x.2⟩, by fun_prop⟩

theorem a_incl_mapsTo : Set.MapsTo (a_incl A B) ((Subtype.val : ↥A → X) ⁻¹' (A ∩ B))
    ((Subtype.val : ↥(A ∪ B) → X) ⁻¹' B) := fun _ hx => hx.2

/-- The map from the triple (X, A, A ∩ B) to the triple (X, A ∪ B, B). -/
noncomputable def a_phi :
    ShortComplex.mk
      (integralRelativeMap (⟨Subtype.val, continuous_subtype_val⟩ : C(↥A, X))
        (A := (Subtype.val : ↥A → X) ⁻¹' (A ∩ B)) (B := A ∩ B) (fun _ h => h))
      (integralRelativeMap (ContinuousMap.id X) (A := A ∩ B) (B := A) Set.inter_subset_left)
      (OMA.TripleSeq.rel_triple_comp_zero (A ∩ B) A Set.inter_subset_left) ⟶
    ShortComplex.mk
      (integralRelativeMap (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(A ∪ B), X))
        (A := (Subtype.val : ↥(A ∪ B) → X) ⁻¹' B) (B := B) (fun _ h => h))
      (integralRelativeMap (ContinuousMap.id X) (A := B) (B := A ∪ B) Set.subset_union_right)
      (OMA.TripleSeq.rel_triple_comp_zero B (A ∪ B) Set.subset_union_right) where
  τ₁ := integralRelativeMap (a_incl A B) (a_incl_mapsTo A B)
  τ₂ := integralRelativeMap (ContinuousMap.id X) (A := A ∩ B) (B := B) Set.inter_subset_right
  τ₃ := integralRelativeMap (ContinuousMap.id X) (A := A) (B := A ∪ B) Set.subset_union_left
  comm₁₂ := by
    dsimp only
    erw [OMA.W2.rel_chain_comp, OMA.W2.rel_chain_comp]
    exact OMA.W2.rel_map_congr _ _ (by ext; rfl)
  comm₂₃ := by
    dsimp only
    erw [OMA.W2.rel_chain_comp, OMA.W2.rel_chain_comp]

theorem a_tau1_isIso (hA : IsOpen A) (hB : IsOpen B) (j : ℕ) :
    IsIso (HomologicalComplex.homologyMap
      (integralRelativeMap (a_incl A B) (a_incl_mapsTo A B)) j) := by
  have hP := OMA.W2.rel_homeo_isIso (OMA.W2.overA A B).symm _ _
    (OMA.W2.overA_symm_mapsTo A B) (OMA.W2.overA_mapsTo A B) j
  have hE := integral_open_cover_excision ((Subtype.val : ↥(A ∪ B) → X) ⁻¹' B)
    ((Subtype.val : ↥(A ∪ B) → X) ⁻¹' A) (hB.preimage continuous_subtype_val)
    (hA.preimage continuous_subtype_val) (OMA.W2.cover_univ A B) j
  have key := OMA.W2.rel_map_comp
    (⟨(OMA.W2.overA A B).symm, (OMA.W2.overA A B).symm.continuous⟩ : C(↥A, _))
    (⟨Subtype.val, continuous_subtype_val⟩ :
      C(↥((Subtype.val : ↥(A ∪ B) → X) ⁻¹' A), ↥(A ∪ B)))
    (OMA.W2.overA_symm_mapsTo A B)
    (C := (Subtype.val : ↥(A ∪ B) → X) ⁻¹' B) (fun _ hb => hb) j
  have h2 : HomologicalComplex.homologyMap
      (integralRelativeMap (a_incl A B) (a_incl_mapsTo A B)) j =
      CategoryStruct.comp
        (HomologicalComplex.homologyMap (integralRelativeMap
          (⟨(OMA.W2.overA A B).symm, (OMA.W2.overA A B).symm.continuous⟩ : C(↥A, _))
          (OMA.W2.overA_symm_mapsTo A B)) j)
        (HomologicalComplex.homologyMap (integralRelativeMap
          (⟨Subtype.val, continuous_subtype_val⟩ :
            C(↥((Subtype.val : ↥(A ∪ B) → X) ⁻¹' A), ↥(A ∪ B)))
          (A := (Subtype.val : ↥((Subtype.val : ↥(A ∪ B) → X) ⁻¹' A) → ↥(A ∪ B)) ⁻¹'
            ((Subtype.val : ↥(A ∪ B) → X) ⁻¹' B))
          (B := (Subtype.val : ↥(A ∪ B) → X) ⁻¹' B) (fun _ hb => hb)) j) := by
    rw [key]
    exact congrArg (fun f => HomologicalComplex.homologyMap f j)
      (OMA.W2.rel_map_congr _ _ (by ext; rfl))
  rw [h2]
  infer_instance

end AGlue

theorem mv_glue {X : Type} [TopologicalSpace X] (A B : Set X) (hA : IsOpen A) (hB : IsOpen B)
    (j : ℕ) (a : (integralRelativeHomology A j : ModuleCat.{0} Int))
    (b : (integralRelativeHomology B j : ModuleCat.{0} Int))
    (h : (OMA.W2.mfd_res A (A ∪ B) Set.subset_union_left j).hom a =
      (OMA.W2.mfd_res B (A ∪ B) Set.subset_union_right j).hom b) :
    ∃ c : (integralRelativeHomology (A ∩ B) j : ModuleCat.{0} Int),
      (OMA.W2.mfd_res (A ∩ B) A Set.inter_subset_left j).hom c = a ∧
      (OMA.W2.mfd_res (A ∩ B) B Set.inter_subset_right j).hom c = b := by
  have hS1 := OMA.TripleSeq.rel_triple_shortExact (A ∩ B) A Set.inter_subset_left
  have hS2 := OMA.TripleSeq.rel_triple_shortExact B (A ∪ B) Set.subset_union_right
  let φ := a_phi A B
  have hτ1 := a_tau1_isIso A B hA hB
  -- Step 1: a comes from some c0.
  have step1 : ∃ c0 : (integralRelativeHomology (A ∩ B) j : ModuleCat.{0} Int),
      (OMA.W2.mfd_res (A ∩ B) A Set.inter_subset_left j).hom c0 = a := by
    cases j with
    | zero =>
      have hep : Epi (HomologicalComplex.homologyMap
          (integralRelativeMap (ContinuousMap.id X) (A := A ∩ B) (B := A)
            Set.inter_subset_left) 0) := by
        have : Epi (integralRelativeMap (ContinuousMap.id X) (A := A ∩ B) (B := A)
            Set.inter_subset_left) := hS1.epi_g
        exact HomologicalComplex.epi_homologyMap_of_epi_of_not_rel _ 0
          (fun k hk => by simp at hk)
      exact (ModuleCat.epi_iff_surjective _).mp hep a
    | succ k =>
      have hnat := HomologicalComplex.HomologySequence.δ_naturality φ hS1 hS2 (k + 1) k rfl
      have hz : (hS1.δ (k + 1) k rfl).hom a = 0 := by
        have e1 := congrArg (fun f => f.hom a) hnat
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at e1
        have e2 : (HomologicalComplex.homologyMap φ.τ₃ (k + 1)).hom a =
            (HomologicalComplex.homologyMap
              (integralRelativeMap (ContinuousMap.id X) (A := B) (B := A ∪ B)
                Set.subset_union_right) (k + 1)).hom b := h
        rw [e2] at e1
        have e3 := congrArg (fun f => f.hom b) (hS2.comp_δ (k + 1) k rfl)
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at e3
        erw [e3] at e1
        have hinj := (ModuleCat.mono_iff_injective _).mp
          (@IsIso.mono_of_iso _ _ _ _ _ (hτ1 k))
        exact hinj (e1.trans (map_zero _).symm)
      exact (ShortComplex.moduleCat_exact_iff _).mp (hS1.homology_exact₃ (k + 1) k rfl) a hz
  obtain ⟨c0, hc0⟩ := step1
  -- Step 2: b minus the restriction of c0 dies in (X, A ∪ B).
  have hd : (HomologicalComplex.homologyMap
      (integralRelativeMap (ContinuousMap.id X) (A := B) (B := A ∪ B)
        Set.subset_union_right) j).hom
      (b - (OMA.W2.mfd_res (A ∩ B) B Set.inter_subset_right j).hom c0) = 0 := by
    rw [map_sub]
    change (OMA.W2.mfd_res B (A ∪ B) Set.subset_union_right j).hom b -
      (OMA.W2.mfd_res B (A ∪ B) Set.subset_union_right j).hom
        ((OMA.W2.mfd_res (A ∩ B) B Set.inter_subset_right j).hom c0) = 0
    rw [OMA.W2.mfd_res_comp_apply _ _ _ _ _ (Set.inter_subset_left.trans
      Set.subset_union_left), ← h, ← hc0, OMA.W2.mfd_res_comp_apply (A ∩ B) A (A ∪ B) _ _
      (Set.inter_subset_left.trans Set.subset_union_left), sub_self]
  obtain ⟨e, he⟩ := (ShortComplex.moduleCat_exact_iff _).mp (hS2.homology_exact₂ j) _ hd
  obtain ⟨e', he'⟩ := (ModuleCat.epi_iff_surjective _).mp
    (@IsIso.epi_of_iso _ _ _ _ _ (hτ1 j)) e
  refine ⟨c0 + (HomologicalComplex.homologyMap
    (integralRelativeMap (⟨Subtype.val, continuous_subtype_val⟩ : C(↥A, X))
      (A := (Subtype.val : ↥A → X) ⁻¹' (A ∩ B)) (B := A ∩ B) (fun _ h => h)) j).hom e', ?_, ?_⟩
  · rw [map_add, hc0]
    have z2 : CategoryStruct.comp
        (integralRelativeMap (⟨Subtype.val, continuous_subtype_val⟩ : C(↥A, X))
          (A := (Subtype.val : ↥A → X) ⁻¹' (A ∩ B)) (B := A ∩ B) (fun _ h => h))
        (integralRelativeMap (ContinuousMap.id X) (A := A ∩ B) (B := A)
          Set.inter_subset_left) = 0 :=
      OMA.TripleSeq.rel_triple_comp_zero (A ∩ B) A Set.inter_subset_left
    have z3 := congrArg (fun f => ModuleCat.Hom.hom (HomologicalComplex.homologyMap f j) e') z2
    simp only [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_zero,
      ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply] at z3
    erw [z3]
    simp
  · rw [map_add]
    have z := congrArg (fun f => ModuleCat.Hom.hom (HomologicalComplex.homologyMap f j) e') φ.comm₁₂
    simp only [HomologicalComplex.homologyMap_comp, ModuleCat.hom_comp,
      LinearMap.comp_apply] at z
    erw [← z]
    erw [he', he]
    abel

end OMA.H3

open CategoryTheory Limits Poincare.Topology
open scoped ContinuousMap

namespace OMA.H3

/-- Local homology of a contractible ball modulo its punctured part. -/
noncomputable def b_ball_iso {Y : Type} [TopologicalSpace Y] [ContractibleSpace Y] (AB : Set Y)
    (m : ℕ) (e : AB ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    integralRelativeHomology AB (m + 1) ≅ integralCoefficient := by
  have S := integralPairSequence_shortExact AB
  cases m with
  | zero =>
    let : Mono (S.δ 1 0 rfl) :=
      S.mono_δ 1 0 rfl (integral_contractible_homology_isZero Y 1 (by omega))
    let eK : integralRelativeHomology AB 1 ≅
        kernel (HomologicalComplex.homologyMap (integralSubspaceChains AB) 0) :=
      (S.homology_exact₁ 1 0 rfl).fIsKernel.conePointUniqueUpToIso (limit.isLimit _)
    let iAB : C(AB, Y) := ⟨Subtype.val, continuous_subtype_val⟩
    let eKernelB := integralHomologyZeroMapKernelIso iAB
    let eH0 := integralHomologyIsoOfHomotopyEquiv e 0
    let eKernelS :
        kernel (integralHomologyZeroAugmentation AB) ≅
          kernel (integralHomologyZeroAugmentation
            (Metric.sphere (0 : EuclideanSpace Real (Fin 1)) 1)) := by
      apply kernel.mapIso (integralHomologyZeroAugmentation AB)
        (integralHomologyZeroAugmentation
        (Metric.sphere (0 : EuclideanSpace Real (Fin 1)) 1)) eH0 (Iso.refl _)
      change (CategoryStruct.comp (integralHomologyZeroAugmentation AB) (𝟙 _)) = _
      rw [Category.comp_id]
      exact (integralHomologyZeroAugmentation_natural e.toFun).symm
    exact eK ≪≫ eKernelB ≪≫ eKernelS ≪≫ integralZeroSphereAugmentationKernelIso
  | succ k =>
    exact S.δIso (k + 2) (k + 1) rfl
      (integral_contractible_homology_isZero Y (k + 2) (by omega))
      (integral_contractible_homology_isZero Y (k + 1) (by omega)) ≪≫
      integralHomologyIsoOfHomotopyEquiv e (k + 1) ≪≫ SphereTop.sphereIso k

theorem local_cyclic (m : ℕ) {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) X] (x : X) :
    Nonempty (integralRelativeHomology (({x} : Set X)ᶜ) (m + 1) ≅ integralCoefficient) := by
  obtain ⟨B, hB, hpB, hBc, ⟨e⟩⟩ := OMA.ChartBall.exists_chart_ball (m + 1) X x
  have hA : IsOpen (({x} : Set X)ᶜ) := isOpen_compl_singleton
  have hcover : (({x} : Set X)ᶜ) ∪ B = Set.univ := by
    ext y
    by_cases hy : y = x
    · subst hy
      simp [hpB]
    · simp [hy]
  have := integral_open_cover_excision (({x} : Set X)ᶜ) B hA hB hcover (m + 1)
  have : ContractibleSpace B := hBc
  exact ⟨(asIso (HomologicalComplex.homologyMap
    (integralRelativeMap (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
      (A := (Subtype.val : B → X) ⁻¹' (({x} : Set X)ᶜ)) (B := (({x} : Set X)ᶜ))
      (fun _ hb => hb)) (m + 1))).symm ≪≫ b_ball_iso _ m e⟩

end OMA.H3

open CategoryTheory Limits Poincare.Topology

namespace OMA.H3

theorem c_key (m : ℕ) {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) X]
    (z : (integralHomology X (m + 1) : ModuleCat.{0} Int)) (d : ℤ) (x0 : X) :
    ∃ D : Set X, IsCompact D ∧ D ∈ nhds x0 ∧ ∀ y ∈ D,
      ((∃ h : (integralRelativeHomology (({y} : Set X)ᶜ) (m + 1) : ModuleCat.{0} Int),
        (integralToRelativeHomology (({y} : Set X)ᶜ) (m + 1)).hom z = d • h) ↔
       (∃ h : (integralRelativeHomology (Dᶜ) (m + 1) : ModuleCat.{0} Int),
        (integralToRelativeHomology (Dᶜ) (m + 1)).hom z = d • h)) := by
  let e := chartAt (EuclideanSpace ℝ (Fin (m + 1))) x0
  have hx0 : x0 ∈ e.source := mem_chart_source _ x0
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp e.open_target (e x0) (e.map_source hx0)
  let D' := Metric.closedBall (e x0) (r / 2)
  have hD't : D' ⊆ e.target :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball
  let D := e.symm '' D'
  have hD'c : IsCompact D' := isCompact_closedBall _ _
  have hST : ∀ u ∈ e.source, u ∈ D ↔ e u ∈ D' := by
    intro u hu
    constructor
    · rintro ⟨d, hd, rfl⟩
      rwa [e.right_inv (hD't hd)]
    · intro h
      exact ⟨e u, h, e.left_inv hu⟩
  have hDs : D ⊆ e.source := by
    rintro _ ⟨d, hd, rfl⟩
    exact e.map_target (hD't hd)
  have hDc : IsCompact D := hD'c.image_of_continuousOn (e.continuousOn_symm.mono hD't)
  have hDn : D ∈ nhds x0 := by
    apply Filter.mem_of_superset ((e.isOpen_inter_preimage Metric.isOpen_ball).mem_nhds
      ⟨hx0, Metric.mem_ball_self (half_pos hr)⟩)
    rintro u ⟨hu, hub⟩
    exact (hST u hu).mpr (Metric.ball_subset_closedBall hub)
  refine ⟨D, hDc, hDn, fun y hy => ?_⟩
  have := OMA.W2.mfd_local_iso m e D D' hDc.isClosed hDs hD'c (convex_closedBall _ _) hD't hST y hy
  have hinj := (ModuleCat.mono_iff_injective (OMA.W2.mfd_res Dᶜ ({y} : Set X)ᶜ
    (fun z hz hzy => hz ((Set.mem_singleton_iff.mp hzy : z = y) ▸ hy)) (m + 1))).mp
    inferInstance
  have hsurj := (ModuleCat.epi_iff_surjective (OMA.W2.mfd_res Dᶜ ({y} : Set X)ᶜ
    (fun z hz hzy => hz ((Set.mem_singleton_iff.mp hzy : z = y) ▸ hy)) (m + 1))).mp
    inferInstance
  have hc := congrArg (fun f => f.hom z) (OMA.W2.mfd_proj_res Dᶜ ({y} : Set X)ᶜ
    (fun z hz hzy => hz ((Set.mem_singleton_iff.mp hzy : z = y) ▸ hy)) (m + 1))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hc
  rw [← hc]
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨k', rfl⟩ := hsurj k
    exact ⟨k', hinj (hk.trans (map_zsmul _ d k').symm)⟩
  · rintro ⟨h, hh⟩
    exact ⟨_, by rw [hh, map_zsmul]⟩


theorem div_nhds (m : ℕ) {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) X]
    (z : (integralHomology X (m + 1) : ModuleCat.{0} Int)) (d : ℤ) (x : X)
    (hx : ∃ h : (integralRelativeHomology (({x} : Set X)ᶜ) (m + 1) : ModuleCat.{0} Int),
      (integralToRelativeHomology (({x} : Set X)ᶜ) (m + 1)).hom z = d • h) :
    ∃ D : Set X, IsCompact D ∧ D ∈ nhds x ∧
      ∃ h : (integralRelativeHomology (Dᶜ) (m + 1) : ModuleCat.{0} Int),
        (integralToRelativeHomology (Dᶜ) (m + 1)).hom z = d • h := by
  obtain ⟨D, hDc, hDn, hD⟩ := c_key m z d x
  exact ⟨D, hDc, hDn, (hD x (mem_of_mem_nhds hDn)).mp hx⟩

theorem div_isClopen (m : ℕ) {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) X]
    (z : (integralHomology X (m + 1) : ModuleCat.{0} Int)) (d : ℤ) :
    IsClopen {x : X | ∃ h : (integralRelativeHomology (({x} : Set X)ᶜ) (m + 1) : ModuleCat.{0} Int),
      (integralToRelativeHomology (({x} : Set X)ᶜ) (m + 1)).hom z = d • h} := by
  constructor
  · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨D, -, hD, hDy⟩ := c_key m z d x
    have hxD : x ∈ D := mem_of_mem_nhds hD
    exact Filter.mem_of_superset hD (fun y hy hy0 => hx ((hDy x hxD).mpr ((hDy y hy).mp hy0)))
  · rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨D, -, hD, hDy⟩ := c_key m z d x
    have hxD : x ∈ D := mem_of_mem_nhds hD
    exact Filter.mem_of_superset hD (fun y hy => (hDy y hy).mpr ((hDy x hxD).mp hx))

end OMA.H3

open CategoryTheory Limits Poincare.Topology
namespace OMA.H3

theorem t_pt_sub {M : Type} {S : Set M} {x : M} (hx : x ∉ S) : S ⊆ ({x} : Set M)ᶜ :=
  fun _ hy hyx => hx ((Set.mem_singleton_iff.mp hyx) ▸ hy)

theorem t_res_toR {M : Type} [TopologicalSpace M] (A B : Set M) (h : A ⊆ B) (j : ℕ)
    (z : (integralHomology M j : ModuleCat.{0} Int)) :
    (OMA.W2.mfd_res A B h j).hom ((integralToRelativeHomology A j).hom z) =
      (integralToRelativeHomology B j).hom z := by
  have := congrArg (fun f => f.hom z) (OMA.W2.mfd_proj_res A B h j)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at this
  exact this

theorem t_zero (m : ℕ) {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) M] (S : Set M) (hS : IsCompact Sᶜ)
    (β : (integralRelativeHomology S (m + 1) : ModuleCat.{0} Int))
    (h : ∀ x (hx : x ∉ S), (OMA.W2.mfd_res S ({x} : Set M)ᶜ (t_pt_sub hx) (m + 1)).hom β = 0) :
    β = 0 := by
  obtain ⟨K, hK, rfl⟩ : ∃ K : Set M, IsCompact K ∧ S = Kᶜ := ⟨Sᶜ, hS, (compl_compl S).symm⟩
  exact OMA.W2.mfd_rel_eq_zero m K hK β (fun x hx => h x (fun h' => h' hx))

theorem t_tf (m : ℕ) {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) M] (S : Set M) (hS : IsCompact Sᶜ)
    (d : ℤ) (hd : d ≠ 0) (β : (integralRelativeHomology S (m + 1) : ModuleCat.{0} Int))
    (h : d • β = 0) : β = 0 := by
  refine t_zero m S hS β (fun x hx => ?_)
  obtain ⟨φ⟩ := OMA.H3.local_cyclic m x
  have h1 : d • (OMA.W2.mfd_res S ({x} : Set M)ᶜ (t_pt_sub hx) (m + 1)).hom β = 0 := by
    rw [← map_zsmul, h, map_zero]
  have h2 : d • φ.hom.hom ((OMA.W2.mfd_res S ({x} : Set M)ᶜ (t_pt_sub hx) (m + 1)).hom β) = 0 := by
    rw [← map_zsmul, h1, map_zero]
  have h3 : φ.hom.hom ((OMA.W2.mfd_res S ({x} : Set M)ᶜ (t_pt_sub hx) (m + 1)).hom β) = 0 := by
    apply ULift.ext
    have := congrArg ULift.down h2
    simp only [ULift.smul_down, ULift.zero_down, smul_eq_mul] at this ⊢
    exact (mul_eq_zero.mp this).resolve_left hd
  exact (ModuleCat.mono_iff_injective φ.hom).mp inferInstance (h3.trans (map_zero _).symm)

def t_Q (m : ℕ) {M : Type} [TopologicalSpace M]
    (α : (integralHomology M (m + 1) : ModuleCat.{0} Int)) (d : ℤ) (S : Set M) : Prop :=
  ∃ h : (integralRelativeHomology S (m + 1) : ModuleCat.{0} Int),
    (integralToRelativeHomology S (m + 1)).hom α = d • h

theorem t_step (m : ℕ) {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) M]
    (α : (integralHomology M (m + 1) : ModuleCat.{0} Int)) (d : ℤ) (hd : d ≠ 0)
    (S T : Set M) (hS : IsCompact Sᶜ) (hT : IsCompact Tᶜ)
    (qS : t_Q m α d S) (qT : t_Q m α d T) : t_Q m α d (S ∩ T) := by
  obtain ⟨h1, e1⟩ := qS
  obtain ⟨h2, e2⟩ := qT
  have hSo : IsOpen S := by simpa using hS.isClosed.isOpen_compl
  have hTo : IsOpen T := by simpa using hT.isClosed.isOpen_compl
  have hU : IsCompact (S ∪ T)ᶜ := by rw [Set.compl_union]; exact hS.inter_right hT.isClosed
  have hI : IsCompact (S ∩ T)ᶜ := by rw [Set.compl_inter]; exact hS.union hT
  have heq : (OMA.W2.mfd_res S (S ∪ T) Set.subset_union_left (m + 1)).hom h1 =
      (OMA.W2.mfd_res T (S ∪ T) Set.subset_union_right (m + 1)).hom h2 := by
    rw [← sub_eq_zero]
    apply t_tf m (S ∪ T) hU d hd
    rw [zsmul_sub, ← map_zsmul, ← map_zsmul, ← e1, ← e2, t_res_toR, t_res_toR, sub_self]
  obtain ⟨c, hc1, hc2⟩ := OMA.H3.mv_glue S T hSo hTo (m + 1) h1 h2 heq
  refine ⟨c, ?_⟩
  rw [← sub_eq_zero]
  apply t_zero m (S ∩ T) hI
  intro x hx
  rw [map_sub, map_zsmul, t_res_toR, sub_eq_zero]
  by_cases hxS : x ∈ S
  · have hxT : x ∉ T := fun h => hx ⟨hxS, h⟩
    rw [← OMA.W2.mfd_res_comp_apply (S ∩ T) T ({x} : Set M)ᶜ Set.inter_subset_right
      (t_pt_sub hxT) _ (m + 1) c, hc2, ← map_zsmul, ← e2, t_res_toR]
  · rw [← OMA.W2.mfd_res_comp_apply (S ∩ T) S ({x} : Set M)ᶜ Set.inter_subset_left
      (t_pt_sub hxS) _ (m + 1) c, hc1, ← map_zsmul, ← e1, t_res_toR]

theorem t_hu (u : ULift.{0} ℤ) : u = u.down • (ULift.up 1 : ULift.{0} ℤ) := by
  apply ULift.ext
  simp

theorem top_surj (m : ℕ) {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) M]
    (hM : Nonempty (integralHomology M (m + 1) ≅ integralCoefficient)) (p : M) :
    Function.Surjective (integralToRelativeHomology (({p} : Set M)ᶜ) (m + 1)).hom := by
  classical
  obtain ⟨e⟩ := hM
  obtain ⟨φ⟩ := OMA.H3.local_cyclic m p
  have hφ : ∀ y, φ.inv.hom (φ.hom.hom y) = y := fun y => by
    show (CategoryStruct.comp φ.hom φ.inv).hom y = y
    rw [φ.hom_inv_id]; rfl
  have he : ∀ y, e.inv.hom (e.hom.hom y) = y := fun y => by
    show (CategoryStruct.comp e.hom e.inv).hom y = y
    rw [e.hom_inv_id]; rfl
  have he' : ∀ u, e.hom.hom (e.inv.hom u) = u := fun u => by
    show (CategoryStruct.comp e.inv e.hom).hom u = u
    rw [e.inv_hom_id]; rfl
  obtain ⟨α, hα⟩ : ∃ α, α = e.inv.hom (ULift.up 1) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = φ.inv.hom (ULift.up 1) := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℤ, φ.hom.hom ((integralToRelativeHomology (({p} : Set M)ᶜ) (m + 1)).hom α)
      = d • ULift.up 1 := ⟨_, t_hu _⟩
  have hαp : (integralToRelativeHomology (({p} : Set M)ᶜ) (m + 1)).hom α = d • g := by
    rw [hg, ← map_zsmul, ← hd, hφ]
  have hall : ∀ x : M, ∃ h : (integralRelativeHomology (({x} : Set M)ᶜ) (m + 1) :
      ModuleCat.{0} Int), (integralToRelativeHomology (({x} : Set M)ᶜ) (m + 1)).hom α = d • h := by
    intro x
    have := (OMA.H3.div_isClopen m α d).eq_univ ⟨p, g, hαp⟩
    exact Set.eq_univ_iff_forall.mp this x
  have hQ : t_Q m α d (∅ : Set M) := by
    by_cases hd0 : d = 0
    · refine ⟨0, ?_⟩
      rw [zsmul_zero]
      refine t_zero m ∅ (by rw [Set.compl_empty]; exact isCompact_univ) _ (fun x _ => ?_)
      rw [t_res_toR]
      obtain ⟨h, eh⟩ := hall x
      rw [eh, hd0, zero_zsmul]
    · choose D hDc hDn hDq using fun x => OMA.H3.div_nhds m α d x (hall x)
      obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => interior (D x))
        (fun x => isOpen_interior)
        (fun x _ => Set.mem_iUnion.mpr ⟨x, mem_interior_iff_mem_nhds.mpr (hDn x)⟩)
      have hcov : (⋃ x ∈ t, D x)ᶜ = ∅ := by
        rw [Set.compl_empty_iff]
        exact Set.eq_univ_of_univ_subset (ht.trans (Set.iUnion₂_mono fun x _ => interior_subset))
      have key : ∀ s : Finset M, t_Q m α d (⋃ x ∈ s, D x)ᶜ := by
        intro s
        refine Finset.induction_on s ?_ ?_
        · have h0 : (⋃ x ∈ (∅ : Finset M), D x)ᶜ = Set.univ := by simp
          rw [h0]
          refine ⟨0, ?_⟩
          rw [zsmul_zero]
          exact OMA.W2.mfd_eq_zero_of_isZero (OMA.W2.rel_univ_isZero (m + 1)) _
        · intro a s _ ih
          rw [Finset.set_biUnion_insert, Set.compl_union]
          exact t_step m α d hd0 _ _ (by rw [compl_compl]; exact hDc a)
            (by rw [compl_compl]; exact s.isCompact_biUnion fun x _ => hDc x) (hDq a) ih
      have := key t
      rw [hcov] at this
      exact this
  obtain ⟨h0, eh0⟩ := hQ
  have hiso := OMA.W2.rel_empty_isIso (X := M) (m + 1)
  obtain ⟨β, hβ⟩ := (ModuleCat.epi_iff_surjective _).mp
    (inferInstance : Epi (integralToRelativeHomology (∅ : Set M) (m + 1))) h0
  have hinj := (ModuleCat.mono_iff_injective
    (integralToRelativeHomology (∅ : Set M) (m + 1))).mp inferInstance
  have hαβ : α = d • β := hinj (by rw [map_zsmul, hβ, eh0])
  obtain ⟨k, hk⟩ : ∃ k : ℤ, e.hom.hom β = k • ULift.up 1 := ⟨_, t_hu _⟩
  have hβk : β = k • α := by
    rw [← he β, hk, map_zsmul, ← hα]
  have h1 : e.hom.hom α = ULift.up 1 := by rw [hα, he']
  have h2 : α = (d * k) • α := by rw [mul_zsmul, ← hβk, ← hαβ]
  have h3 := congrArg (fun y => (e.hom.hom y).down) h2
  simp only [map_zsmul, h1, ULift.smul_down, smul_eq_mul, mul_one] at h3
  intro y
  refine ⟨((φ.hom.hom y).down * k) • α, ?_⟩
  rw [map_zsmul, hαp, ← mul_zsmul, mul_assoc, show k * d = 1 by rw [mul_comm]; exact h3.symm,
    mul_one, hg, ← map_zsmul, ← t_hu, hφ]

theorem h3_statement : ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M],
    Nonempty (((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat (n + 1)).obj
      (AddCommGrpCat.of ℤ)).obj (TopCat.of M) ≅ AddCommGrpCat.of ℤ) →
    ∀ p : M, ∃ f : ((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat n).obj
        (AddCommGrpCat.of ℤ)).obj (TopCat.of ↥(({p} : Set M)ᶜ)) ⟶
      ((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat n).obj (AddCommGrpCat.of ℤ)).obj
        (TopCat.of M), Mono f := by
  intro n M _ _ _ _ _ hM p
  obtain ⟨i⟩ := hM
  let j : IntegralComparison.U.obj (integralHomology M (n + 1)) ≅
      IntegralComparison.U.obj integralCoefficient :=
    (IntegralComparison.homologyIso (TopCat.of M) (n + 1)).symm ≪≫ i ≪≫
      IntegralComparison.coeff.symm
  have hM' : Nonempty (integralHomology M (n + 1) ≅ integralCoefficient) :=
    ⟨(j.addCommGroupIsoToAddEquiv.toIntLinearEquiv).toModuleIso⟩
  have hs := top_surj n hM' p
  have S := integralPairSequence_shortExact (({p} : Set M)ᶜ)
  have hE : Epi (HomologicalComplex.homologyMap
      (integralRelativeProjection (({p} : Set M)ᶜ)) (n + 1)) :=
    (ModuleCat.epi_iff_surjective _).mpr hs
  have hδ : S.δ (n + 1) n rfl = 0 :=
    (cancel_epi (HomologicalComplex.homologyMap
      (integralRelativeProjection (({p} : Set M)ᶜ)) (n + 1))).mp
      ((S.comp_δ (n + 1) n rfl).trans comp_zero.symm)
  have hmono : Mono (HomologicalComplex.homologyMap
      (integralSubspaceChains (({p} : Set M)ᶜ)) n) :=
    (S.homology_exact₁ (n + 1) n rfl).mono_g hδ
  have hU : Mono (IntegralComparison.U.map (HomologicalComplex.homologyMap
      (integralSubspaceChains (({p} : Set M)ᶜ)) n)) := by
    rw [AddCommGrpCat.mono_iff_injective]
    exact (ModuleCat.mono_iff_injective _).mp hmono
  refine ⟨CategoryStruct.comp (IntegralComparison.homologyIso (TopCat.of ↥(({p} : Set M)ᶜ)) n).hom
    (CategoryStruct.comp (IntegralComparison.U.map (HomologicalComplex.homologyMap
      (integralSubspaceChains (({p} : Set M)ᶜ)) n))
      (IntegralComparison.homologyIso (TopCat.of M) n).inv), ?_⟩
  have h3 : Mono (IntegralComparison.homologyIso (TopCat.of M) n).inv := inferInstance
  have h4 : Mono (IntegralComparison.homologyIso (TopCat.of ↥(({p} : Set M)ᶜ)) n).hom :=
    inferInstance
  exact @mono_comp _ _ _ _ _ _ h4 _ (@mono_comp _ _ _ _ _ _ hU _ h3)

end OMA.H3

theorem OMA.solution : OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R3_H1_R1_H2_R1_H1_R1_H4_R1.H3 :=
  OMA.H3.h3_statement
