import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2_H1_R2_H2_R1
import Mathlib

-- The orbit-sum lemmas below come from the Apache-2.0 reduction R1.H2.R3 by @kaleidoKurt (PR #119404).
-- The cohomology projection argument follows @carterleffen's merged Sha[2] proof.

/-! A single-level Galois orbit criterion, using the affine orbit sum. The cocycle evaluations and finite-layer inductive argument build on the merged work of @carterleffen. @vavo independently proposed using necessary splitting-degree divisibility in board note 495028. -/

namespace BSDCompactH1Torsion

open scoped BigOperators
open CategoryTheory Limits ContinuousCohomology TopRep

/-- Summation over the affine orbit of the cocycle turns its image
cardinality multiple into a coboundary, with witness minus the orbit sum. -/
theorem principal_of_finite_range {G M : Type*} [Group G] [AddCommGroup M]
    (ρ : G → M →+ M) (z : G → M) (hz : ∀ g h, z (g * h) = z g + ρ g (z h))
    (hfin : (Set.range z).Finite) :
    ∃ a : M, ∀ g, Nat.card (Set.range z) • z g = ρ g a - a := by
  classical
  let S := Set.range z
  let : Fintype S := hfin.fintype
  refine ⟨-(∑ t : S, t.val), fun g ↦ ?_⟩
  let T (t : S) : S := ⟨z g + ρ g t.val, by
    obtain ⟨h, hh⟩ := t.property
    exact ⟨g * h, by rw [hz, hh]⟩⟩
  have sur : Function.Surjective T := by
    rintro ⟨x, h, rfl⟩
    refine ⟨⟨z (g⁻¹ * h), Set.mem_range_self _⟩, Subtype.ext ?_⟩
    change z g + ρ g (z (g⁻¹ * h)) = z h
    rw [← hz, mul_inv_cancel_left]
  have perm : (∑ t : S, (z g + ρ g t.val)) = ∑ t : S, t.val :=
    Fintype.sum_bijective T ⟨Finite.injective_iff_surjective.mpr sur, sur⟩ _ _ (fun _ ↦ rfl)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    ← map_sum, ← Nat.card_eq_fintype_card] at perm
  rw [map_neg]
  linear_combination (norm := abel) perm

section Cohomology

variable {k G : Type*} [Ring k] [TopologicalSpace k] [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] (X : TopRep k G)

private theorem iCycles_inj : Function.Injective ((homogeneousCochains X).iCycles 1) := by
  let K := homogeneousCochains X
  let h₁ := K.cyclesIsKernel 1 2 (by simp)
  let h₂ := TopModuleCat.isLimitKer (K.d 1 2)
  let e := IsLimit.conePointUniqueUpToIso h₁ h₂
  have he : CategoryStruct.comp e.hom (TopModuleCat.kerι (K.d 1 2)) = K.iCycles 1 :=
    IsLimit.conePointUniqueUpToIso_hom_comp h₁ h₂ WalkingParallelPair.zero
  intro x y hxy
  apply (ConcreteCategory.bijective_of_isIso e.hom).1
  apply Subtype.ext
  exact (ConcreteCategory.congr_hom he x).trans (hxy.trans (ConcreteCategory.congr_hom he y).symm)

private theorem d_one (F : (homogeneousCochains X).X 1) (x y z : G) :
    (((homogeneousCochains X).d 1 2).hom F).1 x y z = F.1 y z - (F.1 x z - F.1 x y) := by
  rw [homogeneousCochains.d_apply]
  rfl

private theorem boundary_of_cycle (K : CochainComplex (TopModuleCat k) ℕ) (i : ℕ)
    (z : K.cycles i) : K.d i (i + 1) (K.iCycles i z) = 0 :=
  ConcreteCategory.congr_hom (K.iCycles_d i (i + 1)) z

private theorem homogeneous_value (z : cocycles X 1) (x y : G) :
    ((homogeneousCochains X).iCycles 1 z).1 x y =
      (((homogeneousCochains X).iCycles 1 z).1 1) y - (((homogeneousCochains X).iCycles 1 z).1 1) x := by
  have h0 := boundary_of_cycle (homogeneousCochains X) 1 z
  have heval := d_one X ((homogeneousCochains X).iCycles 1 z) 1 x y
  have hzero : (((homogeneousCochains X).d 1 2).hom
      ((homogeneousCochains X).iCycles 1 z)).1 1 x y = 0 :=
    congrArg (fun c ↦ c.1 1 x y) h0
  rw [hzero] at heval
  change _ = ((homogeneousCochains X).iCycles 1 z).1 1 y -
    ((homogeneousCochains X).iCycles 1 z).1 1 x
  exact sub_eq_zero.mp heval.symm

theorem representative_mul (z : cocycles X 1) (g h : G) :
    (((homogeneousCochains X).iCycles 1 z).1 1) (g * h) = (((homogeneousCochains X).iCycles 1 z).1 1) g + X.ρ g ((((homogeneousCochains X).iCycles 1 z).1 1) h) := by
  let F := (homogeneousCochains X).iCycles 1 z
  have he : X.ρ g (F.1 (g⁻¹ * g) (g⁻¹ * (g * h))) = F.1 g (g * h) :=
    DFunLike.congr_fun (DFunLike.congr_fun (F.2 g) g) (g * h)
  rw [inv_mul_cancel, inv_mul_cancel_left] at he
  change X.ρ g ((((homogeneousCochains X).iCycles 1 z).1 1) h) = _ at he
  exact (eq_add_of_sub_eq' ((homogeneous_value X z g (g * h)).symm.trans he.symm))

private theorem killed_of_principal (z : cocycles X 1) (n : ℕ) (a : X)
    (hz : ∀ g, n • (((homogeneousCochains X).iCycles 1 z).1 1) g = X.ρ g a - a) : n • π X 1 z = 0 := by
  let K := homogeneousCochains X
  let f : C(G, X) := n • (((homogeneousCochains X).iCycles 1 z).1 1) + ContinuousMap.const G a
  have hf (g : G) : f g = X.ρ g a := by
    change n • (((homogeneousCochains X).iCycles 1 z).1 1) g + a = _
    rw [hz, sub_add_cancel]
  have hmem : f ∈ ((TopRep.resolution' X).X 0).ρ.invariants := by
    intro g
    ext x
    change X.ρ g (f (g⁻¹ * x)) = f x
    rw [hf, hf, ← show X.ρ (g * (g⁻¹ * x)) a = X.ρ g (X.ρ (g⁻¹ * x) a) by
      rw [map_mul]; rfl, mul_inv_cancel_left]
  let b : K.X 0 := ⟨f, hmem⟩
  have hb : K.toCycles 0 1 b = n • z := by
    apply iCycles_inj X
    rw [show K.iCycles 1 (K.toCycles 0 1 b) = K.d 0 1 b from
      ConcreteCategory.congr_hom (K.toCycles_i 0 1) b, map_nsmul]
    apply Subtype.ext
    ext x y
    have hd : (K.d 0 1 b).1 x y = f y - f x := by rw [homogeneousCochains.d_apply]; rfl
    change (K.d 0 1 b).1 x y = n • (K.iCycles 1 z).1 x y
    rw [hd, homogeneous_value X z x y, nsmul_sub]
    change (n • (((homogeneousCochains X).iCycles 1 z).1 1) y + a) - (n • (((homogeneousCochains X).iCycles 1 z).1 1) x + a) = _
    abel
  rw [← map_nsmul, ← hb]
  exact ConcreteCategory.congr_hom (K.toCycles_comp_homologyπ 0 1) b

/-- The size of a representative's image annihilates its cohomology class. -/
theorem card_range_annihilates (z : cocycles X 1) (h : (Set.range ((((homogeneousCochains X).iCycles 1 z).1 1))).Finite) :
    Nat.card (Set.range ((((homogeneousCochains X).iCycles 1 z).1 1))) • π X 1 z = 0 := by
  obtain ⟨a, ha⟩ := principal_of_finite_range
    (fun g ↦ (X.ρ g).toLinearMap.toAddMonoidHom) _ (representative_mul X z) h
  exact killed_of_principal X z _ a ha


end Cohomology
end BSDCompactH1Torsion

open CategoryTheory Limits ContinuousCohomology TopRep in
private theorem degreeOne_surjective {k G : Type*} [Ring k] [TopologicalSpace k]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (X : TopRep k G) :
    Function.Surjective (π X 1) := by
  let K := homogeneousCochains X
  let h := K.homologyIsCokernel 0 1 (by simp)
  let e := IsColimit.coconePointUniqueUpToIso h (TopModuleCat.isColimitCoker (K.toCycles 0 1))
  have he : CategoryStruct.comp (K.homologyπ 1) e.hom =
      TopModuleCat.cokerπ (K.toCycles 0 1) :=
    IsColimit.comp_coconePointUniqueUpToIso_hom h
      (TopModuleCat.isColimitCoker (K.toCycles 0 1)) WalkingParallelPair.one
  intro x
  obtain ⟨z, hz⟩ := TopModuleCat.cokerπ_surjective (K.toCycles 0 1) (e.hom x)
  refine ⟨z, (ConcreteCategory.bijective_of_isIso e.hom).1 ?_⟩
  exact (ConcreteCategory.congr_hom he z).trans hz

private theorem compactAbsoluteGaloisGroup (K : Type*) [Field K] [NumberField K] :
    CompactSpace (Field.absoluteGaloisGroup K) := by
  change CompactSpace (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
  infer_instance

open CategoryTheory ContinuousCohomology TopRep in
theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2_H1_R2_H2_R1.H1 := by
  intro E _ x
  let X := E.galoisRepresentation
  let : CompactSpace (Field.absoluteGaloisGroup ℚ) := compactAbsoluteGaloisGroup ℚ
  let : DiscreteTopology X.V := ⟨X.hV3.ext_iff.mpr fun _ ↦ Iff.rfl⟩
  obtain ⟨z, hz⟩ := degreeOne_surjective X x.val
  let f := ((homogeneousCochains X).iCycles 1 z).1 1
  have hf : (Set.range f).Finite := (isCompact_range f.continuous).finite_of_discrete
  let : Finite (Set.range f) := hf
  let : Nonempty (Set.range f) := ⟨⟨f 1, Set.mem_range_self 1⟩⟩
  refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨Nat.card (Set.range f), Nat.card_pos, ?_⟩
  apply Subtype.ext
  change Nat.card (Set.range f) • x.val = 0
  rw [← hz]
  exact BSDCompactH1Torsion.card_range_annihilates X z hf
