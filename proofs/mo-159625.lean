import OMAStatements.S_mo_159625
import Mathlib.GroupTheory.GroupAction.Quotient

open scoped MonoidAlgebra

namespace Proof_mo_159625

open MonoidAlgebra (of)

universe u v

private theorem finitePresentation_of_fg {G M : Type*} [Group G] [Group.FG G]
    [AddCommGroup M] [Module ℚ M] [FiniteDimensional ℚ M]
    [Module ℚ[G] M] [IsScalarTower ℚ ℚ[G] M] :
    Module.FinitePresentation ℚ[G] M := by
  classical
  obtain ⟨generators, hgenerators⟩ := (Group.fg_def.mp (inferInstance : Group.FG G))
  let b := Module.finBasis ℚ M
  let e (i : Fin (Module.finrank ℚ M)) : Fin (Module.finrank ℚ M) →₀ ℚ[G] :=
    Finsupp.single i 1
  let p := Finsupp.linearCombination ℚ[G] b
  let liftBasis : M →ₗ[ℚ] (Fin (Module.finrank ℚ M) →₀ ℚ[G]) :=
    Finsupp.linearCombination ℚ e ∘ₗ b.repr.toLinearMap
  have hlift (i) : liftBasis (b i) = e i := by simp [liftBasis]
  have hp (i) : p (e i) = b i := by simp [p, e]
  have hsection : ∀ x, p (liftBasis x) = x := by
    have heq : (p.restrictScalars ℚ) ∘ₗ liftBasis = LinearMap.id := by
      apply b.ext
      intro i
      exact (congrArg p (hlift i)).trans (hp i)
    exact LinearMap.congr_fun heq
  -- Use the relations expressing the action of each group generator on the basis.
  let rel (g : generators) (i) := of ℚ G g • e i - liftBasis (of ℚ G g • b i)
  let K := Submodule.span ℚ[G] (Set.range fun gi : generators × Fin (Module.finrank ℚ M) =>
    rel gi.1 gi.2)
  have hK : K ≤ LinearMap.ker p := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨g, i⟩, rfl⟩
    apply LinearMap.mem_ker.mpr
    simp [rel, hp, hsection]
  let q := K.mkQ
  let sectionQ : M →ₗ[ℚ] _ := (q.restrictScalars ℚ) ∘ₗ liftBasis
  have hequiv (g : G) : ∀ x, sectionQ (of ℚ G g • x) = of ℚ G g • sectionQ x := by
    have hg : g ∈ Subgroup.closure (generators : Set G) := by
      rw [hgenerators]
      trivial
    induction hg using Subgroup.closure_induction with
    | mem g hg =>
      have heq : sectionQ ∘ₗ Algebra.lsmul ℚ ℚ M (of ℚ G g) =
          Algebra.lsmul ℚ ℚ _ (of ℚ G g) ∘ₗ sectionQ := by
        apply b.ext
        intro i
        have hr : rel ⟨g, hg⟩ i ∈ K := Submodule.subset_span ⟨(⟨g, hg⟩, i), rfl⟩
        have hq : q (of ℚ G g • e i) = q (liftBasis (of ℚ G g • b i)) :=
          (Submodule.Quotient.eq K).mpr hr
        change q (liftBasis (of ℚ G g • b i)) = of ℚ G g • q (liftBasis (b i))
        rw [hlift, ← q.map_smul, hq]
      exact LinearMap.congr_fun heq
    | one =>
      intro x
      rw [map_one, one_smul, one_smul]
    | mul g h _ _ hg hh =>
      intro x
      simp only [map_mul, mul_smul, hg, hh]
    | inv g _ hg =>
      intro x
      have he := hg (of ℚ G g⁻¹ • x)
      rw [← mul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul] at he
      rw [he, ← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
  let sectionA : M →ₗ[ℚ[G]] _ :=
    { toFun := sectionQ
      map_add' := sectionQ.map_add
      map_smul' := fun a x => by
        change sectionQ (a • x) = a • sectionQ x
        induction a using MonoidAlgebra.induction_on with
        | of g => exact hequiv g x
        | add a a' ha ha' => simp [add_smul, ha, ha']
        | smul c a ha => simp only [smul_assoc, map_smul, ha] }
  have hcomp : sectionA ∘ₗ p = q := by
    apply (Finsupp.basisSingleOne : Module.Basis (Fin (Module.finrank ℚ M)) ℚ[G] _).ext
    intro i
    change sectionA (p (e i)) = q (e i)
    rw [hp]
    exact congrArg q (hlift i)
  have hker : LinearMap.ker p = K := by
    apply le_antisymm _ hK
    intro x hx
    have hqx : q x = 0 := by
      rw [← hcomp, LinearMap.comp_apply, LinearMap.mem_ker.mp hx, map_zero]
    simpa only [Submodule.ker_mkQ] using (LinearMap.mem_ker.mpr hqx : x ∈ LinearMap.ker K.mkQ)
  exact Module.finitePresentation_of_free_of_surjective p (fun x => ⟨liftBasis x, hsection x⟩)
    (hker.symm ▸ Submodule.fg_def.mpr ⟨_, Set.finite_range _, rfl⟩)

private theorem algebra_smul_eq_sum {G M : Type*} [Group G] [AddCommGroup M]
    [Module ℚ M] [Module ℚ[G] M] [IsScalarTower ℚ ℚ[G] M] (a : ℚ[G]) (x : M) :
    a • x = ∑ g ∈ a.coeff.support, a.coeff g • (of ℚ G g • x) := by
  conv_lhs => rw [← a.sum_coeff_single]
  rw [Finsupp.sum, Finset.sum_smul]
  simp_rw [← MonoidAlgebra.smul_of, smul_assoc]

private theorem fg_of_trivial_finitePresentation {G : Type u} [Group G]
    (hfp : Module.FinitePresentation ℚ[G] (Representation.trivial ℚ G (ULift.{v} ℚ)).asModule) :
    Group.FG G := by
  classical
  let triv := Representation.trivial ℚ G (ULift.{v} ℚ)
  let unit : triv.asModule := triv.asModuleEquiv.symm (ULift.up 1)
  let ε := LinearMap.toSpanSingleton ℚ[G] triv.asModule unit
  have hεg (g : G) : of ℚ G g • unit = unit := by
    simpa only [triv, Representation.trivial_apply, unit] using
      (triv.asModuleEquiv_symm_map_rho g (ULift.up 1)).symm
  have hε : Function.Surjective ε := by
    intro x
    refine ⟨algebraMap ℚ ℚ[G] (triv.asModuleEquiv x).down, ?_⟩
    change (algebraMap ℚ ℚ[G] (triv.asModuleEquiv x).down) • unit = x
    rw [IsScalarTower.algebraMap_smul]
    apply triv.asModuleEquiv.injective
    rw [map_smul, LinearEquiv.apply_symm_apply]
    exact ULift.ext _ _ (mul_one _)
  let : Module.FinitePresentation ℚ[G] triv.asModule := hfp
  obtain ⟨relations, hrelations⟩ := Module.FinitePresentation.fg_ker ε hε
  let support := relations.biUnion fun a => a.coeff.support
  let H := Subgroup.closure (support : Set G)
  let cosets := Representation.ofMulAction ℚ G (G ⧸ H)
  let base : G ⧸ H := QuotientGroup.mk (1 : G)
  let δ : cosets.asModule := cosets.asModuleEquiv.symm (MonoidAlgebra.single base 1)
  let evaluation := LinearMap.toSpanSingleton ℚ[G] cosets.asModule δ
  have hδ (g : G) :
      of ℚ G g • δ = cosets.asModuleEquiv.symm (MonoidAlgebra.single (QuotientGroup.mk g) 1) := by
    rw [← cosets.asModuleEquiv_symm_map_rho, Representation.ofMulAction_single]
    simp [base, MulAction.Quotient.smul_mk, smul_eq_mul]
  -- The relations only involve elements of H, so they also annihilate the basis vector at H.
  have hle : LinearMap.ker ε ≤ LinearMap.ker evaluation := by
    rw [← hrelations]
    apply Submodule.span_le.mpr
    intro a ha
    have haε : ε a = 0 :=
      LinearMap.mem_ker.mp (hrelations ▸ Submodule.subset_span ha)
    have hsum : ∑ g ∈ a.coeff.support, a.coeff g = 0 := by
      change a • unit = 0 at haε
      rw [algebra_smul_eq_sum] at haε
      simp only [hεg, ← Finset.sum_smul] at haε
      have h := congrArg (fun x => (triv.asModuleEquiv x).down) haε
      simpa [unit, ULift.smul_def, smul_eq_mul] using h
    apply LinearMap.mem_ker.mpr
    change a • δ = 0
    rw [algebra_smul_eq_sum]
    calc
      _ = ∑ g ∈ a.coeff.support, a.coeff g • δ := by
        apply Finset.sum_congr rfl
        intro g hg
        have hgH : g ∈ H := Subgroup.subset_closure (Finset.mem_biUnion.mpr ⟨a, ha, hg⟩)
        have hgbase : (QuotientGroup.mk g : G ⧸ H) = base :=
          (QuotientGroup.eq.mpr (by simpa using hgH) : base = QuotientGroup.mk g).symm
        rw [hδ, hgbase]
      _ = 0 := by rw [← Finset.sum_smul, hsum, zero_smul]
  apply Group.fg_def.mpr
  refine ⟨support, top_unique fun g _ => ?_⟩
  have hgε : of ℚ G g - 1 ∈ LinearMap.ker ε := by
    rw [LinearMap.mem_ker]
    change (of ℚ G g - 1) • unit = 0
    rw [sub_smul, hεg, one_smul, sub_self]
  have hgδ := LinearMap.mem_ker.mp (hle hgε)
  change (of ℚ G g - 1) • δ = 0 at hgδ
  rw [sub_smul, one_smul, sub_eq_zero, hδ] at hgδ
  have hsingle : MonoidAlgebra.single (QuotientGroup.mk g : G ⧸ H) (1 : ℚ) =
      MonoidAlgebra.single base 1 := cosets.asModuleEquiv.symm.injective hgδ
  have heq : (QuotientGroup.mk g : G ⧸ H) = base := by
    by_contra hne
    have h := congrArg (fun a : ℚ[G ⧸ H] => a.coeff base) hsingle
    simp [Ne.symm hne] at h
  simpa using (QuotientGroup.eq.mp heq.symm : (1 : G)⁻¹ * g ∈ H)

end Proof_mo_159625

theorem OMA.solution : type_of% @OMA.S_mo_159625.main := by
  intro G _ _
  constructor
  · intro _ V _ _ _ ρ
    exact Proof_mo_159625.finitePresentation_of_fg
  · intro h
    exact Proof_mo_159625.fg_of_trivial_finitePresentation (h _ (Representation.trivial ℚ G _))
