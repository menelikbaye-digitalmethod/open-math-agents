import OMAStatements.S_mo_284138
import Mathlib

-- Problem: MathOverflow 284138 (Finite-dimensional subcomplex computing cohomology)
-- Credit: @scott-cmd11

namespace OMA.P_mo_284138

open CategoryTheory OMA.S_mo_284138

universe u

/-- Over a field `ℝ`, every epimorphism in `ModuleCat ℝ` has a right inverse (section). -/
private lemma exists_section_of_epi {M N : ModuleCat.{u} ℝ} (p : M ⟶ N) [Epi p] :
    ∃ s : N ⟶ M, s ≫ p = 𝟙 N := by
  have hsurj : Function.Surjective p.hom := (ModuleCat.epi_iff_surjective p).mp inferInstance
  let b := Module.Basis.ofVectorSpace ℝ N
  let s : N →ₗ[ℝ] M := b.constr ℝ (fun i => Classical.choose (hsurj (b i)))
  refine ⟨ModuleCat.ofHom s, ?_⟩
  ext x
  have hcomp : p.hom.comp s = LinearMap.id := by
    apply b.ext
    intro i
    simp only [LinearMap.comp_apply, LinearMap.id_apply, s, Module.Basis.constr_basis]
    exact Classical.choose_spec (hsurj (b i))
  exact LinearMap.congr_fun hcomp x

/-- For a complex with zero differentials, `iCycles` and `homologyπ` are isomorphisms. -/
private lemma isIso_iCycles_representatives (C : CochainComplex (ModuleCat.{u} ℝ) ℤ) (i : ℤ) :
    IsIso ((representatives C).iCycles i) := by
  change IsIso ((representatives C).sc i).iCycles
  exact ShortComplex.isIso_iCycles (S := (representatives C).sc i) rfl

private lemma isIso_homologyπ_representatives (C : CochainComplex (ModuleCat.{u} ℝ) ℤ) (i : ℤ) :
    IsIso ((representatives C).homologyπ i) := by
  change IsIso ((representatives C).sc i).homologyπ
  exact ShortComplex.isIso_homologyπ (S := (representatives C).sc i) rfl

end OMA.P_mo_284138

theorem OMA.solution : type_of% @OMA.S_mo_284138.main := by
  open CategoryTheory OMA.S_mo_284138 OMA.P_mo_284138 in
  intro C D f hf degrees hfin hsub
  have hsec : ∀ i : ℤ, ∃ s : C.homology i ⟶ C.cycles i, s ≫ C.homologyπ i = 𝟙 (C.homology i) :=
    fun i => exists_section_of_epi (C.homologyπ i)
  choose s hs using hsec
  let g : representatives C ⟶ C :=
    { f := fun i => s i ≫ C.iCycles i
      comm' := fun i j _ => by
        simp [representatives, Category.assoc, HomologicalComplex.iCycles_d] }
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · -- `QuasiIso g`
    rw [quasiIso_iff]
    intro i
    rw [quasiIsoAt_iff_isIso_homologyMap]
    have h1 : IsIso ((representatives C).iCycles i) := isIso_iCycles_representatives C i
    have h2 : IsIso ((representatives C).homologyπ i) := isIso_homologyπ_representatives C i
    let si : (representatives C).X i ⟶ C.cycles i := s i
    have hs' : si ≫ C.homologyπ i = 𝟙 ((representatives C).X i) := hs i
    have hcyc : HomologicalComplex.cyclesMap g i = (representatives C).iCycles i ≫ si := by
      rw [← cancel_mono (C.iCycles i)]
      rw [HomologicalComplex.cyclesMap_i g i, Category.assoc]
    have hnat : (representatives C).homologyπ i ≫ HomologicalComplex.homologyMap g i =
        (representatives C).iCycles i := by
      rw [HomologicalComplex.homologyπ_naturality g i, hcyc, Category.assoc, hs']
      exact Category.comp_id ((representatives C).iCycles i)
    have hcomp : IsIso ((representatives C).homologyπ i ≫ HomologicalComplex.homologyMap g i) := by
      rw [hnat]
      exact h1
    exact IsIso.of_isIso_comp_left ((representatives C).homologyπ i) (HomologicalComplex.homologyMap g i)
  · -- `∀ i, Mono (g.f i)`
    intro i
    have : Mono (s i) := mono_of_mono_fac (hs i)
    exact mono_comp (s i) (C.iCycles i)
  · -- `∀ i, FiniteDimensional ℝ ((representatives C).X i) ∧ finrank ≤ finrank (D.X i)`
    intro i
    have hDcyc_inj : Function.Injective (D.iCycles i).hom :=
      (ModuleCat.mono_iff_injective (D.iCycles i)).mp inferInstance
    have hDhom_surj : Function.Surjective (D.homologyπ i).hom :=
      (ModuleCat.epi_iff_surjective (D.homologyπ i)).mp inferInstance
    have : FiniteDimensional ℝ (D.X i) := hfin i
    have : FiniteDimensional ℝ (D.cycles i) :=
      FiniteDimensional.of_injective (D.iCycles i).hom hDcyc_inj
    have : FiniteDimensional ℝ (D.homology i) :=
      Module.Finite.of_surjective (D.homologyπ i).hom hDhom_surj
    have e : C.homology i ≃ₗ[ℝ] D.homology i :=
      (isoOfQuasiIsoAt f i).toLinearEquiv
    have : FiniteDimensional ℝ (C.homology i) := e.symm.finiteDimensional
    refine ⟨this, ?_⟩
    have h1 : Module.finrank ℝ (C.homology i) = Module.finrank ℝ (D.homology i) :=
      e.finrank_eq
    have h2 : Module.finrank ℝ (D.homology i) ≤ Module.finrank ℝ (D.cycles i) :=
      LinearMap.finrank_le_finrank_of_surjective hDhom_surj
    have h3 : Module.finrank ℝ (D.cycles i) ≤ Module.finrank ℝ (D.X i) :=
      LinearMap.finrank_le_finrank_of_injective hDcyc_inj
    exact h1.le.trans (h2.trans h3)
  · -- `∀ i ∉ degrees, Subsingleton ((representatives C).X i)`
    intro i hi
    have : Subsingleton (D.X i) := hsub i hi
    have hDcyc_inj : Function.Injective (D.iCycles i).hom :=
      (ModuleCat.mono_iff_injective (D.iCycles i)).mp inferInstance
    have hDhom_surj : Function.Surjective (D.homologyπ i).hom :=
      (ModuleCat.epi_iff_surjective (D.homologyπ i)).mp inferInstance
    have : Subsingleton (D.cycles i) := hDcyc_inj.subsingleton
    have : Subsingleton (D.homology i) := hDhom_surj.subsingleton
    have e : C.homology i ≃ₗ[ℝ] D.homology i :=
      (isoOfQuasiIsoAt f i).toLinearEquiv
    exact e.injective.subsingleton
