import OMAStatements.S_mo_324752
import Mathlib.Algebra.Category.ModuleCat.Ext.DimensionShifting
import Mathlib.Algebra.Field.ULift
import Mathlib.RingTheory.PowerSeries.Inverse

open CategoryTheory CategoryTheory.Abelian

namespace OMA.S_mo_324752

universe u

private abbrev R := PowerSeries (ULift.{u} ℚ)

private noncomputable abbrev x : R.{u} := PowerSeries.X

private noncomputable abbrev I : Ideal R.{u} := Ideal.span {x}

private abbrev M : Type u := R.{u} × (R.{u} ⧸ I.{u})

private noncomputable def inclusion : R.{u} →ₗ[R] R × R :=
  (0 : R →ₗ[R] R).prod (x • LinearMap.id)

private noncomputable def projection : R.{u} × R →ₗ[R] M :=
  LinearMap.fst R R R |>.prod
    ((Ideal.Quotient.mkₐ R I).toLinearMap.comp (LinearMap.snd R R R))

private theorem quotient_x : Ideal.Quotient.mk I.{u} x = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton x))

private theorem projection_inclusion : projection.{u}.comp inclusion = 0 := by
  apply LinearMap.ext
  intro r
  change (0, Ideal.Quotient.mk I (x * r)) = (0, 0)
  rw [map_mul, quotient_x, zero_mul]

-- A length-one free resolution of R ⊕ R/(x).
private noncomputable abbrev resolution : ShortComplex (ModuleCat.{u} R.{u}) :=
  ModuleCat.shortComplexOfCompEqZero inclusion projection projection_inclusion

private theorem resolution_exact : (resolution.{u}).ShortExact := by
  apply ModuleCat.shortComplex_shortExact
  · rintro ⟨a, b⟩
    change (a, Ideal.Quotient.mk I b) = (0, 0) ↔
      (a, b) ∈ Set.range (fun r : R ↦ (0, x * r))
    constructor
    · intro h
      have ha : a = 0 := congrArg Prod.fst h
      have hb : Ideal.Quotient.mk I b = 0 := congrArg Prod.snd h
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hb)
      exact ⟨c, Prod.ext ha.symm hc.symm⟩
    · rintro ⟨c, hc⟩
      have ha : 0 = a := congrArg Prod.fst hc
      have hb : x * c = b := congrArg Prod.snd hc
      rw [← ha, ← hb, map_mul, quotient_x, zero_mul]
  · intro a b h
    have hmul : x * a = x * b := congrArg Prod.snd h
    exact mul_left_cancel₀ PowerSeries.X_ne_zero hmul
  · rintro ⟨a, b⟩
    obtain ⟨c, hc⟩ := Ideal.Quotient.mkₐ_surjective R I b
    exact ⟨(a, c), Prod.ext rfl hc⟩

private noncomputable def secondProjection : (resolution.{u}).X₂ ⟶ (resolution.{u}).X₁ :=
  ModuleCat.ofHom (LinearMap.snd R R R)

private theorem inclusion_secondProjection :
    (resolution.{u}).f ≫ secondProjection = x • 𝟙 (resolution.{u}).X₁ := by
  ext r
  rfl

private theorem extClass_ne_zero :
    ShortComplex.ShortExact.extClass.{u} resolution_exact.{u} ≠ 0 := by
  intro h
  -- Exactness would extend the identity across the inclusion, forcing x to be a unit.
  have hz : (ShortComplex.ShortExact.extClass.{u} resolution_exact.{u}).comp
      (Ext.mk₀ (𝟙 (resolution.{u}).X₁)) (add_zero 1) = 0 := by
    simpa only [Ext.comp_mk₀_id] using h
  obtain ⟨e, he⟩ := Ext.contravariant_sequence_exact₁ resolution_exact.{u} (resolution.{u}).X₁
    (Ext.mk₀.{u} (𝟙 (resolution.{u}).X₁)) (add_zero 1) hz
  obtain ⟨f, rfl⟩ := Ext.homEquiv₀.symm.surjective e
  have hf : resolution.f ≫ f = 𝟙 resolution.X₁ := Ext.homEquiv₀.symm.injective (by
    simpa only [Ext.homEquiv₀_symm_apply, Ext.mk₀_comp_mk₀] using he)
  have h1 : f.hom (0, x) = (1 : R) := by
    simpa [inclusion] using
      congrArg (fun g : resolution.X₁ ⟶ resolution.X₁ ↦ g.hom (1 : R)) hf
  have heq : ((0, x) : R × R) = x • ((0, 1) : R × R) := by
    simp [Prod.smul_mk, smul_eq_mul]
  rw [heq, map_smul] at h1
  have hc := congrArg PowerSeries.constantCoeff h1
  simp [smul_eq_mul] at hc

private theorem projectiveDimension_M :
    projectiveDimension (ModuleCat.of R.{u} M) = (1 : WithBot ℕ∞) := by
  have hP₁ : Projective resolution.X₁ := by
    change Projective (ModuleCat.of R R)
    infer_instance
  have hP₂ : Projective resolution.X₂ := by
    change Projective (ModuleCat.of R (R × R))
    infer_instance
  apply le_antisymm
  · exact (projectiveDimension_le_iff _ 1).mpr
      ((resolution_exact.hasProjectiveDimensionLT_X₃_iff 0 hP₂).mpr inferInstance)
  · apply (projectiveDimension_ge_iff (X := ModuleCat.of R M) (n := 1)).mpr
    intro h
    have hExt := HasProjectiveDimensionLT.subsingleton (ModuleCat.of R M) 1
      (hX := h) 1 le_rfl resolution.X₁
    exact extClass_ne_zero (hExt.elim _ _)

private theorem x_smul_extClass :
    x.{u} • ShortComplex.ShortExact.extClass.{u} resolution_exact.{u} = 0 := by
  -- Multiplication by x factors through the inclusion via the second projection.
  rw [Ext.smul_eq_comp_mk₀, ← inclusion_secondProjection, ← Ext.mk₀_comp_mk₀]
  exact (resolution_exact.{u}).extClass_comp_assoc (Ext.mk₀.{u} secondProjection)

private theorem x_smul_ext (e : Ext.{u} (ModuleCat.of R.{u} M) (ModuleCat.of R R) 1) :
    x • e = 0 := by
  have hP₂ : Projective resolution.X₂ := by
    change Projective (ModuleCat.of R (R × R))
    infer_instance
  obtain ⟨a, rfl⟩ := precomp_extClass_surjective_of_projective_X₂
    (ModuleCat.of R R) resolution_exact 0 e
  change x • ((ShortComplex.ShortExact.extClass.{u} resolution_exact.{u}).comp
    a (add_comm 1 0)) = 0
  rw [← Ext.smul_comp, x_smul_extClass, Ext.zero_comp]

private theorem zero_mem_associatedPrimes : (⊥ : Ideal R.{u}) ∈ associatedPrimes R M := by
  apply isAssociatedPrime_iff.mpr
  refine ⟨Ideal.isPrime_bot, (1, 0), ?_⟩
  ext a
  simp [Submodule.mem_colon_singleton, Prod.smul_mk, smul_eq_mul]

private theorem zero_notMem_associatedPrimes_ext :
    (⊥ : Ideal R.{u}) ∉ associatedPrimes R
      (Ext.{u} (ModuleCat.of R M) (ModuleCat.of R R) 1) := by
  intro h
  obtain ⟨_, e, he⟩ := isAssociatedPrime_iff.mp h
  have hx : x ∈ (⊥ : Ideal R) := by
    rw [he, Submodule.mem_colon_singleton, Submodule.mem_bot]
    exact x_smul_ext e
  exact PowerSeries.X_ne_zero (Ideal.mem_bot.mp hx)

end OMA.S_mo_324752

open OMA.S_mo_324752

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_324752.main) := by
  intro h
  exact zero_notMem_associatedPrimes_ext
    (h R M 1 projectiveDimension_M zero_mem_associatedPrimes)
