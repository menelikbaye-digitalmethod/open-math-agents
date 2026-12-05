import OMAStatements.S_mo_423491

open TensorProduct
open scoped Matrix

namespace OMA.S_mo_423491

noncomputable def tensorCoordinates :
    Ambient 3 2 ≃ₗ[ℂ] ((Fin 3 × Fin 2) → ℂ) :=
  ((Pi.basisFun ℂ (Fin 3)).tensorProduct (Pi.basisFun ℂ (Fin 2))).repr.trans
    (Finsupp.linearEquivFunOnFinite ℂ ℂ _)

lemma tensorCoordinates_tmul (x : CoordSpace 3) (v : CoordSpace 2) (i : Fin 3) (j : Fin 2) :
    tensorCoordinates (x ⊗ₜ[ℂ] v) (i, j) = v j * x i := by
  simp [tensorCoordinates, smul_eq_mul]

def coordinate (ij : Fin 3 × Fin 2) : ((Fin 3 × Fin 2) → ℂ) →ₗ[ℂ] ℂ :=
  LinearMap.proj ij

/-- The witness is the kernel of the two coordinate constraints. -/
noncomputable def constraints : Ambient 3 2 →ₗ[ℂ] CoordSpace 2 :=
  (LinearMap.pi ![coordinate (0, 0) + coordinate (1, 1),
                  coordinate (1, 0) + coordinate (2, 1)]).comp tensorCoordinates.toLinearMap

lemma constraints_zero (t : Ambient 3 2) :
    constraints t 0 = tensorCoordinates t (0, 0) + tensorCoordinates t (1, 1) := rfl

lemma constraints_one (t : Ambient 3 2) :
    constraints t 1 = tensorCoordinates t (1, 0) + tensorCoordinates t (2, 1) := rfl

noncomputable def fixedFactor (v : CoordSpace 2) : CoordSpace 3 →ₗ[ℂ] CoordSpace 2 :=
  constraints.comp ((TensorProduct.mk ℂ (CoordSpace 3) (CoordSpace 2)).flip v)

lemma fixedFactor_zero (v : CoordSpace 2) (x : CoordSpace 3) :
    fixedFactor v x 0 = v 0 * x 0 + v 1 * x 1 := by
  change constraints (x ⊗ₜ[ℂ] v) 0 = _
  rw [constraints_zero, tensorCoordinates_tmul, tensorCoordinates_tmul]

lemma fixedFactor_one (v : CoordSpace 2) (x : CoordSpace 3) :
    fixedFactor v x 1 = v 0 * x 1 + v 1 * x 2 := by
  change constraints (x ⊗ₜ[ℂ] v) 1 = _
  rw [constraints_one, tensorCoordinates_tmul, tensorCoordinates_tmul]

lemma fixedFactor_surjective (v : CoordSpace 2) (hv : v ≠ 0) :
    Function.Surjective (fixedFactor v) := by
  intro y
  by_cases ha : v 0 = 0
  · have hb : v 1 ≠ 0 := by
      intro hb
      apply hv
      funext i
      fin_cases i
      · exact ha
      · exact hb
    refine ⟨![0, y 0 / v 1, y 1 / v 1], ?_⟩
    funext i
    fin_cases i
    · change fixedFactor v _ 0 = y 0
      rw [fixedFactor_zero]
      simp [ha]
      field_simp
    · change fixedFactor v _ 1 = y 1
      rw [fixedFactor_one]
      simp [ha]
      field_simp
  · refine ⟨![(y 0 - v 1 * (y 1 / v 0)) / v 0, y 1 / v 0, 0], ?_⟩
    funext i
    fin_cases i
    · change fixedFactor v _ 0 = y 0
      rw [fixedFactor_zero]
      simp
      field_simp
      ring
    · change fixedFactor v _ 1 = y 1
      rw [fixedFactor_one]
      simp
      field_simp

lemma constraints_surjective : Function.Surjective constraints := by
  intro y
  have hv : (![1, 0] : CoordSpace 2) ≠ 0 := by
    intro h
    have hzero := congrFun h (0 : Fin 2)
    simp at hzero
  obtain ⟨x, hx⟩ := fixedFactor_surjective ![1, 0] hv y
  exact ⟨x ⊗ₜ[ℂ] ![1, 0], hx⟩

lemma rank_nullity_of_surjective {U W : Type*} [AddCommGroup U] [Module ℂ U]
    [FiniteDimensional ℂ U] [AddCommGroup W] [Module ℂ W]
    (f : U →ₗ[ℂ] W) (hf : Function.Surjective f) :
    Module.finrank ℂ W + Module.finrank ℂ f.ker = Module.finrank ℂ U := by
  have h := f.finrank_range_add_finrank_ker
  rw [show f.range = ⊤ from LinearMap.range_eq_top.mpr hf] at h
  simpa using h

lemma witness_dimension : Module.finrank ℂ constraints.ker = 4 := by
  have h := rank_nullity_of_surjective constraints constraints_surjective
  rw [tensorCoordinates.finrank_eq] at h
  simp at h
  omega

lemma subspace_dimension_bound (H : Submodule ℂ (CoordSpace 3)) (v : CoordSpace 2) (hv : v ≠ 0)
    (h : ∀ x ∈ H, x ⊗ₜ[ℂ] v ∈ constraints.ker) : Module.finrank ℂ H ≤ 1 := by
  have rank := rank_nullity_of_surjective _ (fixedFactor_surjective v hv)
  have hle : H ≤ (fixedFactor v).ker := by
    intro x hx
    exact h x hx
  have bound := Submodule.finrank_mono hle
  simp at rank
  omega

end OMA.S_mo_423491

open OMA.S_mo_423491 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_423491.main) := by
  rintro ⟨hyperplaneClaim, _⟩
  obtain ⟨H, v, hH, hv, hHv⟩ :=
    hyperplaneClaim 3 2 (by decide) (by decide) constraints.ker witness_dimension
  have hbound := subspace_dimension_bound H v hv hHv
  omega
