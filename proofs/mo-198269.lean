import OMAStatements.S_mo_198269
import Mathlib

namespace OMA.P_mo_198269

lemma common {𝕜 : Type} [RCLike 𝕜] {X : Type} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (φ ψ : X →L[𝕜] 𝕜) (hφ : φ ≠ 0) (hψ : ψ ≠ 0) : ∃ v : X, φ v ≠ 0 ∧ ψ v ≠ 0 := by
  obtain ⟨a, ha⟩ : ∃ a, φ a ≠ 0 := by
    by_contra h
    push Not at h
    exact hφ (ContinuousLinearMap.ext h)
  obtain ⟨b, hb⟩ : ∃ b, ψ b ≠ 0 := by
    by_contra h
    push Not at h
    exact hψ (ContinuousLinearMap.ext h)
  by_cases h1 : ψ a = 0
  · by_cases h2 : φ b = 0
    · refine ⟨a + b, ?_, ?_⟩ <;> simp [h1, h2, ha, hb]
    · exact ⟨b, h2, hb⟩
  · exact ⟨a, ha, h1⟩

/-- The map `x ↦ x - (ψ x / ψ v) • v` from `ker φ` to `ker ψ`. -/
noncomputable def T {𝕜 : Type} [RCLike 𝕜] {X : Type} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (φ ψ : X →L[𝕜] 𝕜) (v : X) (hv : ψ v ≠ 0) : LinearMap.ker (φ : X →ₗ[𝕜] 𝕜) →L[𝕜] LinearMap.ker (ψ : X →ₗ[𝕜] 𝕜) :=
  ((ContinuousLinearMap.id 𝕜 X - (ψ v)⁻¹ • ψ.smulRight v) ∘L (LinearMap.ker (φ : X →ₗ[𝕜] 𝕜)).subtypeL).codRestrict
    (LinearMap.ker (ψ : X →ₗ[𝕜] 𝕜)) (by
      intro x
      simp only [LinearMap.mem_ker]
      simp
      rw [mul_comm (ψ _), ← mul_assoc, inv_mul_cancel₀ hv, one_mul, sub_self])

lemma T_apply {𝕜 : Type} [RCLike 𝕜] {X : Type} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (φ ψ : X →L[𝕜] 𝕜) (v : X) (hv : ψ v ≠ 0) (x : LinearMap.ker (φ : X →ₗ[𝕜] 𝕜)) :
    ((T φ ψ v hv x : LinearMap.ker (ψ : X →ₗ[𝕜] 𝕜)) : X) = (x : X) - (ψ v)⁻¹ • (ψ x • v) := by
  simp [T]

end OMA.P_mo_198269

open OMA.P_mo_198269 in
theorem OMA.solution : type_of% @OMA.S_mo_198269.main := by
  intro 𝕜 _ X _ _ _ φ ψ hφ _ hψ _
  obtain ⟨v, hφv, hψv⟩ := common φ ψ hφ hψ
  refine ⟨ContinuousLinearEquiv.equivOfInverse (T φ ψ v hψv) (T ψ φ v hφv) ?_ ?_⟩
  · intro x
    apply Subtype.ext
    have hx : φ x = 0 := x.2
    rw [T_apply, T_apply]
    simp only [map_sub, map_smul, smul_eq_mul, hx]
    rw [sub_sub, smul_smul, smul_smul, ← add_smul]
    convert sub_zero (x : X)
    convert zero_smul 𝕜 v
    field_simp
    ring
  · intro x
    apply Subtype.ext
    have hx : ψ x = 0 := x.2
    rw [T_apply, T_apply]
    simp only [map_sub, map_smul, smul_eq_mul, hx]
    rw [sub_sub, smul_smul, smul_smul, ← add_smul]
    convert sub_zero (x : X)
    convert zero_smul 𝕜 v
    field_simp
    ring
