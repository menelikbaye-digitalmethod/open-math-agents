import Mathlib

/-!
# A.C. spectrum of the non additive perturbation BAB of a self-adjoint operator A where B is strictly positive

Source: https://mathoverflow.net/questions/139224

Let `A : H → H` be a bounded, self-adjoint operator on a complex Hilbert space `H`, and let
`B : H → H` be a bounded, strictly positive operator (`B ≥ c > 0` for some real `c > 0`).
The question asks whether `0 ∈ σ_ac(A) ↔ 0 ∈ σ_ac(BAB)`.

Here `σ_ac(T)` is formalized via the spectral measures `μ_{T, f}` on `ℝ` induced by the
continuous functional calculus `φ ↦ Re ⟪f, cfc φ T f⟫` and the Riesz–Markov–Kakutani
representation theorem: `λ ∈ σ_ac(T)` holds iff for every `ε > 0` there exists `f ∈ H`
whose spectral measure `μ_{T, f}` is absolutely continuous with respect to Lebesgue measure
and gives positive measure to `(λ - ε, λ + ε)`.

The second open-ended question in the post (comparing boundary limits of resolvents) is omitted,
and the remark that `A` and `B` do not commute is treated as not assuming commutativity
(the statement `main` quantifies over all such `A, B`).
-/

namespace OMA.S_mo_139224

open MeasureTheory CompactlySupported
open scoped InnerProductSpace CompactlySupported

/-- The positive linear functional `φ ↦ Re ⟪f, cfc φ T f⟫` on `C_c(ℝ, ℝ)` associated to a
bounded self-adjoint operator `T` and vector `f`. -/
noncomputable def spectralFunctional {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (f : H) :
    C_c(ℝ, ℝ) →ₚ[ℝ] ℝ :=
  PositiveLinearMap.mk₀
    { toFun := fun φ => (@inner ℂ H _ f (cfc (fun r : ℝ => φ r) T f)).re
      map_add' := fun φ ψ => by
        have hcfc : cfc (fun r : ℝ => φ r + ψ r) T =
            cfc (fun r : ℝ => φ r) T + cfc (fun r : ℝ => ψ r) T :=
          cfc_add (a := T) (fun r : ℝ => φ r) (fun r : ℝ => ψ r)
            φ.continuous.continuousOn ψ.continuous.continuousOn
        simp [CompactlySupportedContinuousMap.coe_add, hcfc]
      map_smul' := fun c φ => by
        have hcfc : cfc (fun r : ℝ => c * φ r) T = c • cfc (fun r : ℝ => φ r) T := by
          simpa only [smul_eq_mul] using
            cfc_smul c (fun r : ℝ => φ r) T φ.continuous.continuousOn
        simp [CompactlySupportedContinuousMap.coe_smul, hcfc, Complex.real_smul] }
    fun φ hφ => by
      let ψ : ℝ → ℝ := fun r => Real.sqrt (φ r)
      have hψc : Continuous ψ := φ.continuous.sqrt
      have hsq : (fun r : ℝ => φ r) = fun r : ℝ => ψ r * ψ r := by
        ext r
        exact (Real.mul_self_sqrt (hφ r)).symm
      have hcfc : cfc (fun r : ℝ => φ r) T = cfc ψ T * cfc ψ T := by
        rw [hsq, cfc_mul ψ ψ T hψc.continuousOn hψc.continuousOn]
      have hsa : IsSelfAdjoint (cfc ψ T) := cfc_predicate ψ T
      have hadj : ContinuousLinearMap.adjoint (cfc ψ T) = cfc ψ T := hsa
      have hinner : @inner ℂ H _ f ((cfc ψ T * cfc ψ T) f) =
          @inner ℂ H _ (cfc ψ T f) (cfc ψ T f) := by
        calc @inner ℂ H _ f ((cfc ψ T * cfc ψ T) f)
            = @inner ℂ H _ f ((ContinuousLinearMap.adjoint (cfc ψ T)) (cfc ψ T f)) := by
              rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hadj]
          _ = @inner ℂ H _ (cfc ψ T f) (cfc ψ T f) :=
              ContinuousLinearMap.adjoint_inner_right (cfc ψ T) f (cfc ψ T f)
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [hcfc, hinner]
      exact inner_self_nonneg (𝕜 := ℂ) (x := cfc ψ T f)

/-- The spectral measure `μ_{T, f}` on `ℝ` associated to a bounded self-adjoint operator `T`
and vector `f`. -/
noncomputable def spectralMeasure {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (f : H) : Measure ℝ :=
  RealRMK.rieszMeasure (spectralFunctional T hT f)

/-- `lam` lies in the absolutely continuous spectrum `σ_ac(T)` of a bounded self-adjoint
operator `T`. -/
def InAcSpectrum {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (lam : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ f : H, spectralMeasure T hT f ≪ volume ∧
      0 < spectralMeasure T hT f (Set.Ioo (lam - ε) (lam + ε))

/-- Does `0 ∈ σ_ac(A) ↔ 0 ∈ σ_ac(BAB)` hold for every bounded self-adjoint `A` and strictly
positive `B ≥ c > 0` on a complex Hilbert space `H`? -/
theorem main :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (A B : H →L[ℂ] H) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B),
      (∃ c : ℝ, 0 < c ∧ ∀ f : H, c * ‖f‖ ^ 2 ≤ (@inner ℂ H _ f (B f)).re) →
        (InAcSpectrum A hA 0 ↔
          InAcSpectrum (B * A * B)
            (by simpa [IsSelfAdjoint, mul_assoc] using
              show star (B * A * B) = B * A * B by simp [mul_assoc, hA.star_eq, hB.star_eq])
            0) := by
  sorry

end OMA.S_mo_139224
