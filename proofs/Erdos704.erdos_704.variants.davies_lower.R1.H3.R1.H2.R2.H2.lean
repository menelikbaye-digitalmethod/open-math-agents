import OMAReductions.R_Erdos704_erdos_704_variants_davies_lower_R1_H3_R1_H2_R2
import Mathlib

/-! Specialize rational Haar cubature to the product of a frequency ball and the unit
sphere. The Haar orbit argument is adapted from the merged Davies certificate proof
by @masmt555. The parent supplies the cosine marginal and the rational cubature. -/

open Matrix Set Filter Topology Submodule EuclideanSpace WithLp
open scoped InnerProductSpace

namespace Davies704RationalQuadrature

private abbrev Eucl (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev Ortho (d : ℕ) := Matrix.unitaryGroup (Fin d) ℝ

private noncomputable def matrixRepresentation (d : ℕ) : (Eucl d ≃ₗᵢ[ℝ] Eucl d) ≃* Ortho d :=
  let h := (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)).symm
  let s : (Eucl d →L[ℝ] Eucl d) ≃⋆* Matrix (Fin d) (Fin d) ℝ :=
    { h.toAlgEquiv.toRingEquiv.toMulEquiv with map_star' := fun x => h.map_star' x }
  Unitary.linearIsometryEquiv.symm.trans (Unitary.mapEquiv s).toMulEquiv

private theorem representation_apply (d : ℕ) (e : Eucl d ≃ₗᵢ[ℝ] Eucl d) (x : Eucl d) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) ((matrixRepresentation d e).val) x = e x := by
  let h := Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)
  change h (h.symm _) x = _
  rw [StarAlgEquiv.apply_symm_apply]
  rfl


open MeasureTheory

theorem haar_orbit_law (d : ℕ) [MeasurableSpace (Matrix.unitaryGroup (Fin d) ℝ)]
    [BorelSpace (Matrix.unitaryGroup (Fin d) ℝ)]
    (μ : Measure (Matrix.unitaryGroup (Fin d) ℝ)) [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ]
    (u : EuclideanSpace ℝ (Fin d)) (hu : ‖u‖ = 1) :
    let orbit := fun A : Matrix.unitaryGroup (Fin d) ℝ => Matrix.toEuclideanCLM (𝕜:=ℝ) A.val u
    let ν := μ.map orbit
    IsProbabilityMeasure ν ∧ (∀ᵐ x ∂ν, ‖x‖ = 1) ∧
      ∀ e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d), MeasurePreserving e ν ν := by
  let orbit (A : Ortho d) := Matrix.toEuclideanCLM (𝕜:=ℝ) A.val u
  change IsProbabilityMeasure (μ.map orbit) ∧ _ ∧ _
  have hc : Continuous orbit :=
    (PiLp.continuous_toLp 2 _).comp (continuous_subtype_val.matrix_mulVec continuous_const)
  have hm := hc.measurable
  refine ⟨Measure.isProbabilityMeasure_map hm.aemeasurable, ?_, ?_⟩
  · apply (ae_map_iff hm.aemeasurable (by exact measurableSet_eq_fun (by fun_prop) (by fun_prop))).mpr
    apply ae_of_all
    intro A
    obtain ⟨e,rfl⟩ := (matrixRepresentation d).surjective A
    change ‖Matrix.toEuclideanCLM (𝕜:=ℝ) _ u‖ = 1
    rw [representation_apply, e.norm_map, hu]
  · intro e
    let A := matrixRepresentation d e
    have equivariant (B : Ortho d) : e (orbit B) = orbit (A*B) := by
      change e _ = Matrix.toEuclideanCLM (𝕜:=ℝ) (A.val*B.val) u
      rw [map_mul]
      change e _ = Matrix.toEuclideanCLM (𝕜:=ℝ) A.val (orbit B)
      exact (representation_apply d e _).symm
    refine ⟨e.continuous.measurable, ?_⟩
    change Measure.map e (Measure.map orbit μ) = Measure.map orbit μ
    rw [Measure.map_map e.continuous.measurable hm]
    have hfun : (e ∘ orbit) = orbit ∘ (fun B => A * B) := funext equivariant
    rw [hfun, ← Measure.map_map hm (by fun_prop), map_mul_left_eq_self]

end Davies704RationalQuadrature


open MeasureTheory Matrix WithLp
open scoped InnerProductSpace

theorem OMA.solution : OMA.R_Erdos704_erdos_704_variants_davies_lower_R1_H3_R1_H2_R2.H2 := by
  intro T e hT he
  let V := EuclideanSpace ℝ (Fin 4)
  let G := Matrix.unitaryGroup (Fin 4) ℝ
  let U := Metric.closedBall (0 : V) (Real.sqrt T)
  let S := Metric.sphere (0 : V) 1
  let P := U × S
  let : CompactSpace U := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let : CompactSpace P := inferInstanceAs (CompactSpace (U × S))
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  obtain ⟨μ, hμ, hprob, sample⟩ :=
    Davies704ShellR2.Radial.haar_rational_cubature (T := P) 4
  let : μ.IsHaarMeasure := hμ
  let : IsProbabilityMeasure μ := hprob
  let F (A : G × P) : V :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) A.1.val (A.2.2.val : V)
  have hF : Continuous F := by
    apply (PiLp.continuous_toLp 2 _).comp
    exact (continuous_subtype_val.comp continuous_fst).matrix_mulVec
      ((PiLp.continuous_ofLp 2 _).comp
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))
  let K : C(G × P, ℝ) :=
    ⟨fun A => Real.cos (2 * Real.pi * inner ℝ A.2.1.val (F A)),
      Real.continuous_cos.comp (continuous_const.mul
        ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).inner hF))⟩
  obtain ⟨n, hn, O, hO, err⟩ := sample K e he
  refine ⟨n, hn, O, hO, fun u v hu hv => ?_⟩
  let u' : V := toLp 2 u
  let v' : V := toLp 2 v
  have norm_u : ‖u'‖ = Real.sqrt (∑ j, (u j) ^ 2) := by
    rw [← EuclideanSpace.real_norm_sq_eq u', Real.sqrt_sq (norm_nonneg _)]
  have norm_v : ‖v'‖ = 1 := by
    have h := EuclideanSpace.real_norm_sq_eq v'
    change ‖v'‖ ^ 2 = ∑ j, (v j) ^ 2 at h
    change (∑ j, (v j) ^ 2) = 1 at hv
    rw [hv] at h
    nlinarith [norm_nonneg v']
  have u_mem : u' ∈ U := by
    change u' ∈ Metric.closedBall (0 : V) (Real.sqrt T)
    rw [Metric.mem_closedBall, dist_zero_right, norm_u]
    exact Real.sqrt_le_sqrt hu
  have v_mem : v' ∈ S := by
    change v' ∈ Metric.sphere (0 : V) 1
    rw [Metric.mem_sphere, dist_zero_right]
    exact norm_v
  let p : P := ⟨⟨u', u_mem⟩, ⟨v', v_mem⟩⟩
  let orbit (A : G) : V := Matrix.toEuclideanCLM (𝕜 := ℝ) A.val v'
  have hOrbit : Continuous orbit :=
    (PiLp.continuous_toLp 2 _).comp (continuous_subtype_val.matrix_mulVec continuous_const)
  obtain ⟨hν, hSphere, hInvariant⟩ :=
    Davies704RationalQuadrature.haar_orbit_law 4 μ v' norm_v
  let : IsProbabilityMeasure (μ.map orbit) := hν
  have exactIntegral :=
    Davies704ShellR2.SphereMoment.sphere_cosine_projection (0 : Fin 4) (by decide)
      (μ.map orbit) hSphere hInvariant (2 * Real.pi) u'
  rw [integral_map hOrbit.measurable.aemeasurable (by fun_prop), norm_u] at exactIntegral
  have kernel_eval (A : G) :
      K (A,p) = Real.cos (2 * Real.pi * ∑ k, u k * (A.val *ᵥ v) k) := by
    change Real.cos (2 * Real.pi * inner ℝ u' (orbit A)) = _
    rw [PiLp.inner_apply]
    simp [u', orbit, v', mul_comm]
  have average := (err p).le
  change |(n : ℝ)⁻¹ * ∑ i, K (O i,p) -
    (∫ A, Real.cos (2 * Real.pi * inner ℝ u' (orbit A)) ∂μ)| ≤ e at average
  rw [exactIntegral] at average
  simpa only [kernel_eval, Nat.cast_ofNat] using average
