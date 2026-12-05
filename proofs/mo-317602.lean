import OMAStatements.S_mo_317602

namespace OMA.X_mo_317602

open OMA.S_mo_317602 MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators ProbabilityTheory

noncomputable abbrev coordinateLaw (σ : ℝ) : Measure ℝ :=
  gaussianReal 0 (noiseVariance σ)

instance coordinate_probability (σ : ℝ) : IsProbabilityMeasure (coordinateLaw σ) := by
  exact instIsProbabilityMeasureGaussianReal 0 (noiseVariance σ)

theorem coordinate_second_moment (σ : ℝ) :
    (∫⁻ x, ENNReal.ofReal (x ^ 2) ∂coordinateLaw σ) = ENNReal.ofReal (σ ^ 2) := by
  have hLp : MemLp (id : ℝ → ℝ) 2 (coordinateLaw σ) :=
    memLp_id_gaussianReal 2
  have hSq : Integrable (fun x : ℝ => x ^ 2) (coordinateLaw σ) := hLp.integrable_sq
  rw [← ofReal_integral_eq_lintegral_ofReal hSq
    (Filter.Eventually.of_forall fun x : ℝ => sq_nonneg x)]
  have h := variance_fun_id_gaussianReal (μ := 0) (v := noiseVariance σ)
  have hmeas : Measurable (fun x : ℝ => x) := measurable_id
  rw [variance_eq_integral hmeas.aemeasurable, integral_id_gaussianReal] at h
  change (∫ x, (x - 0) ^ 2 ∂coordinateLaw σ) = σ ^ 2 at h
  simp only [sub_zero] at h
  exact congrArg ENNReal.ofReal h

theorem noise_second_moment (d : ℕ) (σ : ℝ) :
    (∫⁻ z, ENNReal.ofReal (‖z‖ ^ 2) ∂noise d σ) = ENNReal.ofReal (σ ^ 2 * d) := by
  unfold noise
  rw [lintegral_map (by fun_prop) (by fun_prop)]
  simp_rw [EuclideanSpace.real_norm_sq_eq, ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  rw [lintegral_finsetSum _ (fun i _ => by fun_prop)]
  have hcoord (i : Fin d) :
      (∫⁻ z : Fin d → ℝ, ENNReal.ofReal (z i ^ 2)
        ∂Measure.pi (fun _ : Fin d => coordinateLaw σ)) = ENNReal.ofReal (σ ^ 2) := by
    haveI : ∀ _ : Fin d, IsProbabilityMeasure (coordinateLaw σ) :=
      fun _ => coordinate_probability σ
    have hEval := (measurePreserving_eval (μ := fun _ : Fin d => coordinateLaw σ) i).lintegral_comp
      (show Measurable (fun x : ℝ => ENNReal.ofReal (x ^ 2)) by fun_prop)
    exact hEval.trans (coordinate_second_moment σ)
  simp only [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_comm, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (sq_nonneg σ)]

instance noise_probability (d : ℕ) (σ : ℝ) : IsProbabilityMeasure (noise d σ) := by
  unfold noise
  haveI : ∀ _ : Fin d, IsProbabilityMeasure (gaussianReal 0 (noiseVariance σ)) :=
    fun _ => coordinate_probability σ
  exact Measure.isProbabilityMeasure_map (by fun_prop)

instance centerIndex_probability (k : ℕ) [Nonempty (Fin k)] :
    IsProbabilityMeasure (centerIndex k) := by
  unfold centerIndex
  infer_instance

theorem measurable_centers {d k : ℕ} (θ : Fin k → E d) : Measurable θ :=
  Measurable.of_discrete

theorem measurable_cost (d : ℕ) : Measurable (squaredDistance d) := by
  unfold squaredDistance
  fun_prop

theorem sample_cost {d k : ℕ} [Nonempty (Fin k)] (σ : ℝ) (θ : Fin k → E d) :
    (∫⁻ p : E d × Fin k, ENNReal.ofReal (‖(p.1 + θ p.2) - θ p.2‖ ^ 2)
      ∂(noise d σ).prod (centerIndex k)) = ENNReal.ofReal (σ ^ 2 * d) := by
  simp only [add_sub_cancel_right]
  rw [← lintegral_map (g := Prod.fst) (f := fun z : E d => ENNReal.ofReal (‖z‖ ^ 2))
    (by fun_prop) measurable_fst,
    Measure.map_fst_prod, measure_univ, one_smul]
  exact noise_second_moment d σ

theorem cost_upper {d k : ℕ} [Nonempty (Fin k)] (σ : ℝ) (θ : Fin k → E d) :
    transportSquare (mixture σ θ) (centers θ) ≤ ENNReal.ofReal (σ ^ 2 * d) := by
  let μ := (noise d σ).prod (centerIndex k)
  let T : E d × Fin k → E d × E d := fun p => (p.1 + θ p.2, θ p.2)
  have hT : Measurable T := by
    have hθ : Measurable (fun p : E d × Fin k => θ p.2) :=
      (measurable_centers θ).comp measurable_snd
    exact (measurable_fst.add hθ).prodMk hθ
  apply sInf_le
  refine ⟨μ.map T, ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst hT]
    rfl
  · rw [Measure.map_map measurable_snd hT]
    change μ.map (θ ∘ Prod.snd) = centers θ
    rw [← Measure.map_map (measurable_centers θ) measurable_snd]
    simp [μ, centers]
  · rw [lintegral_map (measurable_cost d) hT]
    exact (sample_cost σ θ).symm

theorem dirac_cost_lower {d : ℕ} (P : Measure (E d)) :
    (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂P) ≤ transportSquare P (Measure.dirac 0) := by
  apply le_sInf
  rintro c ⟨γ, hfst, hsnd, rfl⟩
  have hstd : ∀ᵐ y ∂γ.map Prod.snd, y = (0 : E d) := by
    rw [hsnd, ae_dirac_eq]
    simp
  have hsecond : ∀ᵐ p : E d × E d ∂γ, p.2 = 0 :=
    (ae_map_iff measurable_snd.aemeasurable (measurableSet_singleton (0 : E d))).1 hstd
  rw [← hfst, lintegral_map (by fun_prop) measurable_fst]
  apply le_of_eq
  apply lintegral_congr_ae
  filter_upwards [hsecond] with p hp
  simp [squaredDistance, hp]

theorem cost_sharp {d k : ℕ} [Nonempty (Fin k)] (σ : ℝ) :
    transportSquare (mixture σ (fun _ : Fin k => (0 : E d)))
      (centers (fun _ : Fin k => (0 : E d))) = ENNReal.ofReal (σ ^ 2 * d) := by
  apply le_antisymm (cost_upper σ _)
  have hmix : mixture σ (fun _ : Fin k => (0 : E d)) = noise d σ := by
    unfold mixture
    simp only [add_zero, Measure.map_fst_prod, measure_univ, one_smul]
  have hcent : centers (fun _ : Fin k => (0 : E d)) = Measure.dirac 0 := by
    simp [centers, Measure.map_const]
  rw [hmix, hcent, ← noise_second_moment d σ]
  exact dirac_cost_lower _

end OMA.X_mo_317602

open OMA.S_mo_317602 OMA.X_mo_317602

theorem OMA.solution : type_of% @OMA.S_mo_317602.main := by
  intro d k _ hk σ _
  letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  constructor
  · exact ⟨fun _ => 0, cost_sharp σ⟩
  · rintro _ ⟨θ, rfl⟩
    exact cost_upper σ θ
