import OMAReductions.R_Arxiv_id2303_01089_conjecture_1_3_R1

/-!
# Proof of Fourier uniqueness for Borel probability measures on the unit circle

We prove `OMA.R_Arxiv_id2303_01089_conjecture_1_3_R1.H1`: if `μ` is a Borel probability measure
on `UnitAddCircle = ℝ / ℤ` whose nonzero Fourier coefficients `∫ x, fourier k x ∂μ` (`k ≠ 0`)
all vanish, then `μ = volume`.

1. Using translation invariance of `volume` and `fourier_add_half_inv_index`, every nonzero
   Fourier character has Lebesgue integral `0`, while `fourier 0 = 1` has integral `1` under
   both `μ` and `volume`.
2. By linearity, `∫ f ∂μ = ∫ f ∂volume` holds on the `ℂ`-linear span of `{fourier k | k : ℤ}`.
3. Integration against a finite measure on the compact space `UnitAddCircle` is continuous on
   `C(UnitAddCircle, ℂ)`, and `span_fourier_closure_eq_top` shows the trigonometric polynomials
   are uniformly dense, so `∫ f ∂μ = ∫ f ∂volume` for every `f : C(UnitAddCircle, ℂ)`.
4. Restricting to real-valued bounded continuous functions via `integral_ofReal` and applying
   `MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure` concludes `μ = volume`.

Credit: @IvanWest33
-/

namespace OMA.FurstenbergFourierUniqueness

open MeasureTheory UnitAddCircle

private lemma integrable_continuousMap (ν : Measure UnitAddCircle) [IsFiniteMeasure ν]
    (f : C(UnitAddCircle, ℂ)) : Integrable f ν :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma integral_fourier_volume_eq_zero {k : ℤ} (hk : k ≠ 0) :
    ∫ x : UnitAddCircle, fourier (T := (1 : ℝ)) k x ∂volume = 0 := by
  have hshift :
      ∫ x : UnitAddCircle, fourier (T := (1 : ℝ)) k (x + ↑((1 : ℝ) / 2 / k)) ∂volume =
        ∫ x : UnitAddCircle, fourier (T := (1 : ℝ)) k x ∂volume :=
    integral_add_right_eq_self (fun x : UnitAddCircle => fourier (T := (1 : ℝ)) k x)
      (↑((1 : ℝ) / 2 / k) : UnitAddCircle)
  have hneg :
      ∫ x : UnitAddCircle, fourier (T := (1 : ℝ)) k (x + ↑((1 : ℝ) / 2 / k)) ∂volume =
        -∫ x : UnitAddCircle, fourier (T := (1 : ℝ)) k x ∂volume := by
    have hpt :
        (fun x : UnitAddCircle => fourier (T := (1 : ℝ)) k (x + ↑((1 : ℝ) / 2 / k))) =
          fun x : UnitAddCircle => -fourier (T := (1 : ℝ)) k x := by
      ext x
      exact fourier_add_half_inv_index hk (by norm_num : (0 : ℝ) < 1) x
    rw [hpt, integral_neg]
  have heq :
      ∫ x : UnitAddCircle, fourier (T := (1 : ℝ)) k x ∂volume =
        -∫ x : UnitAddCircle, fourier (T := (1 : ℝ)) k x ∂volume :=
    hshift.symm.trans hneg
  exact CharZero.eq_neg_self_iff.mp heq

private lemma continuous_integral_continuousMap (ν : Measure UnitAddCircle) [IsFiniteMeasure ν] :
    Continuous (fun f : C(UnitAddCircle, ℂ) => ∫ x : UnitAddCircle, f x ∂ν) := by
  refine Metric.continuous_iff.mpr fun f ε hε => ?_
  refine ⟨ε / (ν.real Set.univ + 1), by positivity, fun g hfg => ?_⟩
  rw [dist_eq_norm, ← integral_sub (integrable_continuousMap ν g) (integrable_continuousMap ν f)]
  calc ‖∫ x : UnitAddCircle, (g x - f x) ∂ν‖
      ≤ ∫ x : UnitAddCircle, ‖g x - f x‖ ∂ν := norm_integral_le_integral_norm _
    _ ≤ ∫ _ : UnitAddCircle, ‖g - f‖ ∂ν := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
          (integrable_const _) (Filter.Eventually.of_forall fun x => ?_)
        exact ContinuousMap.norm_coe_le_norm (g - f) x
    _ = ν.real Set.univ * ‖g - f‖ := by simp [integral_const]
    _ < ε := by
        rw [dist_eq_norm] at hfg
        have hnn : 0 ≤ ν.real Set.univ := ENNReal.toReal_nonneg
        have h1 : ν.real Set.univ < ν.real Set.univ + 1 := lt_add_one _
        have h2 : ν.real Set.univ * ‖g - f‖ ≤ (ν.real Set.univ + 1) * ‖g - f‖ :=
          mul_le_mul_of_nonneg_right h1.le (norm_nonneg _)
        have h3 : (ν.real Set.univ + 1) * ‖g - f‖ <
            (ν.real Set.univ + 1) * (ε / (ν.real Set.univ + 1)) :=
          mul_lt_mul_of_pos_left hfg (by positivity)
        have h4 : (ν.real Set.univ + 1) * (ε / (ν.real Set.univ + 1)) = ε := by field_simp
        linarith

end OMA.FurstenbergFourierUniqueness

theorem OMA.solution : OMA.R_Arxiv_id2303_01089_conjecture_1_3_R1.H1 := by
  open MeasureTheory UnitAddCircle OMA.FurstenbergFourierUniqueness in
  intro μ hμ hfourier
  have hvol_prob : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
    IsProbabilityMeasure.mk UnitAddCircle.measure_univ
  have hvol_fin : IsFiniteMeasure (volume : Measure UnitAddCircle) := inferInstance
  have hchar : ∀ k : ℤ,
      ∫ x : UnitAddCircle, fourier (T := (1 : ℝ)) k x ∂μ =
        ∫ x : UnitAddCircle, fourier (T := (1 : ℝ)) k x ∂volume := by
    intro k
    by_cases hk : k = 0
    · subst hk
      have h0 : (fun x : UnitAddCircle => fourier (T := (1 : ℝ)) 0 x) = fun _ => (1 : ℂ) := by
        ext x
        exact fourier_zero
      rw [h0, integral_const, integral_const]
      simp [Measure.real, measure_univ]
    · rw [hfourier k hk, integral_fourier_volume_eq_zero hk]
  have hspan :
      ∀ f ∈ Submodule.span ℂ (Set.range (fourier (T := (1 : ℝ)))),
        ∫ x : UnitAddCircle, f x ∂μ = ∫ x : UnitAddCircle, f x ∂volume := by
    intro f hf
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨k, rfl⟩
      exact hchar k
    · simp
    · intro g₁ g₂ _ _ hg₁ hg₂
      change ∫ x : UnitAddCircle, (g₁ x + g₂ x) ∂μ = ∫ x : UnitAddCircle, (g₁ x + g₂ x) ∂volume
      rw [integral_add (integrable_continuousMap μ g₁) (integrable_continuousMap μ g₂),
        integral_add (integrable_continuousMap volume g₁) (integrable_continuousMap volume g₂),
        hg₁, hg₂]
    · intro c g _ hg
      change ∫ x : UnitAddCircle, (c • g x) ∂μ = ∫ x : UnitAddCircle, (c • g x) ∂volume
      rw [integral_smul, integral_smul, hg]
  have hclosed :
      IsClosed {f : C(UnitAddCircle, ℂ) |
        ∫ x : UnitAddCircle, f x ∂μ = ∫ x : UnitAddCircle, f x ∂volume} :=
    isClosed_eq (continuous_integral_continuousMap μ) (continuous_integral_continuousMap volume)
  have hall_C :
      ∀ f : C(UnitAddCircle, ℂ),
        ∫ x : UnitAddCircle, f x ∂μ = ∫ x : UnitAddCircle, f x ∂volume := by
    have hdense :
        closure (Submodule.span ℂ (Set.range (fourier (T := (1 : ℝ)))) :
          Set C(UnitAddCircle, ℂ)) = Set.univ := by
      have htop := @span_fourier_closure_eq_top (1 : ℝ) ⟨by norm_num⟩
      have hmem : ∀ f : C(UnitAddCircle, ℂ),
          f ∈ (Submodule.span ℂ (Set.range (fourier (T := (1 : ℝ))))).topologicalClosure := by
        intro f
        rw [htop]
        trivial
      ext f
      exact ⟨fun _ => Set.mem_univ f, fun _ => hmem f⟩
    have hsub :
        closure (Submodule.span ℂ (Set.range (fourier (T := (1 : ℝ)))) :
          Set C(UnitAddCircle, ℂ)) ⊆
          {f : C(UnitAddCircle, ℂ) |
            ∫ x : UnitAddCircle, f x ∂μ = ∫ x : UnitAddCircle, f x ∂volume} :=
      closure_minimal hspan hclosed
    rw [hdense] at hsub
    intro f
    exact hsub (Set.mem_univ f)
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  let F : C(UnitAddCircle, ℂ) :=
    ⟨fun x => (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  have hF : ∫ x : UnitAddCircle, (f x : ℂ) ∂μ = ∫ x : UnitAddCircle, (f x : ℂ) ∂volume :=
    hall_C F
  have h1 := Complex.ofRealCLM.integral_comp_comm
    (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) (μ := μ)
  have h2 := Complex.ofRealCLM.integral_comp_comm
    (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) (μ := volume)
  exact Complex.ofReal_injective (h1.symm.trans (hF.trans h2))
