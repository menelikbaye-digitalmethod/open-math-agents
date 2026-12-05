import OMAStatements.S_mo_447539

open OMA.S_mo_447539 MeasureTheory Filter Set

namespace ExitLipschitz

theorem first_survivor (x y m : ℝ) (hxy : x ≤ y)
    (hx : x+m ∈ Icc (0:ℝ) 1) (hy : y+m ∈ Icc (0:ℝ) 1)
    (hExit : (x+m = 0 ∨ x+m = 1) ∨ (y+m = 0 ∨ y+m = 1)) :
    (x+m = 0 ∧ y+m = y-x) ∨ (y+m = 1 ∧ x+m = 1-(y-x)) := by
  rcases hExit with (hl | hu) | (hl | hu)
  · exact Or.inl ⟨hl, by linarith⟩
  · exact Or.inr ⟨by linarith [hy.2], by linarith [hy.2]⟩
  · exact Or.inl ⟨by linarith [hx.1], by linarith [hx.1]⟩
  · exact Or.inr ⟨hu, by linarith⟩

theorem log_cost_vs_clock (p : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hp : ∀ s ∈ Icc a b, 1 ≤ p s)
    (hCost : IntervalIntegrable (fun t => 1+Real.log (p t)) volume a b)
    (hClock : IntervalIntegrable p volume a b) :
    0 ≤ (∫ t in a..b, 1+Real.log (p t)) ∧
      (∫ t in a..b, 1+Real.log (p t)) ≤ (∫ t in a..b, p t) := by
  constructor
  · apply intervalIntegral.integral_nonneg hab
    intro t ht
    linarith [Real.log_nonneg (hp t ht)]
  · apply intervalIntegral.integral_mono_on hab hCost hClock
    intro t ht
    linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le (hp t ht))]

private theorem residual_clock {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (start step clock : Ω → ℝ)
    (hStart : Integrable (fun ω => potential (start ω)) μ)
    (hLin : Integrable (fun ω => (2*start ω-1)*step ω) μ)
    (hSq : Integrable (fun ω => (step ω)^2) μ)
    (hTerm : ∀ᵐ ω ∂μ, start ω+step ω ∈ Icc (0:ℝ) 1)
    (hMean : (∫ ω, (2*start ω-1)*step ω ∂μ) = 0)
    (hSquare : (∫ ω, (step ω)^2 ∂μ) = ∫ ω, clock ω ∂μ) :
    (∫ ω, clock ω ∂μ) ≤ ∫ ω, potential (start ω) ∂μ := by
  have he (ω : Ω) : potential (start ω+step ω) =
      potential (start ω) - (2*start ω-1)*step ω - (step ω)^2 := by
    unfold potential
    ring
  have h0 : 0 ≤ ∫ ω, potential (start ω+step ω) ∂μ := by
    apply integral_nonneg_of_ae
    filter_upwards [hTerm] with ω hw
    exact mul_nonneg hw.1 (sub_nonneg.mpr hw.2)
  simp_rw [he] at h0
  change (0:ℝ) ≤ ∫ ω, ((fun ω => potential (start ω)) -
    (fun ω => (2*start ω-1)*step ω)) ω - (step ω)^2 ∂μ at h0
  rw [integral_sub (hStart.sub hLin) hSq, integral_sub' hStart hLin, hMean, hSquare] at h0
  linarith

theorem expectation_lipschitz {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Cx Cy clock start step : Ω → ℝ) (δ : ℝ)
    (hδ : δ ∈ Icc (0:ℝ) 1)
    (hCx : Integrable Cx μ) (hCy : Integrable Cy μ) (hClock : Integrable clock μ)
    (hStart : Integrable (fun ω => potential (start ω)) μ)
    (hLin : Integrable (fun ω => (2*start ω-1)*step ω) μ)
    (hSq : Integrable (fun ω => (step ω)^2) μ)
    (hWhich : ∀ᵐ ω ∂μ, start ω = 0 ∨ start ω = δ ∨ start ω = 1-δ)
    (hTerm : ∀ᵐ ω ∂μ, start ω+step ω ∈ Icc (0:ℝ) 1)
    (hMean : (∫ ω, (2*start ω-1)*step ω ∂μ) = 0)
    (hSquare : (∫ ω, (step ω)^2 ∂μ) = ∫ ω, clock ω ∂μ)
    (hPath : ∀ᵐ ω ∂μ, |Cx ω-Cy ω| ≤ clock ω/2) :
    |(∫ ω, Cx ω ∂μ)-(∫ ω, Cy ω ∂μ)| ≤ δ*(1-δ)/2 := by
  have hF := residual_clock μ start step clock hStart hLin hSq hTerm hMean hSquare
  have hP : (∫ ω, potential (start ω) ∂μ) ≤ δ*(1-δ) := by
    calc
      _ ≤ (∫ _ : Ω, δ*(1-δ) ∂μ) := integral_mono_ae hStart (integrable_const _) (by
        filter_upwards [hWhich] with ω how
        rcases how with h | h | h <;> rw [h] <;> unfold potential
        · simpa using mul_nonneg hδ.1 (sub_nonneg.mpr hδ.2)
        · rfl
        · nlinarith)
      _ = _ := by simp
  have hC : (∫ ω, |Cx ω-Cy ω| ∂μ) ≤ (∫ ω, clock ω ∂μ)/2 := by
    have h := integral_mono_ae (hCx.sub hCy).abs (hClock.div_const 2) hPath
    rwa [integral_div] at h
  calc
    _ = |∫ ω, Cx ω-Cy ω ∂μ| := by rw [integral_sub hCx hCy]
    _ ≤ (∫ ω, |Cx ω-Cy ω| ∂μ) := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (f := fun ω => Cx ω-Cy ω)
    _ ≤ _ := by linarith

end ExitLipschitz

theorem OMA.solution : type_of% @OMA.S_mo_447539.main := by
  refine ⟨ExitLipschitz.first_survivor, ExitLipschitz.log_cost_vs_clock, ?_⟩
  intro Ω _ μ _ Cx Cy A x z δ hδ hCx hCy hA hx hLin hSq hWhich hTerm hMean hSquare hPath
  exact ExitLipschitz.expectation_lipschitz μ Cx Cy A x z δ hδ hCx hCy hA
    hx hLin hSq hWhich hTerm hMean hSquare hPath
