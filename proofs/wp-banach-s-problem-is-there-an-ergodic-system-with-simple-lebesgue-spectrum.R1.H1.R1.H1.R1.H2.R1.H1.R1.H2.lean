import OMAReductions.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R1_H1_R1_H2_R1_H1_R1

-- Haar measure on the circle is a probability measure and continuous functions are integrable.
-- Then the integral of f - 1 and of 1 - sqrt f are both at most the integral of |f - 1|,
-- using 1 - sqrt x ≤ |x - 1| for x ≥ 0.

open MeasureTheory

namespace OMA.BanachH2Batch5

theorem one_sub_sqrt_le (x : ℝ) (hx : 0 ≤ x) : 1 - Real.sqrt x ≤ |x - 1| := by
  have hs := Real.sq_sqrt hx
  have h0 := Real.sqrt_nonneg x
  rcases le_total (Real.sqrt x) 1 with h | h
  · rw [abs_of_nonpos (by nlinarith)]
    nlinarith
  · have := abs_nonneg (x - 1)
    linarith

theorem integrable_of_cont (g : UnitAddCircle → ℝ) (hg : Continuous g) :
    Integrable g (AddCircle.haarAddCircle : Measure UnitAddCircle) :=
  hg.integrable_of_hasCompactSupport
    (IsCompact.of_isClosed_subset isCompact_univ (isClosed_tsupport g) (Set.subset_univ _))

end OMA.BanachH2Batch5

open OMA.BanachH2Batch5 in
theorem OMA.solution :
    OMA.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  unfold OMA.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2
  dsimp only
  intro f hf hnn e he
  have hfi := integrable_of_cont f hf
  have hai := integrable_of_cont (fun z => |f z - 1|) (by fun_prop)
  have hsi := integrable_of_cont (fun z => Real.sqrt (f z)) hf.sqrt
  have hc := integrable_const (μ := (AddCircle.haarAddCircle : Measure UnitAddCircle)) (1 : ℝ)
  have h1 : ∫ z, (f z - 1) ∂(AddCircle.haarAddCircle : Measure UnitAddCircle) =
      (∫ z, f z ∂(AddCircle.haarAddCircle : Measure UnitAddCircle)) - 1 := by
    rw [integral_sub hfi hc]; simp
  have h2 : ∫ z, (1 - Real.sqrt (f z)) ∂(AddCircle.haarAddCircle : Measure UnitAddCircle) =
      1 - ∫ z, Real.sqrt (f z) ∂(AddCircle.haarAddCircle : Measure UnitAddCircle) := by
    rw [integral_sub hc hsi]; simp
  have m1 : ∫ z, (f z - 1) ∂(AddCircle.haarAddCircle : Measure UnitAddCircle) ≤
      ∫ z, |f z - 1| ∂(AddCircle.haarAddCircle : Measure UnitAddCircle) :=
    integral_mono (hfi.sub hc) hai (fun z => le_abs_self _)
  have m2 : ∫ z, (1 - Real.sqrt (f z)) ∂(AddCircle.haarAddCircle : Measure UnitAddCircle) ≤
      ∫ z, |f z - 1| ∂(AddCircle.haarAddCircle : Measure UnitAddCircle) :=
    integral_mono (hc.sub hsi) hai (fun z => one_sub_sqrt_le (f z) (hnn z))
  constructor <;> linarith
