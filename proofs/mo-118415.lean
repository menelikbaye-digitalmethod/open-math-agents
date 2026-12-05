import OMAStatements.S_mo_118415
import Mathlib

-- Problem: small-ball bound for expected squared residual.
-- Pointwise in x: residual <= r^2 if some sample lies in the ball (take c = indicator of that sample),
-- else residual <= |x|^2 (c = 0); the latter event has measure mu(ball^c)^n.

open MeasureTheory OMA.S_mo_118415

theorem OMA.solution : type_of% @OMA.S_mo_118415.main := by
  intro d n μ _ r
  have b (x : EuclideanSpace ℝ (Fin d)) : (∫⁻ s, residual x s ∂Measure.pi fun _ : Fin n => μ) ≤
      r^2 + (edist x 0)^2 * μ (Metric.eball x r)ᶜ ^ n := by
    let A := Set.univ.pi fun _ : Fin n => (Metric.eball x r)ᶜ
    calc _ ≤ ∫⁻ s, r^2 + A.indicator (fun _ => (edist x 0)^2) s ∂Measure.pi fun _ : Fin n => μ := by
          refine lintegral_mono fun s => ?_
          by_cases hs : s ∈ A
          · rw [Set.indicator_of_mem hs]
            exact le_add_left (by simpa [OMA.S_mo_118415.residual] using iInf_le (fun c : Fin n → ℝ => edist x (∑ i, c i • s i)^2) 0)
          · rw [Set.indicator_of_notMem hs, add_zero]
            obtain ⟨j, hj⟩ : ∃ j, s j ∈ Metric.eball x r := by
              by_contra! h; exact hs fun j _ => h j
            refine le_trans ?_ (pow_le_pow_left' (by rw [edist_comm]; exact (Metric.mem_eball.1 hj).le : edist x (s j) ≤ r) 2)
            simpa [OMA.S_mo_118415.residual, ite_smul] using iInf_le (fun c : Fin n → ℝ => edist x (∑ i, c i • s i)^2) fun i => if i = j then 1 else 0
      _ = _ := by
        rw [lintegral_add_left measurable_const, lintegral_indicator_const (MeasurableSet.univ_pi fun _ => Metric.isOpen_eball.measurableSet.compl)]
        simp
  exact (lintegral_mono b).trans_eq (by rw [lintegral_add_left measurable_const]; simp)
