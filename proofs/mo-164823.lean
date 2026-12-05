import OMAStatements.S_mo_164823
import Mathlib

open Filter Topology MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_164823.main := by
  intro f g M _ hS hM hlim
  have hnorm (n : ℕ) (x : UnitAddCircle) : ‖f n x‖ ≤ M := by
    have hseries := has_pointwise_sum_fourier_series_of_summable
      (Summable.of_norm (hS n)) x
    have hterms (k : ℤ) : ‖fourierCoeff (f n) k • fourier k x‖ =
        ‖fourierCoeff (f n) k‖ := by
      simp [Circle.norm_coe]
    rw [← hseries.tsum_eq]
    exact (norm_tsum_le_tsum_norm (by simpa only [hterms] using hS n)).trans
      (by simpa only [hterms] using hM n)
  have hcoeff (k : ℤ) :
      Tendsto (fun n => fourierCoeff (f n) k) atTop (𝓝 (fourierCoeff g k)) := by
    unfold fourierCoeff
    refine tendsto_integral_of_dominated_convergence (fun _ => M) ?_ (integrable_const M) ?_ ?_
    · intro n
      exact ((fourier (-k)).continuous.smul (f n).continuous).aestronglyMeasurable
    · intro n
      exact ae_of_all _ fun x => by simpa [Circle.norm_coe] using hnorm n x
    · exact ae_of_all _ fun x => tendsto_const_nhds.smul (hlim x)
  have hfinite (S : Finset ℤ) : (∑ k ∈ S, ‖fourierCoeff g k‖) ≤ M := by
    apply le_of_tendsto (tendsto_finsetSum S fun k _ => (hcoeff k).norm)
    exact Eventually.of_forall fun n =>
      ((hS n).sum_le_tsum S (fun _ _ => norm_nonneg _)).trans (hM n)
  exact ⟨summable_of_sum_le (fun _ => norm_nonneg _) hfinite,
    Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) hfinite⟩
