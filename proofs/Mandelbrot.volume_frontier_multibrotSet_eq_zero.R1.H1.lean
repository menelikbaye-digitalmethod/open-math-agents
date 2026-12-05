import OMAReductions.R_Mandelbrot_volume_frontier_multibrotSet_eq_zero_R1
import Mathlib

open MeasureTheory Mandelbrot Filter Bornology

lemma OMA.Mand.not_tendsto_of_bdd (f : ℕ → ℂ) (B : ℝ) (hB : ∀ k, ‖f k‖ ≤ B) :
    ¬ Tendsto f atTop (cobounded ℂ) := by
  intro h
  have h2 := (tendsto_norm_cobounded_atTop.comp h).eventually_gt_atTop B
  obtain ⟨k, hk⟩ := h2.exists
  exact absurd (hB k) (not_le.2 hk)

theorem OMA.solution : OMA.R_Mandelbrot_volume_frontier_multibrotSet_eq_zero_R1.H1 := by
  intro n hn
  interval_cases n
  · have hset : multibrotSet 0 = Set.univ := by
      ext c
      simp only [multibrotSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      apply OMA.Mand.not_tendsto_of_bdd _ ‖1 + c‖
      intro k
      cases k with
      | zero => simp
      | succ k => rw [Function.iterate_succ_apply', pow_zero]
    rw [hset, frontier_univ, measure_empty]
  · have hiter : ∀ c : ℂ, ∀ k : ℕ, (fun z : ℂ => z ^ 1 + c)^[k] 0 = (k : ℂ) * c := by
      intro c k
      induction k with
      | zero => simp
      | succ k ih => rw [Function.iterate_succ_apply', ih, pow_one]; push_cast; ring
    have hset : multibrotSet 1 = {0} := by
      ext c
      simp only [multibrotSet, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · intro h
        by_contra hc
        apply h
        rw [← tendsto_norm_atTop_iff_cobounded]
        simp only [hiter, norm_mul, Complex.norm_natCast]
        exact tendsto_natCast_atTop_atTop.atTop_mul_const (norm_pos_iff.2 hc)
      · rintro rfl
        apply OMA.Mand.not_tendsto_of_bdd _ 0
        intro k
        rw [hiter]
        simp
    rw [hset]
    exact measure_mono_null (frontier_subset_closure.trans (by rw [closure_singleton]))
      (measure_singleton 0)
