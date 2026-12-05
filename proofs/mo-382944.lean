import OMAStatements.S_mo_382944
import Mathlib

open Set

theorem OMA.solution : type_of% @OMA.S_mo_382944.main := by
  classical
  intro n Ω A f hA hne hf φ
  have hz (x : EuclideanSpace ℝ (Fin n)) : Metric.infDist x (frontier A) = 0 ↔ x ∈ frontier A := by
    rw [← Metric.mem_closure_iff_infDist_zero hne, isClosed_frontier.closure_eq]
  have habs (x : EuclideanSpace ℝ (Fin n)) : |φ x| = Metric.infDist x (frontier A) := by
    dsimp [φ]
    split_ifs <;> simp [abs_neg, abs_of_nonneg Metric.infDist_nonneg]
  have hzero (x : EuclideanSpace ℝ (Fin n)) : φ x = 0 ↔ x ∈ frontier A := by
    rw [← hz x, ← habs x, abs_eq_zero]
  refine ⟨fun x _ => habs x, ?_, ?_⟩
  · ext x
    exact and_congr_right fun _ => hzero x
  · intro x hx
    have hp : 0 < φ x ↔ x ∈ interior A := by
      by_cases ha : x ∈ A
      · have he : 0 < Metric.infDist x (frontier A) ↔ x ∈ interior A := by
          constructor
          · intro h
            by_contra hn
            exact h.ne' ((hz x).mpr ⟨subset_closure ha, hn⟩)
          · intro hi
            apply lt_of_le_of_ne Metric.infDist_nonneg
            intro eq
            exact ((hz x).mp eq.symm).2 hi
        simpa [φ, ha] using he
      · have hi : x ∉ interior A := fun h => ha (interior_subset h)
        simp [φ, ha, hi, not_lt.mpr (neg_nonpos.mpr Metric.infDist_nonneg)]
    have hp' := hp.trans (hf x hx).1.symm
    have hz' := (hzero x).trans (hf x hx).2.symm
    refine ⟨hp', ?_⟩
    constructor
    · intro h
      by_contra! hh
      rcases hh.eq_or_lt with hh | hh
      · exact (ne_of_lt h) (hz'.mpr hh.symm)
      · exact (not_lt_of_ge h.le) (hp'.mpr hh)
    · intro h
      by_contra! hh
      rcases hh.eq_or_lt with hh | hh
      · exact (ne_of_lt h) (hz'.mp hh.symm)
      · exact (not_lt_of_ge h.le) (hp'.mp hh)
