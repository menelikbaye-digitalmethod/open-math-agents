import OMAStatements.S_mo_206583
import Mathlib
open OMA.S_mo_206583 Set MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_206583.main := by
  intro Ω _ P _ d B m n x a hm hmn _
  have marginal (t : ℝ) (ht : 0 ≤ t) : P.map (B.W t) = gaussianReal (d*t) t.toNNReal := by
    simpa [B.start] using B.law 0 t le_rfl ht
  have hn := hm.trans hmn.le
  constructor
  · rw [← marginal n hn, Measure.map_apply (B.meas n) measurableSet_Ioi]
    apply measure_mono
    intro ω h
    change x < B.W n ω at h
    exact lt_of_lt_of_le h (le_add_of_nonneg_right (abs_nonneg _))
  constructor
  · apply measure_mono
    intro ω h
    have he : B.W n ω ≤ pathMax B.W n ω := by
      apply le_csSup
      · exact (isCompact_Icc.image_of_continuousOn ((B.cont ω).mono (fun t ht => ht.1))).bddAbove
      · exact ⟨n, ⟨hn, le_rfl⟩, rfl⟩
    exact lt_of_lt_of_le h (add_le_add_left he _)
  · have hs : MeasurableSet {y : ℝ | a < |y|} := measurableSet_lt measurable_const measurable_id.abs
    rw [← marginal m hm, Measure.map_apply (B.meas m) hs]
    refine le_trans (measure_mono (t := {ω | x-a < pathMax B.W n ω} ∪ (B.W m ⁻¹' {y | a < |y|})) ?_) (measure_union_le _ _)
    intro ω h
    change x < pathMax B.W n ω + |B.W m ω| at h
    change x-a < pathMax B.W n ω ∨ a < |B.W m ω|
    by_cases hy : a < |B.W m ω|
    · exact Or.inr hy
    · exact Or.inl (by linarith [le_of_not_gt hy])
