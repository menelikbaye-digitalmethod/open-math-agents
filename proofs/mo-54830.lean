import OMAStatements.S_mo_54830

open MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_54830.main := by
  intro n a b α β ha hb hα hβ
  letI (j : Fin n) : IsProbabilityMeasure (betaMeasure (α j) (β j)) :=
    isProbabilityMeasureBeta (hα j) (hβ j)
  have hEvent : MeasurableSet {p : ℝ × (Fin n → ℝ) | ∀ j, p.2 j < p.1} := by
    rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun j =>
      measurableSet_lt ((measurable_pi_apply j).comp measurable_snd) measurable_fst
  rw [Measure.prod_apply hEvent]
  apply lintegral_congr
  intro x
  have hs : Prod.mk x ⁻¹' {p : ℝ × (Fin n → ℝ) | ∀ j, p.2 j < p.1} =
      Set.univ.pi (fun _ : Fin n => Set.Iio x) := by
    ext y
    simp [Set.mem_pi]
  rw [hs, Measure.pi_pi]
