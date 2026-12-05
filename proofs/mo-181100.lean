import OMAStatements.S_mo_181100

open OMA.S_mo_181100

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

private theorem rectangle_meas (n : ℕ) (a b : ℝ) : MeasurableSet (rectangle n a b) := by
  have he (j : Fin (n+1)) : Measurable (fun z : EuclideanSpace ℝ (Fin (n+1)) => z j) :=
    (PiLp.continuous_apply 2 _ j).measurable
  change MeasurableSet ({z : EuclideanSpace ℝ (Fin (n+1)) | z 0 ≤ min a b} ∩
    {z | ∀ j : Fin n, z j.succ ≤ a})
  refine (measurableSet_le (he 0) measurable_const).inter ?_
  have hr : {z : EuclideanSpace ℝ (Fin (n+1)) | ∀ j : Fin n, z j.succ ≤ a} =
      ⋂ j : Fin n, {z : EuclideanSpace ℝ (Fin (n+1)) | z j.succ ≤ a} := by ext; simp
  rw [hr]
  exact MeasurableSet.iInter fun j => measurableSet_le (he j.succ) measurable_const

theorem OMA.solution : type_of% @OMA.S_mo_181100.main := by
  intro Ω _ P _ T H hT _ X hm hX q hq a b
  let e := lastTime T hT
  let : Nonempty (Time T) := ⟨e⟩
  let E (n : ℕ) := {ω : Ω | X ω e ≤ min a b ∧ ∀ j : Fin n, X ω (q j.val) ≤ a}
  have hh (n : ℕ) : MeasurableSet (E n) := by
    change MeasurableSet ({ω : Ω | X ω e ≤ min a b} ∩ {ω | ∀ j : Fin n, X ω (q j.val) ≤ a})
    refine (measurableSet_le (hm _) measurable_const).inter ?_
    have : {ω : Ω | ∀ j : Fin n, X ω (q j.val) ≤ a} =
        ⋂ j : Fin n, {ω : Ω | X ω (q j.val) ≤ a} := by ext; simp
    rw [this]
    exact MeasurableSet.iInter fun j => measurableSet_le (hm _) measurable_const
  have hanti : Antitone E := by
    intro m n h ω hw
    exact ⟨hw.1, fun j => hw.2 ⟨j.val, lt_of_lt_of_le j.isLt h⟩⟩
  have cap : (⋂ n, E n) = {ω : Ω | (⨆ t : Time T, X ω t) ≤ a ∧ X ω e ≤ b} := by
    ext ω
    rw [Set.mem_iInter]
    change (∀ n, X ω e ≤ min a b ∧ ∀ j : Fin n, X ω (q j.val) ≤ a) ↔ _
    have bounded : BddAbove (Set.range fun t : Time T => X ω t) :=
      (isCompact_range (X ω).continuous).bddAbove
    change _ ↔ (⨆ t : Time T, X ω t) ≤ a ∧ X ω e ≤ b
    rw [ciSup_le_iff bounded]
    constructor
    · intro h
      refine ⟨fun t => hq.induction_on t (isClosed_le (X ω).continuous continuous_const) ?_,
        (le_min_iff.mp (h 0).1).2⟩
      intro i
      exact (h (i+1)).2 ⟨i, Nat.lt_succ_self _⟩
    · rintro ⟨h, hb⟩ n
      exact ⟨le_min (h _) hb, fun j => h _⟩
  have hstage (n : ℕ) : P (E n) =
      (multivariateGaussian 0 (cov H (sampleTimes q e n))) (rectangle n a b) := by
    simpa [E, vector, sampleTimes, rectangle] using
      (hX (n+1) (sampleTimes q e n)).measure_eq (p := fun z => z ∈ rectangle n a b)
        (rectangle_meas n a b)
  have ht := tendsto_measure_iInter_atTop (μ := P) (fun n => (hh n).nullMeasurableSet)
    hanti ⟨0, measure_ne_top _ _⟩
  rw [cap] at ht
  simpa only [Function.comp_def, hstage, e] using ht
