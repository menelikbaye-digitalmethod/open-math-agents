import OMAStatements.S_mo_149352

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_149352.main := by
  intro n hn p hp
  refine ⟨fun _ => (1 : ℝ), locallyIntegrable_const 1, ?_, ?_⟩
  · have h0 : ∀ x : Fin n → ℝ, OMA.S_mo_149352.sharpMaximal (fun _ => (1 : ℝ)) x = 0 := by
      intro x
      unfold OMA.S_mo_149352.sharpMaximal
      refine le_antisymm ?_ zero_le
      refine iSup_le fun c => iSup_le fun r => iSup_le fun hr => iSup_le fun _ => ?_
      have : IsFiniteMeasure (volume.restrict (Metric.ball c r)) :=
        isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
      have : NeZero (volume.restrict (Metric.ball c r)) :=
        ⟨by
          intro h
          have := Measure.restrict_eq_zero.1 h
          exact (Metric.measure_ball_pos volume c hr).ne' this⟩
      rw [average_const]
      simp
    simp only [h0]
    rw [ENNReal.zero_rpow_of_pos (by linarith)]
    simp
  · have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    rw [memLp_const_iff (by simp; linarith) ENNReal.ofReal_ne_top]
    rw [not_or]
    refine ⟨one_ne_zero, ?_⟩
    rw [volume_pi, Measure.pi_univ]
    simp [Finset.prod_const, Finset.card_univ]
    omega
