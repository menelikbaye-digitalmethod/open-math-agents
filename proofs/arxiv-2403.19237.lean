import OMAStatements.S_arxiv_2403_19237

-- Counterexample to the optimality claim: P is uniform on {0, 3} and Q is the point mass at 1.
-- The rule that predicts the second class exactly when the target equals 1 is always right,
-- while the nearest-neighbour rule errs when x and the target are 0 and 3 in some order.

namespace OMA.P_arxiv_2403_19237

open MeasureTheory OMA.S_arxiv_2403_19237

noncomputable def P : Measure ℝ :=
  (1 / 2 : ENNReal) • Measure.dirac 0 + (1 / 2 : ENNReal) • Measure.dirac 3

noncomputable def Q : Measure ℝ := Measure.dirac 1

theorem probP : IsProbabilityMeasure P := by
  constructor
  simp [P, ENNReal.inv_two_add_inv_two]

theorem probQ : IsProbabilityMeasure Q := by
  unfold Q; infer_instance

theorem expP (f : ℝ → ℝ) : expected P f = (max (f 0) 0 + max (f 3) 0) / 2 := by
  unfold expected P
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac, lintegral_dirac, smul_eq_mul, smul_eq_mul]
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal', ENNReal.toReal_ofReal']
  simp
  ring

theorem expQ (f : ℝ → ℝ) : expected Q f = max (f 1) 0 := by
  unfold expected Q
  rw [lintegral_dirac, ENNReal.toReal_ofReal']

noncomputable def bayes : Rule := fun t => if t.2.1 = 1 then 0 else 1

theorem bayes_meas : Measurable bayes := by
  unfold bayes
  exact Measurable.ite (measurable_snd.fst (measurableSet_singleton 1)) measurable_const
    measurable_const

theorem acc_bayes : accuracy P Q bayes = 1 := by
  unfold accuracy
  simp only [expP, expQ, bayes]
  norm_num

theorem acc_nearest : accuracy P Q nearest = 3 / 4 := by
  unfold accuracy
  simp only [expP, expQ, nearest]
  norm_num [abs_of_pos, abs_of_neg]

theorem PneQ : P ≠ Q := by
  intro h
  have h1 : P {1} = Q {1} := by rw [h]
  simp [P, Q] at h1

end OMA.P_arxiv_2403_19237

open OMA.P_arxiv_2403_19237 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2403_19237.main) := by
  intro h
  have h2 := (h P Q probP probQ PneQ).2 bayes bayes_meas (by
    intro t
    unfold bayes
    split_ifs <;> norm_num)
  rw [acc_bayes, acc_nearest] at h2
  norm_num at h2
