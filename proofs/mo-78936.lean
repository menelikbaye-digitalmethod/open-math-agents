import OMAStatements.S_mo_78936

open MeasureTheory ProbabilityTheory
open scoped NNReal

theorem OMA.solution : type_of% @OMA.S_mo_78936.main := by
  intro k d w hw m S hS
  dsimp only
  let G := fun a => multivariateGaussian (m a) (S a)
  have hLp (a : Fin k) (i : Fin d) :
      MemLp (fun x : EuclideanSpace ℝ (Fin d) => x i) 2 (G a) := by
    exact (memLp_id_gaussianReal' 2 (by norm_num)).comp_measurePreserving
      (measurePreserving_eval_multivariateGaussian (μ := m a) (i := i) (hS a))
  have hmean (a : Fin k) (i : Fin d) : (∫ x, x i ∂(G a)) = m a i := by
    let e : EuclideanSpace ℝ (Fin d) → ℝ := fun x => x i
    have he := measurePreserving_eval_multivariateGaussian (μ := m a) (i := i) (hS a)
    calc
      _ = ∫ y, y ∂(Measure.map e (G a)) := (integral_map he.measurable.aemeasurable
        (f := fun y : ℝ => y) (by fun_prop)).symm
      _ = _ := by rw [show Measure.map e (G a) = _ from he.map_eq, integral_id_gaussianReal]
  have splitInt (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : ∀ a, Integrable f (G a)) :
      (∫ x, f x ∂(∑ a, w a • G a)) = ∑ a, (w a : ℝ) * ∫ x, f x ∂(G a) := by
    rw [integral_finsetSum_measure (fun a _ => (hf a).smul_measure_nnreal)]
    simp [NNReal.smul_def]
  have hm (i : Fin d) : (∫ x, x i ∂(∑ a, w a • G a)) = ∑ a, (w a : ℝ) * m a i := by
    rw [splitInt _ (fun a => (hLp a i).integrable (by norm_num))]
    simp_rw [hmean]
  refine ⟨hm, ?_⟩
  intro i j
  change (∫ x, x i * x j ∂(∑ a, w a • G a)) - _ * _ = _
  rw [hm i, hm j, splitInt (fun x => x i * x j) (fun a => (hLp a i).integrable_mul (hLp a j))]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  have h := covariance_eval_multivariateGaussian (μ := m a) (hS a) i j
  rw [covariance_eq_sub (hLp a i) (hLp a j)] at h
  change (∫ x, x i * x j ∂(G a)) - (∫ x, x i ∂(G a)) * (∫ x, x j ∂(G a)) = _ at h
  rw [hmean, hmean] at h
  linarith
