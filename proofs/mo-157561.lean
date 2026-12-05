import OMAStatements.S_mo_157561


open OMA.S_mo_157561
open MeasureTheory ProbabilityTheory
open scoped NNReal


private theorem marginal (v : ℝ≥0) :
    (∫ x, clip x * clip x ∂gaussianReal 0 v) ≠ 1 := by
  by_cases hv : v = 0
  · subst v; norm_num [gaussianReal_zero_var, clip]
  let F : ℝ → ℝ := fun x => clip x * clip x
  have hF : Continuous F := by unfold F clip; fun_prop
  have hb (x : ℝ) : F x ≤ 1 := by
    have l : -1 ≤ clip x := le_max_left _ _
    have u : clip x ≤ 1 := max_le (by norm_num) (min_le_left _ _)
    dsimp [F]
    nlinarith [mul_nonneg (sub_nonneg.mpr u) (show 0 ≤ clip x + 1 by linarith)]
  have hi : Integrable F (gaussianReal 0 v) := Integrable.of_bound hF.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs, F, abs_of_nonneg (mul_self_nonneg (clip x))] using hb x)
  intro h
  have hae := (integral_eq_iff_of_ae_le hi (integrable_const (1 : ℝ))
    (Filter.Eventually.of_forall hb)).mp (by simpa [F] using h)
  have hvol := (gaussianReal_absolutelyContinuous' 0 hv).ae_le hae
  have he := (hF.ae_eq_iff_eq volume continuous_const).mp hvol
  have z := congrFun he 0
  norm_num [F, clip] at z

theorem OMA.solution : type_of% @OMA.S_mo_157561.main := by
  let v : Fin 2 → Fin 2 → ℝ := ![![1,1], ![1,-1]]
  have hs : sample v = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [sample, v, clip, Fin.sum_univ_two, Matrix.one_apply]
  refine ⟨v, hs, hs ▸ Matrix.PosDef.one, ?_⟩
  intro S hS heq
  have he := congrFun (congrFun (heq.trans hs) 0) 0
  change (∫ x : EuclideanSpace ℝ (Fin 2), clip (x 0) * clip (x 0)
    ∂multivariateGaussian 0 S) = 1 at he
  have hm := measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin 2)))
    (i := 0) hS.posSemidef
  have hmap := integral_map (μ := multivariateGaussian 0 S) (f := fun t : ℝ => clip t * clip t) hm.measurable.aemeasurable
    (by unfold clip; fun_prop)
  rw [hm.map_eq] at hmap
  apply marginal (S 0 0).toNNReal
  simpa using hmap.trans he
