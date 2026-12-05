import OMAStatements.S_mo_289690

open OMA.S_mo_289690 MeasureTheory intervalIntegral

theorem OMA.solution : type_of% @OMA.S_mo_289690.main := by
  let p : ℝ → ℝ := fun x => 3 + x ^ 2
  let f : ℝ → ℝ := fun _ => 1
  let g : ℝ → ℝ := fun x => 1 - x ^ 2
  have hp : deriv p = fun x => 2 * x := by
    funext x
    simpa [p] using (((hasDerivAt_id x).pow 2).const_add 3).deriv
  have hg : deriv g = fun x => -(2 * x) := by
    funext x
    simpa [g] using ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).pow 2)).deriv
  have hgg (x : ℝ) : deriv (deriv g) x = -2 := by
    rw [hg]
    simpa using (((hasDerivAt_id x).const_mul (2 : ℝ)).neg).deriv
  refine ⟨p, f, g, by dsimp [p]; fun_prop, fun x => by dsimp [p]; positivity,
    ?_, ?_, ?_, ?_⟩
  · refine ⟨by dsimp [f]; fun_prop, rfl, by simp [f], fun x => ?_⟩
    simp [f, deriv_const]
  · refine ⟨by dsimp [g]; fun_prop, by norm_num [g], by rw [hg]; norm_num, fun x => ?_⟩
    rw [hgg, hp, hg]
    push_cast
    dsimp [p, g]
    ring
  · intro h
    have he := congrFun h 1
    norm_num [f, g] at he
  · have hv : (∫ x in (-1 : ℝ)..1, f x * g x) = 4 / 3 := by
      change (∫ x in (-1 : ℝ)..1, (1 : ℝ) * (1 - x ^ 2)) = 4 / 3
      simp only [one_mul]
      rw [intervalIntegral.integral_sub intervalIntegrable_const
        ((show Continuous (fun x : ℝ => x ^ 2) by fun_prop).intervalIntegrable _ _),
        intervalIntegral.integral_const, integral_pow]
      norm_num
    rw [hv]
    norm_num
