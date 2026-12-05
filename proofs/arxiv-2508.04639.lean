import OMAStatements.S_arxiv_2508_04639

open OMA.S_arxiv_2508_04639

private abbrev Coefficients := EuclideanSpace ℝ (Fin 2)

private noncomputable def realization : Coefficients →ₗ[ℝ] (ℝ → ℝ) where
  toFun v x := v 0 + v 1 * (x ^ 2 + 1)
  map_add' v w := by
    funext x
    change v 0 + w 0 + (v 1 + w 1) * (x ^ 2 + 1) =
      (v 0 + v 1 * (x ^ 2 + 1)) + (w 0 + w 1 * (x ^ 2 + 1))
    ring
  map_smul' r v := by
    funext x
    change r * v 0 + r * v 1 * (x ^ 2 + 1) = r * (v 0 + v 1 * (x ^ 2 + 1))
    ring

private lemma realization_injective : Function.Injective realization := by
  intro v w h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  change v 0 + v 1 * ((0 : ℝ) ^ 2 + 1) = w 0 + w 1 * (0 ^ 2 + 1) at h0
  change v 0 + v 1 * ((1 : ℝ) ^ 2 + 1) = w 0 + w 1 * (1 ^ 2 + 1) at h1
  norm_num at h0 h1
  apply (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 2)).injective
  funext i
  change v i = w i
  fin_cases i
  · change v 0 = w 0
    linarith
  · change v 1 = w 1
    linarith

private noncomputable def coordinateBasis : OrthonormalBasis (Fin 2) ℝ Coefficients :=
  EuclideanSpace.basisFun (Fin 2) ℝ

private lemma first_function : realization (coordinateBasis 0) = fun _ => 1 := by
  funext x
  change coordinateBasis 0 0 + coordinateBasis 0 1 * (x ^ 2 + 1) = 1
  simp [coordinateBasis, EuclideanSpace.basisFun_apply]

private lemma second_function : realization (coordinateBasis 1) = fun x => x ^ 2 + 1 := by
  funext x
  change coordinateBasis 1 0 + coordinateBasis 1 1 * (x ^ 2 + 1) = x ^ 2 + 1
  simp [coordinateBasis, EuclideanSpace.basisFun_apply]

private lemma deriv_second_function :
    deriv (fun x : ℝ => x ^ 2 + 1) = fun x => 2 * x := by
  funext x
  rw [deriv_add_const, deriv_pow_field]
  norm_num

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2508_04639.main) := by
  classical
  intro h
  have hm : ∀ v, Measurable (realization v) := by
    intro v
    apply Continuous.measurable
    change Continuous (fun x : ℝ => v 0 + v 1 * (x ^ 2 + 1))
    fun_prop
  have hs : (Submodule.span ℝ (Set.range coordinateBasis)).topologicalClosure = ⊤ := by
    rw [show Submodule.span ℝ (Set.range coordinateBasis) = ⊤ from coordinateBasis.toBasis.span_eq]
    simp
  obtain ⟨a, hreg, hfun, _⟩ := h ℝ Coefficients (Fin 2) realization coordinateBasis
    realization_injective hm coordinateBasis.orthonormal hs
  have horder : basisOrder (Fin 2) = some 2 := by
    have hf : Finite (Fin 2) := inferInstance
    simp [basisOrder, hf]
  rw [horder] at hreg hfun
  have hlead : a 2 0 = 1 := hreg.2.1 0
  have hfirst := hfun.1 0
  have hsecond := hfun.1 1
  rw [first_function] at hfirst
  rw [second_function] at hsecond
  have h0 : a 0 0 = 0 := by
    simpa [Solves, Finset.sum_range_succ, iteratedDeriv_succ, iteratedDeriv_zero,
      deriv_const, deriv_zero] using hfirst.2 (0 : ℝ)
  have hd : iteratedDeriv 1 (fun x : ℝ => x ^ 2 + 1) 0 = 0 := by
    rw [iteratedDeriv_one, deriv_second_function]
    norm_num
  have hdd : iteratedDeriv 2 (fun x : ℝ => x ^ 2 + 1) 0 = 2 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_second_function, deriv_const_mul_id]
  have hsecondAt := hsecond.2 (0 : ℝ)
  norm_num [Finset.sum_range_succ, iteratedDeriv_zero, hd, hdd, hlead, h0] at hsecondAt
