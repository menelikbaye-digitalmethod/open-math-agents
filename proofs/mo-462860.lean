import OMAStatements.S_mo_462860

-- Credit: @BulletproofXXII

open TopologicalSpace OMA.S_mo_462860 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_462860.main) := by
  intro h
  let E := EuclideanSpace ℝ (Fin 1)
  let Ω : Opens E := ⊤
  let D := TestFunction Ω ℝ ⊤
  let T : D →L[ℝ] BoundedContinuousFunction E ℝ := TestFunction.toBoundedContinuousFunctionCLM ℝ
  have hU : T ⁻¹' Metric.ball 0 1 ∈ @nhds D (weakTop Ω) 0 := by
    rw [← h 1 Ω]
    exact IsOpen.mem_nhds (Metric.isOpen_ball.preimage T.continuous) (by simp)
  rw [weakTop, nhds_iInf, Filter.mem_iInf] at hU
  obtain ⟨I, hI, V, hV, hUV⟩ := hU
  have : Finite I := hI.to_subtype
  let L : D →ₗ[ℝ] (I → ℝ) := LinearMap.pi (fun i => i.1.1)
  have hker : LinearMap.ker L = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro φ hφ
    have hmem (a : ℝ) : a • φ ∈ T ⁻¹' Metric.ball 0 1 := by
      rw [hUV, Set.mem_iInter]
      intro i
      have hi := hV i
      rw [nhds_induced, Filter.mem_comap'] at hi
      have hz : i.1.1 φ = 0 := congrFun hφ i
      exact (mem_of_mem_nhds hi) (by simp [hz])
    apply TestFunction.injective_toBoundedContinuousFunctionCLM ℝ
    change T φ = T 0
    rw [map_zero]
    by_contra hne
    have hn := (norm_pos_iff.mpr hne).ne'
    have hb := hmem ‖T φ‖⁻¹
    change dist (T (‖T φ‖⁻¹ • φ)) 0 < 1 at hb
    rw [map_smul, dist_zero_right, norm_smul, norm_inv, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ hn] at hb
    exact (lt_irrefl 1) hb
  let c (j : ℕ) : E := EuclideanSpace.single 0 (j : ℝ)
  let bump (j : ℕ) : ContDiffBump (c j) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let f (j : ℕ) : D := ⟨bump j, (bump j).contDiff, (bump j).hasCompactSupport, by simp [Ω]⟩
  let ev (j : ℕ) : Module.Dual ℝ D :=
    (BoundedContinuousFunction.evalCLM ℝ (c j)).toLinearMap ∘ₗ T.toLinearMap
  have hli : LinearIndependent ℝ f := by
    apply LinearIndependent.of_pairwise_dual_eq_zero_one f ev
    · intro i j hij
      change bump j (c i) = 0
      apply (bump j).zero_of_le_dist
      change 1 ≤ dist (EuclideanSpace.single (0 : Fin 1) (i : ℝ)) (EuclideanSpace.single 0 (j : ℝ))
      rw [PiLp.dist_single_same, Real.dist_eq]
      have hZ : (i : ℤ) ≠ (j : ℤ) := by exact_mod_cast hij
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hZ)
    · intro i
      change bump i (c i) = 1
      apply (bump i).one_of_mem_closedBall
      simp [bump]
  exact Module.Finite.not_linearIndependent_of_infinite _ (hli.map' L hker)
