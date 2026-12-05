import OMAStatements.S_mo_75850

open Topology OMA.S_mo_75850

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_75850.main) := by
  intro h
  set f0 : C(ℕ, unitInterval) := ContinuousMap.const ℕ 0
  have hSo : IsOpen[fineTopology ℕ unitInterval]
      {g : C(ℕ, unitInterval) | ∀ n, dist (f0 n) (g n) < 1 / (n + 1 : ℝ)} :=
    TopologicalSpace.isOpen_generateFrom_of_mem
      ⟨f0, fun n => 1 / (n + 1), continuous_of_discreteTopology, fun _ => by positivity, rfl⟩
  rw [h ℕ unitInterval isCompact_univ.isBounded, uniformTopology, isOpen_induced_iff] at hSo
  obtain ⟨V, hVo, hVS⟩ := hSo
  have hf0 : f0 ∈ {g : C(ℕ, unitInterval) | ∀ n, dist (f0 n) (g n) < 1 / (n + 1 : ℝ)} :=
    fun _ => by simp; positivity
  rw [← hVS] at hf0
  obtain ⟨ε, hε, hball⟩ := (UniformFun.hasBasis_nhds_of_basis ℕ unitInterval _
    Metric.uniformity_basis_dist).mem_iff.1 (hVo.mem_nhds hf0)
  let c : ℝ := min (ε / 2) 1
  have hc : 0 < c := lt_min (half_pos hε) one_pos
  have hce : c < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hg : ContinuousMap.const ℕ ⟨c, hc.le, min_le_right _ _⟩ ∈
      {g : C(ℕ, unitInterval) | ∀ n, dist (f0 n) (g n) < 1 / (n + 1 : ℝ)} := by
    rw [← hVS]
    exact hball fun _ => by simpa [f0, Subtype.dist_eq, abs_of_pos hc] using hce
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hc
  have := hg n
  simp only [f0, ContinuousMap.const_apply, Subtype.dist_eq, Real.dist_eq,
    Set.Icc.coe_zero, zero_sub, abs_neg, abs_of_pos hc] at this
  linarith
