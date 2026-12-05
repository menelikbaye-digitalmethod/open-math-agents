import OMAStatements.S_mo_218992

open Filter Set
open scoped ENNReal Topology

theorem OMA.solution : type_of% @OMA.S_mo_218992.main := by
  intro 𝕜 _ X _ _ _ p hp htop
  letI : Fact (1 ≤ p) := ⟨hp.le⟩
  let Y : Type _ := lp (fun _ : ℕ => 𝕜) p
  have hpr : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp).ne' htop
  constructor
  · intro hc f hf
    obtain ⟨C, hC, hbd⟩ := hf
    let L : X →ₗ[𝕜] Y :=
      { toFun := fun x => ⟨fun i => f i x, memℓp_gen' (hbd x)⟩
        map_add' := fun x y => by ext i; exact (f i).map_add x y
        map_smul' := fun a x => by ext i; exact (f i).map_smul a x }
    let T := L.mkContinuous C (fun x => lp.norm_le_of_forall_sum_le hpr
      (mul_nonneg hC (norm_nonneg x)) (hbd x))
    obtain ⟨K, hK, himg⟩ := (hc T).image_closedBall_subset_compact 1
    let F (s : ℕ) (y : Y) := ∑ i ∈ Finset.range s, ‖y i‖ ^ p.toReal
    have cF (s : ℕ) : Continuous (F s) := by
      apply continuous_finset_sum
      intro i _
      exact ((lp.evalCLM 𝕜 (fun _ : ℕ => 𝕜) p i).continuous.norm).rpow_const
        (fun _ => Or.inr hpr.le)
    have hu : TendstoUniformlyOn F (fun y : Y => ‖y‖ ^ p.toReal) atTop K := by
      apply Monotone.tendstoUniformlyOn_of_forall_tendsto hK (fun i => (cF i).continuousOn)
      · intro y _ i j hij
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hij) (by intros; positivity)
      · exact (continuous_norm.rpow_const (fun _ => Or.inr hpr.le)).continuousOn
      · intro y _
        exact (lp.hasSum_norm hpr y).tendsto_sum_nat
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu ε hε] with N hN
    intro x hx
    have h := hN (T x) (himg ⟨x, hx, rfl⟩)
    simpa only [lp.norm_rpow_eq_tsum hpr, F, show ∀ (v : X) (i : ℕ), T v i = f i v from fun _ _ => rfl] using h
  · intro crit T
    let f (i : ℕ) := (lp.evalCLM 𝕜 (fun _ : ℕ => 𝕜) p i).comp T
    have hu := crit f ⟨‖T‖, norm_nonneg _, fun x s =>
      (lp.sum_rpow_le_norm_rpow hpr (T x) s).trans
        (Real.rpow_le_rpow (norm_nonneg _) (T.le_opNorm x) hpr.le)⟩
    let S (i : ℕ) := (lp.singleContinuousLinearMap 𝕜 (fun _ : ℕ => 𝕜) p i).comp (f i)
    let P (n : ℕ) := ∑ i ∈ Finset.range n, S i
    have hval (n) (x : X) : P n x = ∑ i ∈ Finset.range n, lp.single p i (T x i) := by
      simp only [P, ContinuousLinearMap.sum_apply]
      rfl
    apply isCompactOperator_of_tendsto (f := T) (F := P) (l := atTop)
    · apply Metric.tendsto_nhds.mpr
      intro ε hε
      have hhalf := half_pos hε
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu ((ε / 2) ^ p.toReal)
        (Real.rpow_pos_of_pos hhalf _)] with n hn
      rw [dist_eq_norm, norm_sub_rev]
      refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_of_unit_norm (f := T - P n) hhalf.le ?_) (half_lt_self hε)
      intro x hx
      have h := hn x (by simpa [Metric.mem_closedBall, dist_zero_right, hx])
      change ‖T x - P n x‖ ≤ ε / 2
      apply (Real.rpow_le_rpow_iff (norm_nonneg _) hhalf.le hpr).mp
      rw [hval, lp.norm_compl_sum_single hpr, lp.norm_rpow_eq_tsum hpr]
      change dist (∑' i, ‖T x i‖ ^ p.toReal)
        (∑ i ∈ Finset.range n, ‖T x i‖ ^ p.toReal) < _ at h
      exact (le_abs_self _).trans (le_of_lt h)
    · apply Eventually.of_forall
      intro n
      change P n ∈ compactOperator (RingHom.id 𝕜) X Y
      apply (compactOperator (RingHom.id 𝕜) X Y).sum_mem
      intro i _
      exact (isCompactOperator_of_locallyCompactSpace_dom (f i)).clm_comp
        (lp.singleContinuousLinearMap 𝕜 (fun _ : ℕ => 𝕜) p i)
