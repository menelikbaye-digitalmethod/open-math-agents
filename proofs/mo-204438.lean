import OMAStatements.S_mo_204438

open OMA.S_mo_204438
open scoped InnerProductSpace ComplexConjugate
open Filter Topology

/-- A nonzero vector orthogonal to the range of `μ I - T`. -/
theorem exists_perp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H) (μ : ℂ)
    (hnd : ¬ Dense (Set.range ⇑(μ • (1 : H →L[ℂ] H) - T))) :
    ∃ φ : H, φ ≠ 0 ∧ ∀ x, ⟪T x, φ⟫_ℂ = conj μ * ⟪x, φ⟫_ℂ := by
  set S := μ • (1 : H →L[ℂ] H) - T
  have hK : (LinearMap.range (S : H →ₗ[ℂ] H))ᗮ ≠ ⊥ := by
    intro h
    apply hnd
    have : (LinearMap.range (S : H →ₗ[ℂ] H)).topologicalClosure = ⊤ := by
      rw [← Submodule.orthogonal_orthogonal_eq_closure, h, Submodule.bot_orthogonal_eq_top]
    have hd := Submodule.dense_iff_topologicalClosure_eq_top.2 this
    rwa [LinearMap.coe_range, ContinuousLinearMap.coe_coe] at hd
  obtain ⟨φ, hφK, hφ0⟩ := (Submodule.ne_bot_iff _).1 hK
  refine ⟨φ, hφ0, fun x => ?_⟩
  have := (Submodule.mem_orthogonal _ _).1 hφK _ (LinearMap.mem_range_self (S : H →ₗ[ℂ] H) x)
  change ⟪(μ • (1 : H →L[ℂ] H) - T) x, φ⟫_ℂ = 0 at this
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply, inner_sub_left, inner_smul_left] at this
  linear_combination -this

theorem cluster_eq {u : ℕ → ℂ} {a b : ℂ} (h : MapClusterPt a atTop u)
    (hu : Tendsto u atTop (𝓝 b)) : a = b :=
  eq_of_nhds_neBot (ClusterPt.mono h hu)

theorem pow_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (T : H →L[ℂ] H) (c : ℂ) (φ : H) (h : ∀ x, ⟪T x, φ⟫_ℂ = c * ⟪x, φ⟫_ℂ) :
    ∀ n x, ⟪(T ^ n) x, φ⟫_ℂ = c ^ n * ⟪x, φ⟫_ℂ := by
  intro n
  induction n with
  | zero => intro x; simp
  | succ n ih => intro x; rw [pow_succ', ContinuousLinearMap.mul_apply, h, ih]; ring

/-- For |μ| = 1 the averages of the orbit of φ under μ⁻¹ T have a weak-* cluster point, which
is a nonzero eigenvector of T for μ. -/
theorem OMA.solution : type_of% @OMA.S_mo_204438.main := by
  intro H _ _ _ T ⟨C, hC⟩ μ ⟨hinj, hnd⟩
  obtain ⟨φ, hφ0, hTφ⟩ := exists_perp T μ hnd
  have hφn : 0 < ‖φ‖ := norm_pos_iff.2 hφ0
  have hφφ : ⟪φ, φ⟫_ℂ ≠ 0 := inner_self_ne_zero.2 hφ0
  have hle : ‖μ‖ ≤ 1 := by
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C hlt
    have h1 : ‖⟪(T ^ n) φ, φ⟫_ℂ‖ = ‖μ‖ ^ n * ‖φ‖ ^ 2 := by
      rw [pow_inner T _ φ hTφ, norm_mul, norm_pow, RCLike.norm_conj, inner_self_eq_norm_sq_to_K]
      simp
    have h2 : ‖⟪(T ^ n) φ, φ⟫_ℂ‖ ≤ C * ‖φ‖ ^ 2 :=
      calc _ ≤ ‖(T ^ n) φ‖ * ‖φ‖ := norm_inner_le_norm _ _
        _ ≤ (C * ‖φ‖) * ‖φ‖ := mul_le_mul_of_nonneg_right (((T ^ n).le_opNorm φ).trans
            (mul_le_mul_of_nonneg_right (hC n) (norm_nonneg _))) (norm_nonneg _)
        _ = C * ‖φ‖ ^ 2 := by ring
    rw [h1] at h2
    have := le_of_mul_le_mul_right h2 (pow_pos hφn 2)
    linarith
  refine lt_of_le_of_ne hle fun h1 => ?_
  have hμ0 : μ ≠ 0 := by rintro rfl; simp at h1
  set B : H →L[ℂ] H := μ⁻¹ • T with hB
  have hBφ : ∀ x, ⟪B x, φ⟫_ℂ = 1 * ⟪x, φ⟫_ℂ := by
    intro x
    rw [hB, ContinuousLinearMap.smul_apply, inner_smul_left, hTφ, ← mul_assoc, ← map_mul,
      inv_mul_cancel₀ hμ0, map_one]
  have hBk : ∀ k x, ⟪(B ^ k) x, φ⟫_ℂ = ⟪x, φ⟫_ℂ := fun k x => by
    rw [pow_inner B 1 φ hBφ, one_pow, one_mul]
  have hBC : ∀ k, ‖B ^ k‖ ≤ C := fun k => by
    rw [hB, smul_pow, norm_smul, norm_pow, norm_inv, h1]; simpa using hC k
  let y : ℕ → H := fun n => ((n + 1 : ℕ) : ℂ)⁻¹ • ∑ k ∈ Finset.range (n + 1), (B ^ k) φ
  have hcn : ∀ n : ℕ, ‖((n + 1 : ℕ) : ℂ)⁻¹‖ = 1 / ((n : ℝ) + 1) := fun n => by
    rw [norm_inv, Complex.norm_natCast]; push_cast; ring
  have hy_norm : ∀ n, ‖y n‖ ≤ C * ‖φ‖ := by
    intro n
    have hs : ‖∑ k ∈ Finset.range (n + 1), (B ^ k) φ‖ ≤ ((n : ℝ) + 1) * (C * ‖φ‖) :=
      calc _ ≤ ∑ k ∈ Finset.range (n + 1), ‖(B ^ k) φ‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.range (n + 1), C * ‖φ‖ := Finset.sum_le_sum fun k _ =>
            ((B ^ k).le_opNorm φ).trans (mul_le_mul_of_nonneg_right (hBC k) (norm_nonneg _))
        _ = _ := by simp
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    simp only [y]
    rw [norm_smul, hcn, one_div, inv_mul_le_iff₀ hpos]
    exact hs
  have hy_inner : ∀ n, ⟪y n, φ⟫_ℂ = ⟪φ, φ⟫_ℂ := by
    intro n
    simp only [y]
    rw [inner_smul_left, sum_inner, Finset.sum_congr rfl (fun k _ => hBk k φ), Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, map_inv₀, Complex.conj_natCast, ← mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)), one_mul]
  have hy_tel : ∀ n, B (y n) - y n = ((n + 1 : ℕ) : ℂ)⁻¹ • ((B ^ (n + 1)) φ - φ) := by
    intro n
    simp only [y, map_smul, map_sum, ← smul_sub, ← Finset.sum_sub_distrib]
    congr 1
    have := Finset.sum_range_sub (fun k => (B ^ k) φ) (n + 1)
    simp only [pow_zero, ContinuousLinearMap.one_apply] at this
    rw [← this]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_succ', ContinuousLinearMap.mul_apply]
  have hy_lim : Tendsto (fun n => B (y n) - y n) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1) * (C * ‖φ‖ + ‖φ‖)) atTop (𝓝 0) := by
      have := tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (C * ‖φ‖ + ‖φ‖)
      rwa [zero_mul] at this
    refine squeeze_zero_norm (fun n => ?_) hlim
    have hb : ‖(B ^ (n + 1)) φ‖ ≤ C * ‖φ‖ :=
      ((B ^ (n + 1)).le_opNorm φ).trans (mul_le_mul_of_nonneg_right (hBC _) (norm_nonneg _))
    rw [hy_tel, norm_smul, hcn]
    gcongr
    exact (norm_sub_le _ _).trans (by linarith)
  let g : ℕ → WeakDual ℂ H := fun n => StrongDual.toWeakDual (InnerProductSpace.toDual ℂ H (y n))
  set s : Set (WeakDual ℂ H) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ H) (C * ‖φ‖) with hs
  have hgs : ∀ n, g n ∈ s := by
    intro n
    rw [hs]
    simpa [g] using hy_norm n
  have hcpt : IsCompact s := WeakDual.isCompact_closedBall (0 : StrongDual ℂ H) (C * ‖φ‖)
  obtain ⟨G, -, hG⟩ := hcpt.exists_clusterPt (f := map g atTop)
    (le_principal_iff.2 (mem_map.2 (univ_mem' hgs)))
  have hev : ∀ z, MapClusterPt (G z) atTop (fun n => ⟪y n, z⟫_ℂ) := fun z =>
    MapClusterPt.continuousAt_comp (WeakDual.eval_continuous z).continuousAt hG
  have hGφ : G φ = ⟪φ, φ⟫_ℂ := cluster_eq (hev φ) (by simp only [hy_inner]; exact tendsto_const_nhds)
  have hGz : ∀ w, G ((ContinuousLinearMap.adjoint B) w - w) = 0 := fun w => by
    refine cluster_eq (hev _) ?_
    have : (fun n => ⟪y n, (ContinuousLinearMap.adjoint B) w - w⟫_ℂ) =
        fun n => ⟪B (y n) - y n, w⟫_ℂ := by
      funext n; rw [inner_sub_right, ContinuousLinearMap.adjoint_inner_right, inner_sub_left]
    rw [this]
    have := Filter.Tendsto.inner (𝕜 := ℂ) hy_lim (tendsto_const_nhds (x := w))
    rwa [inner_zero_left] at this
  set h : H := (InnerProductSpace.toDual ℂ H).symm (WeakDual.toStrongDual G)
  have hh : ∀ z, ⟪h, z⟫_ℂ = G z := fun z => InnerProductSpace.toDual_symm_apply
  have key : ∀ w, ⟪B h - h, w⟫_ℂ = 0 := fun w => by
    rw [inner_sub_left, ← ContinuousLinearMap.adjoint_inner_right B h w, ← inner_sub_right, hh, hGz w]
  have hBh : B h = h := sub_eq_zero.1 (inner_self_eq_zero.1 (key _))
  have hTh : T h = μ • h :=
    calc T h = μ • (μ⁻¹ • T h) := by rw [smul_smul, mul_inv_cancel₀ hμ0, one_smul]
      _ = μ • h := congrArg (μ • ·) hBh
  have h0 : h = 0 := hinj (by simp [hTh])
  apply hφφ
  rw [← hGφ, ← hh, h0, inner_zero_left]
