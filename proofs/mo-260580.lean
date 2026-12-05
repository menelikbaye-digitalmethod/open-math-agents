import OMAStatements.S_mo_260580

open OMA.S_mo_260580
open Filter Function MeasureTheory Metric Set
open scoped ContDiff Topology

namespace TaylorShell

private noncomputable def cutoff (n : ℕ) : ContDiffBump (0 : Frequency n) where
  rIn := 5 / 4
  rOut := 7 / 4
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- Along a contracting ray this is the time derivative of the cutoff. -/
private noncomputable def shell {n : ℕ} (χ : ContDiffBump (0 : Frequency n))
    (ξ : Frequency n) : ℝ :=
  -fderiv ℝ (χ : Frequency n → ℝ) ξ ξ

private theorem smooth_shell {n : ℕ} (χ : ContDiffBump (0 : Frequency n)) :
    ContDiff ℝ ∞ (shell χ) := by
  have hχ : ContDiff ℝ ∞ (χ : Frequency n → ℝ) := χ.contDiff
  exact (((contDiff_infty_iff_fderiv.mp hχ).2).clm_apply contDiff_id).neg

private theorem shell_zero_inner {n : ℕ} {ξ : Frequency n}
    (hξ : ‖ξ‖ < (cutoff n).rIn) : shell (cutoff n) ξ = 0 := by
  have hball : ξ ∈ ball (0 : Frequency n) (cutoff n).rIn := by
    simpa [Metric.mem_ball, dist_zero_right] using hξ
  have heq := (cutoff n).eventuallyEq_one_of_mem_ball hball
  simp [shell, heq.fderiv_eq (𝕜 := ℝ)]

private theorem shell_support {n : ℕ} :
    tsupport (shell (cutoff n)) ⊆ {ξ | 1 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2} := by
  refine closure_minimal ?_
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const))
  intro ξ hξ
  change shell (cutoff n) ξ ≠ 0 at hξ
  change 1 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2
  constructor
  · by_contra! h
    exact hξ (shell_zero_inner (h.trans (by norm_num [cutoff])))
  · by_contra! h
    have hout : ξ ∉ tsupport ((cutoff n) : Frequency n → ℝ) := by
      rw [(cutoff n).tsupport_eq, Metric.mem_closedBall, dist_zero_right]
      exact not_le.mpr ((by norm_num [cutoff] : (cutoff n).rOut < 2).trans h)
    have hz : fderiv ℝ ((cutoff n) : Frequency n → ℝ) ξ = 0 := by
      by_contra hn
      exact hout (support_fderiv_subset ℝ hn)
    simp [shell, hz] at hξ

private theorem compact_shell {n : ℕ} : HasCompactSupport (shell (cutoff n)) := by
  refine (isCompact_closedBall (0 : Frequency n) 2).of_isClosed_subset
    (isClosed_tsupport _) (fun ξ hξ => ?_)
  simpa [Metric.mem_closedBall, dist_zero_right] using (shell_support hξ).2

private theorem ray_deriv {n : ℕ} (χ : ContDiffBump (0 : Frequency n))
    (ξ : Frequency n) (τ : ℝ) :
    HasDerivAt (fun t : ℝ => χ (Real.exp (-t) • ξ)) (shell χ (Real.exp (-τ) • ξ)) τ := by
  have hexp : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-τ)) τ := by
    simpa using (hasDerivAt_neg' (x := τ)).exp
  have hχ : DifferentiableAt ℝ (χ : Frequency n → ℝ) (Real.exp (-τ) • ξ) :=
    (χ.contDiff (n := 1)).differentiable_one.differentiableAt
  simpa [shell, Function.comp_def, neg_smul] using
    hχ.hasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => Real.exp (-t) • ξ) τ (hexp.smul_const ξ)

private theorem shell_integral {n : ℕ} (ξ : Frequency n) :
    IntegrableOn (fun τ : ℝ => shell (cutoff n) (Real.exp (-τ) • ξ)) (Ioi 0) ∧
      (∫ τ in Ioi (0 : ℝ), shell (cutoff n) (Real.exp (-τ) • ξ)) = 1 - cutoff n ξ := by
  let ray := fun τ : ℝ => Real.exp (-τ) • ξ
  let g := fun τ : ℝ => shell (cutoff n) (ray τ)
  have hray : Tendsto ray atTop (𝓝 (0 : Frequency n)) := by
    simpa [ray] using Real.tendsto_exp_neg_atTop_nhds_zero.smul_const ξ
  have hsmall : ∀ᶠ τ in atTop, ‖ray τ‖ < (cutoff n).rIn := by
    apply (show Tendsto (fun τ => ‖ray τ‖) atTop (𝓝 (0 : ℝ)) by simpa using hray.norm)
      |>.eventually_lt_const (cutoff n).rIn_pos
  obtain ⟨T, hT⟩ := eventually_atTop.1 hsmall
  let B := max T 0
  have hB : 0 ≤ B := le_max_right _ _
  have hgc : Continuous g := (smooth_shell (cutoff n)).continuous.comp (by fun_prop)
  have hcompact : IntegrableOn g (Ioc 0 B) :=
    (hgc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have htail : IntegrableOn g (Ioi B) := by
    refine integrableOn_zero.congr_fun (fun t ht => ?_) measurableSet_Ioi
    exact (shell_zero_inner (hT t ((le_max_left T 0).trans (le_of_lt ht)))).symm
  have hgi : IntegrableOn g (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi hB]
    exact hcompact.union htail
  have hone : cutoff n (0 : Frequency n) = 1 :=
    (cutoff n).one_of_mem_closedBall (by simp [(cutoff n).rIn_pos.le])
  have hlim : Tendsto (fun τ => cutoff n (ray τ)) atTop (𝓝 1) := by
    change Tendsto (((cutoff n) : Frequency n → ℝ) ∘ ray) atTop (𝓝 1)
    rw [← hone]
    exact (cutoff n).continuous.continuousAt.tendsto.comp hray
  refine ⟨hgi, ?_⟩
  simpa [ray, g] using
    integral_Ioi_of_hasDerivAt_of_tendsto'
      (fun t (_ : t ∈ Ici (0 : ℝ)) => ray_deriv (cutoff n) ξ t) hgi hlim

private theorem smooth_dilation {n : ℕ} {q : Frequency n → ℂ}
    (hq : ContDiff ℝ ∞ q) (r : ℝ) : ContDiff ℝ ∞ (fun ξ => q (r • ξ)) :=
  hq.comp (contDiff_id.const_smul r)

private noncomputable def pieces {n : ℕ} {q : Frequency n → ℂ}
    (hq : ContDiff ℝ ∞ q) (τ : ℝ) : SchwartzMap (Frequency n) ℂ :=
  (compact_shell.smul_right (f' := fun ξ => q (Real.exp τ • ξ))).toSchwartzMap
    ((smooth_shell (cutoff n)).smul (smooth_dilation hq (Real.exp τ)))

private theorem pieces_uniform {n : ℕ} {s : ℝ} {q : Frequency n → ℂ}
    (hq : ContDiff ℝ ∞ q) (hann : AnnularBound s q) (k m : ℕ) :
    ∃ C : ℝ, ∀ τ : ℝ, 0 ≤ τ →
      SchwartzMap.seminorm ℝ k m (Real.exp (s * τ) • pieces hq τ) ≤ C := by
  choose b hb using hann
  let a : ℕ → ℝ := fun i =>
    SchwartzMap.seminorm ℝ 0 i (compact_shell.toSchwartzMap (smooth_shell (cutoff n)))
  have ha (i : ℕ) (ξ : Frequency n) : ‖iteratedFDeriv ℝ i (shell (cutoff n)) ξ‖ ≤ a i := by
    let φ := compact_shell.toSchwartzMap (smooth_shell (cutoff n))
    have hφ : ⇑φ = shell (cutoff n) := rfl
    simpa only [pow_zero, one_mul, hφ] using φ.le_seminorm ℝ 0 i ξ
  have ha₀ (i : ℕ) : 0 ≤ a i := (norm_nonneg _).trans (ha i 0)
  let D : ℝ := ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * a i * max (b (m - i)) 0
  have hD : 0 ≤ D := by
    exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (ha₀ i)) (le_max_right _ _)
  refine ⟨2 ^ k * D, fun τ hτ => ?_⟩
  apply SchwartzMap.seminorm_le_bound ℝ k m _ (mul_nonneg (by positivity) hD)
  intro ξ
  let r := Real.exp τ
  let qᵣ := fun η : Frequency n => r ^ s • q (r • η)
  let f := fun η : Frequency n => shell (cutoff n) η • qᵣ η
  have hr : 1 ≤ r := Real.one_le_exp_iff.mpr hτ
  have hweight : r ^ s = Real.exp (s * τ) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos τ)]
    simp [mul_comm]
  have hscaled : ⇑(Real.exp (s * τ) • pieces hq τ) = f := by
    funext η
    change Real.exp (s * τ) • (shell (cutoff n) η • q (r • η)) =
      shell (cutoff n) η • (r ^ s • q (r • η))
    rw [hweight, smul_comm]
  rw [hscaled]
  by_cases hξ : 1 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2
  · have hqr : ContDiff ℝ ∞ qᵣ := (smooth_dilation hq r).const_smul (r ^ s)
    have hderiv : ‖iteratedFDeriv ℝ m f ξ‖ ≤ D := by
      refine (norm_iteratedFDeriv_smul_le (smooth_shell (cutoff n)) hqr ξ
        (by exact_mod_cast (le_top : (m : ℕ∞) ≤ ⊤))).trans ?_
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left (ha i ξ) (Nat.cast_nonneg _)
      · exact (hb (m - i) r hr ξ hξ.1 hξ.2).trans (le_max_left _ _)
      · exact norm_nonneg _
      · exact mul_nonneg (Nat.cast_nonneg _) (ha₀ i)
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hξ.2 _) hderiv (norm_nonneg _)
      (by positivity)
  · have hf : tsupport f ⊆ tsupport (shell (cutoff n)) :=
      tsupport_smul_subset_left _ _
    have hz : iteratedFDeriv ℝ m f ξ = 0 := by
      by_contra hn
      exact hξ (shell_support (hf (support_iteratedFDeriv_subset m hn)))
    simpa [hz] using mul_nonneg (show 0 ≤ (2 : ℝ) ^ k by positivity) hD

end TaylorShell

theorem OMA.solution : type_of% @OMA.S_mo_260580.main := by
  intro n s q _ hq hann
  let χ := TaylorShell.cutoff n
  let p := TaylorShell.pieces hq.1
  refine ⟨fun ξ => χ ξ • q ξ, p, χ.contDiff.smul hq.1, χ.hasCompactSupport.smul_right,
    TaylorShell.pieces_uniform hq.1 hann, ?_⟩
  intro ξ
  have heval : (fun τ : ℝ => p τ (Real.exp (-τ) • ξ)) =
      fun τ : ℝ => TaylorShell.shell χ (Real.exp (-τ) • ξ) • q ξ := by
    funext τ
    change TaylorShell.shell χ (Real.exp (-τ) • ξ) • q (Real.exp τ • (Real.exp (-τ) • ξ)) =
      TaylorShell.shell χ (Real.exp (-τ) • ξ) • q ξ
    rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
  obtain ⟨hi, hint⟩ := TaylorShell.shell_integral ξ
  rw [heval]
  refine ⟨hi.smul_const (q ξ), ?_⟩
  rw [integral_smul_const, hint, ← add_smul, add_sub_cancel, one_smul]
