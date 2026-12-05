import OMAStatements.S_mo_324669

open Set Filter Metric Topology Module Module.End ContinuousLinearMap
open OMA.S_mo_324669
open scoped ComplexInnerProductSpace ENNReal

namespace OMA.S_mo_324669

private abbrev Op := H →L[ℂ] H

private theorem cut_apply (n : ℕ) (x : H) :
    cut n x = ∑ i ∈ Finset.range n, lp.single 2 i (x i) := by
  simp [cut, lp.evalCLM, lp.singleContinuousLinearMap_apply]

private theorem cut_coord (n : ℕ) (x : H) (i : ℕ) :
    cut n x i = if i < n then x i else 0 := by
  rw [cut_apply]
  change lp.evalₗ (𝕜 := ℂ) (fun _ : ℕ => ℂ) 2 i _ = _
  rw [map_sum]
  simp only [lp.evalₗ_apply, lp.single_apply, Finset.sum_pi_single, Finset.mem_range]

private theorem cut_bound (n : ℕ) (x : H) : ‖cut n x‖ ≤ ‖x‖ := by
  apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
  intro i
  rw [cut_coord]
  split_ifs <;> simp

private theorem cut_strong (x : H) : Tendsto (fun n => cut n x) atTop (𝓝 x) := by
  simpa only [cut_apply] using (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) x).tendsto_sum_nat

private theorem cut_adjoint (n : ℕ) : (cut n).adjoint = cut n := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).2
  intro x y
  simp [cut_apply, sum_inner, inner_sum, lp.inner_single_left, lp.inner_single_right]

private theorem cut_compact (n : ℕ) : IsCompactOperator (cut n) := by
  unfold cut
  induction n with
  | zero => simpa using (isCompactOperator_zero : IsCompactOperator (0 : H →L[ℂ] H))
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact ih.add ((isCompactOperator_of_locallyCompactSpace_dom
      (lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 n)).clm_comp (lp.singleContinuousLinearMap ℂ (fun _ : ℕ => ℂ) 2 n))

private theorem cut_left {T : Op} (hT : IsCompactOperator T) :
    Tendsto (fun n => (cut n).comp T) atTop (𝓝 T) := by
  obtain ⟨K, hK, hTK⟩ := hT.image_closedBall_subset_compact 1
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h : ∀ᶠ p : ℕ × H in atTop ×ˢ 𝓝ˢ K, dist (cut p.1 p.2) p.2 < ε / 2 := by
    apply hK.mem_prod_nhdsSet_of_forall
    intro y hy
    filter_upwards [Filter.prod_mem_prod ((Metric.tendsto_nhds.mp (cut_strong y)) (ε / 8)
      (by positivity)) (Metric.ball_mem_nhds y (show 0 < ε / 8 by positivity))] with p hp
    obtain ⟨ha, hb⟩ := hp
    change dist (cut p.1 y) y < ε / 8 at ha
    change dist p.2 y < ε / 8 at hb
    have hc : dist (cut p.1 p.2) (cut p.1 y) ≤ dist p.2 y := by
      simpa only [dist_eq_norm, ← map_sub] using cut_bound p.1 (p.2 - y)
    linarith [dist_triangle (cut p.1 p.2) (cut p.1 y) y, dist_triangle_right (cut p.1 p.2) p.2 y]
  filter_upwards [h.curry] with n hn
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity : 0 ≤ ε / 2) ?_)
    (by linarith)
  intro x hx
  simpa only [dist_eq_norm, sub_apply, comp_apply] using (hn.self_of_nhdsSet (T x) (hTK ⟨x, by simp [hx], rfl⟩)).le

private theorem section_limit {T : Op} (hT : IsCompactOperator T) :
    Tendsto (sectionOp T) atTop (𝓝 T) := by
  have adjlim {S : Op} (hS : IsCompactOperator S) :
      Tendsto (fun n => S.adjoint.comp (cut n)) atTop (𝓝 S.adjoint) := by
    simpa only [Function.comp_def, adjoint_comp, cut_adjoint] using
      (ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := H) (F := H)).continuous.continuousAt.tendsto.comp
        (cut_left hS)
  have hc : IsCompactOperator T.adjoint := isCompactOperator_of_tendsto (adjlim hT)
    (.of_forall fun n => (cut_compact n).clm_comp T.adjoint)
  have hr : Tendsto (fun n => T.comp (cut n)) atTop (𝓝 T) := by
    simpa only [adjoint_adjoint] using adjlim hc
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hr (ε/2) (by positivity),
    Metric.tendsto_nhds.mp (cut_left hT) (ε/2) (by positivity)] with n hn hn'
  have hcn : ‖cut n‖ ≤ 1 := (cut n).opNorm_le_bound zero_le_one (by simpa using cut_bound n)
  have hdist : dist (sectionOp T n) ((cut n).comp T) ≤ dist (T.comp (cut n)) T := by
    simp only [sectionOp, dist_eq_norm, ← ContinuousLinearMap.comp_sub]
    exact (opNorm_comp_le _ _).trans (by grw [hcn]; simp)
  linarith [dist_triangle (sectionOp T n) ((cut n).comp T) T]

/-- Compactness precludes infinitely many distinct eigenvalues bounded away from zero. -/
private theorem finite_outer (T : Op) (hT : IsCompactOperator T) {d : ℝ} (hd : 0 < d) :
    {z ∈ spectrum ℂ T | d ≤ ‖z‖}.Finite := by
  classical
  by_contra hinf
  let b := Set.Infinite.natEmbedding _ hinf
  let μ : ℕ → ℂ := fun n => (b n).val
  have hb (n : ℕ) : μ n ∈ spectrum ℂ T ∧ d ≤ ‖μ n‖ := (b n).property
  have hev (n : ℕ) : HasEigenvalue T.toLinearMap (μ n) :=
    (hT.hasEigenvalue_iff_mem_spectrum (norm_pos_iff.mp (hd.trans_le (hb n).2))).2 (hb n).1
  choose v hv using fun n => (hev n).exists_hasEigenvector
  have hi := Module.End.eigenvectors_linearIndependent' T.toLinearMap μ
    (Subtype.val_injective.comp b.injective) v hv
  let V (n : ℕ) := Submodule.span ℂ (v '' Iio n)
  have inc {m n : ℕ} (hmn : m ≤ n) : V m ≤ V n :=
    Submodule.span_mono (image_mono (Iio_subset_Iio hmn))
  have vec {i n : ℕ} (hi : i < n) : v i ∈ V n :=
    Submodule.subset_span ⟨i, hi, rfl⟩
  have diag (n : ℕ) {x : H} (hx : x ∈ V (n+1)) : T x - μ n • x ∈ V n := by
    let S : End ℂ H := T.toLinearMap - μ n • LinearMap.id
    suffices V (n+1) ≤ (V n).comap S from this hx
    apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    change T (v i) - μ n • v i ∈ V n
    rw [show T (v i) = μ i • v i from (hv i).apply_eq_smul]
    by_cases he : i = n
    · simp [he]
    · have hil : i < n := by change i < n+1 at hi; omega
      exact (V n).sub_mem ((V n).smul_mem _ (vec hil)) ((V n).smul_mem _ (vec hil))
  have chooseUnit (n : ℕ) : ∃ y : H, ‖y‖ = 1 ∧ y ∈ V (n+1) ∧ y ∈ (V n)ᗮ := by
    have : FiniteDimensional ℂ (V n) := Module.Finite.span_of_finite _ ((finite_Iio n).image v)
    obtain ⟨w, hw, hperp⟩ := Submodule.HasOrthogonalProjection.exists_orthogonal (K := V n) (v n)
    have hne : v n - w ≠ 0 := by
      intro h
      exact hi.notMem_span_image (s := Iio n) (lt_irrefl n) ((sub_eq_zero.mp h).symm ▸ hw)
    let c := ((‖v n - w‖ : ℝ) : ℂ)⁻¹
    exact ⟨c • (v n - w), norm_smul_inv_norm hne,
      (V _).smul_mem _ ((V _).sub_mem (vec (Nat.lt_succ_self n)) (inc (Nat.le_succ _) hw)),
      (V n)ᗮ.smul_mem _ hperp⟩
  choose y hyn hyv hyo using chooseUnit
  have image_mem (n : ℕ) : T (y n) ∈ V (n+1) := by
    simpa using (V (n+1)).add_mem (inc (Nat.le_succ _) (diag n (hyv n)))
      ((V _).smul_mem (μ n) (hyv n))
  have sep {m n : ℕ} (hmn : m < n) : d ≤ ‖T (y n) - T (y m)‖ := by
    let u := (T (y n) - μ n • y n) - T (y m)
    have hu : u ∈ V n := (V n).sub_mem (diag n (hyv n)) (inc hmn (image_mem m))
    have ho : inner ℂ u (μ n • y n) = 0 :=
      ((V n).mem_orthogonal _).mp ((V n)ᗮ.smul_mem _ (hyo n)) _ hu
    have he : u + μ n • y n = T (y n) - T (y m) := by dsimp [u]; abel
    have hh := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho
    rw [he, norm_smul, hyn, mul_one] at hh
    nlinarith [sq_nonneg ‖u‖, norm_nonneg (T (y n) - T (y m)), (hb n).2]
  obtain ⟨K, hK, hTK⟩ := hT.image_closedBall_subset_compact 1
  obtain ⟨a, _, φ, hφ, hlim⟩ := hK.tendsto_subseq (x := fun n => T (y n))
    (fun n => hTK ⟨y n, by simp [hyn], rfl⟩)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.mp hlim.cauchySeq d hd
  exact (sep (hφ (Nat.lt_succ_self N))).not_gt
    (by simpa [dist_eq_norm] using hN (N+1) (Nat.le_succ N))

private theorem good_circle (T : Op) (hT : IsCompactOperator T) {μ : ℂ} (hμ : μ ≠ 0)
    {ε : ℝ} (hε : 0 < ε) : ∃ r ∈ Ioo 0 ε, sphere μ r ⊆ resolventSet ℂ T := by
  let d := ‖μ‖ / 2
  have hd : 0 < d := half_pos (norm_pos_iff.mpr hμ)
  obtain ⟨r, hr, hbad⟩ := (Ioo_infinite (lt_min hε hd)).exists_notMem_finite
    ((finite_outer T hT hd).image (fun z => dist z μ))
  refine ⟨r, ⟨hr.1, hr.2.trans_le (min_le_left ..)⟩, ?_⟩
  intro z hz
  by_contra h
  apply hbad
  have hz' : dist z μ = r := hz
  have hdz : d ≤ ‖z‖ := by
    have := norm_le_norm_add_norm_sub z μ
    rw [← dist_eq_norm, hz'] at this
    dsimp [d] at *
    linarith [hr.2.trans_le (min_le_right ..)]
  exact ⟨z, ⟨h, hdz⟩, hz'⟩

/-- An eigenvector tests the resolvents on a circle in the resolvent set. -/
private theorem nearby_spectrum {T : Op} (hT : IsCompactOperator T) {μ : ℂ} (hμ : μ ≠ 0)
    (he : HasEigenvalue T.toLinearMap μ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ z ∈ spectrum ℂ (sectionOp T n), dist z μ < ε := by
  obtain ⟨r, hr, hc⟩ := good_circle T hT hμ hε
  obtain ⟨x, hx⟩ := he.exists_hasEigenvector
  let residual (S : Op) := (algebraMap ℂ Op μ - S) x
  have hzero : residual T = 0 := by
    change μ • x - T x = 0
    rw [show T x = μ • x from hx.apply_eq_smul, sub_self]
  have hsmall : ∀ᶠ (S : Op) in 𝓝 T, ∀ z : ℂ, z ∈ sphere μ r →
      ‖resolvent S z (residual S)‖ < ‖x‖ / 2 := by
    apply (isCompact_sphere μ r).eventually_forall_of_forall_eventually
    intro z hz
    have hu : IsUnit (algebraMap ℂ Op z - T) := hc hz
    have hcont : ContinuousAt (fun p : Op × ℂ => resolvent p.1 p.2) (T,z) := by
      have hinv : ContinuousAt Ring.inverse (algebraMap ℂ Op z - T) :=
        NormedRing.inverse_continuousAt hu.unit
      let g (p : Op × ℂ) := algebraMap ℂ Op p.2 - p.1
      have hg : Continuous g := ((continuous_algebraMap ℂ Op).comp continuous_snd).sub continuous_fst
      exact ContinuousAt.comp (f := g) hinv hg.continuousAt
    have hres : Continuous (fun p : Op × ℂ => residual p.1) := by
      dsimp [residual]
      fun_prop
    have hh := (hcont.clm_apply hres.continuousAt).norm.tendsto
    apply hh.eventually_lt_const
    simpa [hzero] using half_pos (norm_pos_iff.mpr hx.2)
  filter_upwards [(section_limit hT).eventually hsmall] with n hn
  let S := sectionOp T n
  by_contra! hnone
  have hclosed : closedBall μ r ⊆ resolventSet ℂ S := by
    intro z hz
    by_contra h
    exact (hnone z h).not_gt (lt_of_le_of_lt hz hr.2)
  let f (z : ℂ) := resolvent S z (residual S)
  have hd : DifferentiableOn ℂ f (resolventSet ℂ S) := fun z hz =>
    ((spectrum.hasDerivAt_resolvent_const_left hz).differentiableAt.clm_apply
      (differentiableAt_const _)).differentiableWithinAt
  have hmax : ‖f μ‖ ≤ ‖x‖ / 2 :=
    Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball (hd.diffContOnCl_ball hclosed)
      (fun z hz => (hn z (frontier_ball_subset_sphere hz)).le)
      (subset_closure (mem_ball_self hr.1))
  have hu : IsUnit (algebraMap ℂ Op μ - S) := hclosed (mem_closedBall_self hr.1.le)
  have heq : f μ = x := by
    change (Ring.inverse (algebraMap ℂ Op μ - S)) ((algebraMap ℂ Op μ - S) x) = x
    rw [← mul_apply_eq_comp, Ring.inverse_mul_cancel _ hu, one_apply_eq_self]
  rw [heq] at hmax
  linarith [norm_pos_iff.mpr hx.2]

private theorem section_zero (T : Op) (n : ℕ) : HasEigenvalue (sectionOp T n).toLinearMap 0 := by
  let x : H := lp.single 2 n 1
  have hne : x ≠ 0 := by
    intro he
    have h := congrArg (fun y : H => y n) he
    simp [x] at h
  have hcut : cut n x = 0 := by
    ext i
    rw [cut_coord]
    by_cases hi : i < n
    · simp [hi, x, lp.single_apply, Pi.single_eq_of_ne hi.ne]
    · simp [hi]
  apply hasEigenvalue_of_hasEigenvector (x := x)
  refine ⟨mem_genEigenspace_one.mpr ?_, hne⟩
  change cut n (T (cut n x)) = 0 • x
  simp [hcut]

private theorem approximation (T : Op) (hT : IsCompactOperator T) (μ : ℂ)
    (he : HasEigenvalue T.toLinearMap μ) :
    ∃ ν : ℕ → ℂ, (∀ n, HasEigenvalue (sectionOp T n).toLinearMap (ν n)) ∧
      Tendsto ν atTop (𝓝 μ) := by
  classical
  by_cases hzero : μ = 0
  · subst μ
    exact ⟨fun _ => 0, section_zero T, tendsto_const_nhds⟩
  have hne (n : ℕ) : (spectrum ℂ (sectionOp T n)).Nonempty :=
    ⟨0, by rw [ContinuousLinearMap.spectrum_eq]; exact (section_zero T n).mem_spectrum⟩
  choose ν hν hmin using fun n => (spectrum.isCompact (sectionOp T n)).exists_isMinOn
    (hne n) (f := fun z => dist z μ) (by fun_prop)
  refine ⟨ν, fun n => ?_, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  · by_cases h : ν n = 0
    · rw [h]
      exact section_zero T n
    · have hc : IsCompactOperator (sectionOp T n) := (cut_compact n).comp_clm (T.comp (cut n))
      exact (hc.hasEigenvalue_iff_mem_spectrum h).2 (hν n)
  · filter_upwards [nearby_spectrum hT hzero he hε] with n hn
    obtain ⟨z, hz, hdist⟩ := hn
    exact ((isMinOn_iff.mp (hmin n)) z hz).trans_lt hdist

end OMA.S_mo_324669

theorem OMA.solution : type_of% @OMA.S_mo_324669.main := OMA.S_mo_324669.approximation
