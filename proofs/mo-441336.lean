import OMAStatements.S_mo_441336
import Mathlib

open OMA.S_mo_441336

private lemma norm_unitDir (θ : ℝ) : ‖unitDir θ‖ = 1 := by
  have hsq : ‖unitDir θ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [unitDir, Fin.sum_univ_two, Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (unitDir θ)]

private lemma hasDerivAt_toLp_prod {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ → E} {h : ℝ → F} {g' : E} {h' : F} {t : ℝ}
    (hg : HasDerivAt g g' t) (hh : HasDerivAt h h' t) :
    HasDerivAt (fun s => WithLp.toLp 2 (g s, h s)) (WithLp.toLp 2 (g', h')) t := by
  have hL : HasFDerivAt
      (WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm.toContinuousLinearMap
      (WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm.toContinuousLinearMap (g t, h t) :=
    ContinuousLinearMap.hasFDerivAt _
  simpa [Function.comp_def, WithLp.prodContinuousLinearEquiv_symm_apply] using
    hL.comp_hasDerivAt t (hg.prodMk hh)

private lemma norm_toLp_prod_zero_right {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (x : E) :
    ‖(WithLp.toLp 2 (x, (0 : F)) : WithLp 2 (E × F))‖ = ‖x‖ := by
  have hsq : ‖(WithLp.toLp 2 (x, (0 : F)) : WithLp 2 (E × F))‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp
  nlinarith [norm_nonneg (WithLp.toLp 2 (x, (0 : F)) : WithLp 2 (E × F)), norm_nonneg x]

private lemma norm_toLp_prod_zero_left {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (y : F) :
    ‖(WithLp.toLp 2 ((0 : E), y) : WithLp 2 (E × F))‖ = ‖y‖ := by
  have hsq : ‖(WithLp.toLp 2 ((0 : E), y) : WithLp 2 (E × F))‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp
  nlinarith [norm_nonneg (WithLp.toLp 2 ((0 : E), y) : WithLp 2 (E × F)), norm_nonneg y]

private lemma norm_toLp_prod_zero_right_complex {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (x : E) :
    ‖(WithLp.toLp 2 (x, (0 : F)) : WithLp 2 (E × F))‖ = ‖x‖ := by
  have hsq : ‖(WithLp.toLp 2 (x, (0 : F)) : WithLp 2 (E × F))‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp
  nlinarith [norm_nonneg (WithLp.toLp 2 (x, (0 : F)) : WithLp 2 (E × F)), norm_nonneg x]

private lemma norm_toLp_prod_zero_left_complex {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (y : F) :
    ‖(WithLp.toLp 2 ((0 : E), y) : WithLp 2 (E × F))‖ = ‖y‖ := by
  have hsq : ‖(WithLp.toLp 2 ((0 : E), y) : WithLp 2 (E × F))‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp
  nlinarith [norm_nonneg (WithLp.toLp 2 ((0 : E), y) : WithLp 2 (E × F)), norm_nonneg y]

private lemma realNormalSection_derivs {d : ℕ}
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d)}
    (hf : ContDiffAt ℝ 2 f 0) (hf' : fderiv ℝ f 0 = 0) (θ : ℝ) :
    deriv (realNormalSection f θ) 0 = WithLp.toLp 2 (unitDir θ, 0) ∧
    iteratedDeriv 2 (realNormalSection f θ) 0 =
      WithLp.toLp 2 (0, fderiv ℝ (fderiv ℝ f) 0 (unitDir θ) (unitDir θ)) := by
  have hcont_line : Continuous (fun t : ℝ => t • unitDir θ) := by fun_prop
  have h0_line : (0 : ℝ) • unitDir θ = 0 := zero_smul ℝ _
  have hev_cd : ∀ᶠ x in nhds (0 : EuclideanSpace ℝ (Fin 2)), ContDiffAt ℝ 2 f x :=
    hf.eventually (by simp)
  have hev_diff : ∀ᶠ t : ℝ in nhds 0, DifferentiableAt ℝ f (t • unitDir θ) := by
    filter_upwards [hcont_line.continuousAt.eventually (by simpa [h0_line] using hev_cd)]
      with t ht
    exact ht.differentiableAt (by norm_num)
  have hev_deriv : ∀ᶠ t : ℝ in nhds 0,
      deriv (realNormalSection f θ) t =
        WithLp.toLp 2 (unitDir θ, fderiv ℝ f (t • unitDir θ) (unitDir θ)) := by
    filter_upwards [hev_diff] with t ht
    have h1 : HasDerivAt (fun s : ℝ => s • unitDir θ) (unitDir θ) t := by
      simpa using (hasDerivAt_id t).smul_const (unitDir θ)
    have h2 : HasDerivAt (fun s : ℝ => f (s • unitDir θ))
        (fderiv ℝ f (t • unitDir θ) (unitDir θ)) t :=
      ht.hasFDerivAt.comp_hasDerivAt t h1
    exact (hasDerivAt_toLp_prod h1 h2).deriv
  have hd0 : deriv (realNormalSection f θ) 0 = WithLp.toLp 2 (unitDir θ, 0) := by
    have h0 := hev_deriv.self_of_nhds
    simpa [h0_line, hf'] using h0
  have hdiff_fderiv : DifferentiableAt ℝ (fderiv ℝ f) 0 :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h1_0 : HasDerivAt (fun s : ℝ => s • unitDir θ) (unitDir θ) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (unitDir θ)
  have hfd : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) 0) ((0 : ℝ) • unitDir θ) := by
    simpa [h0_line] using hdiff_fderiv.hasFDerivAt
  have h_fderiv_comp : HasDerivAt (fun s : ℝ => fderiv ℝ f (s • unitDir θ))
      (fderiv ℝ (fderiv ℝ f) 0 (unitDir θ)) 0 := by
    simpa [Function.comp_def] using hfd.comp_hasDerivAt (0 : ℝ) h1_0
  have h_apply : HasDerivAt (fun s : ℝ => fderiv ℝ f (s • unitDir θ) (unitDir θ))
      (fderiv ℝ (fderiv ℝ f) 0 (unitDir θ) (unitDir θ)) 0 := by
    have hL := (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) (unitDir θ)).hasFDerivAt
      (x := fderiv ℝ f ((0 : ℝ) • unitDir θ))
    simpa [Function.comp_def] using hL.comp_hasDerivAt 0 h_fderiv_comp
  have hd2 : iteratedDeriv 2 (realNormalSection f θ) 0 =
      WithLp.toLp 2 (0, fderiv ℝ (fderiv ℝ f) 0 (unitDir θ) (unitDir θ)) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [Filter.EventuallyEq.deriv_eq hev_deriv]
    exact (hasDerivAt_toLp_prod (hasDerivAt_const 0 (unitDir θ)) h_apply).deriv
  exact ⟨hd0, hd2⟩

private lemma exists_orthogonal_ellipse_axes {d : ℕ}
    (u₀ w₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ (u w : EuclideanSpace ℝ (Fin d)) (θ₀ : ℝ),
      inner ℝ u w = 0 ∧
      ∀ θ : ℝ, Real.cos (2 * θ) • u₀ + Real.sin (2 * θ) • w₀ =
        Real.cos (2 * (θ - θ₀)) • u + Real.sin (2 * (θ - θ₀)) • w := by
  let g : ℝ → ℝ := fun φ =>
    (1 / 2 : ℝ) * Real.sin φ * (inner ℝ w₀ w₀ - inner ℝ u₀ u₀) +
      Real.cos φ * inner ℝ u₀ w₀
  have hg_cont : ContinuousOn g (Set.Icc 0 Real.pi) := by
    unfold g
    fun_prop
  have hg0 : g 0 = inner ℝ u₀ w₀ := by simp [g]
  have hgpi : g Real.pi = -inner ℝ u₀ w₀ := by simp [g]
  have hzero : ∃ φ ∈ Set.Icc 0 Real.pi, g φ = 0 := by
    rcases le_total (inner ℝ u₀ w₀) 0 with hle | hge
    · have hmem : (0 : ℝ) ∈ Set.Icc (g 0) (g Real.pi) := by
        rw [hg0, hgpi]; exact ⟨hle, by linarith⟩
      exact intermediate_value_Icc Real.pi_pos.le hg_cont hmem
    · have hmem : (0 : ℝ) ∈ Set.Icc (g Real.pi) (g 0) := by
        rw [hg0, hgpi]; exact ⟨by linarith, hge⟩
      exact intermediate_value_Icc' Real.pi_pos.le hg_cont hmem
  rcases hzero with ⟨φ, _, hφ⟩
  let θ₀ : ℝ := φ / 4
  let u : EuclideanSpace ℝ (Fin d) := Real.cos (2 * θ₀) • u₀ + Real.sin (2 * θ₀) • w₀
  let w : EuclideanSpace ℝ (Fin d) := (-Real.sin (2 * θ₀)) • u₀ + Real.cos (2 * θ₀) • w₀
  refine ⟨u, w, θ₀, ?_, ?_⟩
  · have h4 : 4 * θ₀ = φ := by dsimp [θ₀]; ring
    have hsin : Real.sin φ = 2 * Real.sin (2 * θ₀) * Real.cos (2 * θ₀) := by
      rw [← h4, show (4 : ℝ) * θ₀ = 2 * (2 * θ₀) by ring, Real.sin_two_mul]
    have hcos : Real.cos φ = Real.cos (2 * θ₀) ^ 2 - Real.sin (2 * θ₀) ^ 2 := by
      rw [← h4, show (4 : ℝ) * θ₀ = 2 * (2 * θ₀) by ring, Real.cos_two_mul']
    have hsymm : inner ℝ w₀ u₀ = inner ℝ u₀ w₀ := real_inner_comm u₀ w₀
    calc
      inner ℝ u w
          = Real.cos (2 * θ₀) * (-Real.sin (2 * θ₀)) * inner ℝ u₀ u₀ +
              Real.cos (2 * θ₀) * Real.cos (2 * θ₀) * inner ℝ u₀ w₀ +
              Real.sin (2 * θ₀) * (-Real.sin (2 * θ₀)) * inner ℝ w₀ u₀ +
              Real.sin (2 * θ₀) * Real.cos (2 * θ₀) * inner ℝ w₀ w₀ := by
            simp only [u, w, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
              conj_trivial]
            ring
      _ = g φ := by
            rw [hsymm]
            dsimp [g]
            rw [hsin, hcos]
            ring
      _ = 0 := hφ
  · intro θ
    have h1 : Real.cos (2 * (θ - θ₀)) * Real.cos (2 * θ₀) +
        Real.sin (2 * (θ - θ₀)) * (-Real.sin (2 * θ₀)) = Real.cos (2 * θ) := by
      have := Real.cos_add (2 * (θ - θ₀)) (2 * θ₀)
      have harg : 2 * (θ - θ₀) + 2 * θ₀ = 2 * θ := by ring
      rw [harg] at this
      linarith
    have h2 : Real.cos (2 * (θ - θ₀)) * Real.sin (2 * θ₀) +
        Real.sin (2 * (θ - θ₀)) * Real.cos (2 * θ₀) = Real.sin (2 * θ) := by
      have := Real.sin_add (2 * (θ - θ₀)) (2 * θ₀)
      have harg : 2 * (θ - θ₀) + 2 * θ₀ = 2 * θ := by ring
      rw [harg] at this
      linarith
    dsimp [u, w]
    rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
    rw [show (Real.cos (2 * (θ - θ₀)) * Real.cos (2 * θ₀)) • u₀ +
          (Real.cos (2 * (θ - θ₀)) * Real.sin (2 * θ₀)) • w₀ +
          ((Real.sin (2 * (θ - θ₀)) * -Real.sin (2 * θ₀)) • u₀ +
          (Real.sin (2 * (θ - θ₀)) * Real.cos (2 * θ₀)) • w₀) =
        (Real.cos (2 * (θ - θ₀)) * Real.cos (2 * θ₀) +
          Real.sin (2 * (θ - θ₀)) * -Real.sin (2 * θ₀)) • u₀ +
        (Real.cos (2 * (θ - θ₀)) * Real.sin (2 * θ₀) +
          Real.sin (2 * (θ - θ₀)) * Real.cos (2 * θ₀)) • w₀ by
      rw [add_smul, add_smul]; abel]
    rw [h1, h2]

private lemma holoNormalSection_derivs {d : ℕ}
    {f : ℂ → EuclideanSpace ℂ (Fin d)}
    (hf : ContDiffAt ℂ 2 f 0) (hf' : deriv f 0 = 0) (θ : ℝ) :
    let w : ℂ := Complex.exp (θ * Complex.I)
    deriv (holoNormalSection f θ) 0 = WithLp.toLp 2 (w, 0) ∧
    iteratedDeriv 2 (holoNormalSection f θ) 0 =
      WithLp.toLp 2 (0, (w * w) • iteratedDeriv 2 f 0) := by
  intro w
  have hcont_line : Continuous (fun t : ℝ => (t : ℂ) * w) := by fun_prop
  have h0_line : ((0 : ℝ) : ℂ) * w = 0 := by simp
  have hev_cd : ∀ᶠ z in nhds (0 : ℂ), ContDiffAt ℂ 2 f z :=
    hf.eventually (by simp)
  have hev_diff : ∀ᶠ t : ℝ in nhds 0, DifferentiableAt ℂ f ((t : ℂ) * w) := by
    filter_upwards [hcont_line.continuousAt.eventually (by simpa [h0_line] using hev_cd)]
      with t ht
    exact ht.differentiableAt (by norm_num)
  have hline_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => (s : ℂ) * w) w t := fun t => by
    have h1 : HasDerivAt (fun z : ℂ => z * w) w (t : ℂ) := by
      simpa using (hasDerivAt_id (t : ℂ)).mul_const w
    exact h1.comp_ofReal
  have hev_deriv : ∀ᶠ t : ℝ in nhds 0,
      deriv (holoNormalSection f θ) t =
        WithLp.toLp 2 (w, w • deriv f ((t : ℂ) * w)) := by
    filter_upwards [hev_diff] with t ht
    have h_comp_c : HasDerivAt (fun z : ℂ => f (z * w)) (w • deriv f ((t : ℂ) * w)) (t : ℂ) := by
      have hz : HasDerivAt (fun z : ℂ => z * w) w (t : ℂ) := by
        simpa using (hasDerivAt_id (t : ℂ)).mul_const w
      exact ht.hasDerivAt.scomp (t : ℂ) hz
    have h2 : HasDerivAt (fun s : ℝ => f ((s : ℂ) * w)) (w • deriv f ((t : ℂ) * w)) t := by
      have hof : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := (hasDerivAt_id t).ofReal_comp
      simpa [Function.comp_def] using
        (h_comp_c.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hof
    exact (hasDerivAt_toLp_prod (hline_deriv t) h2).deriv
  have hd0 : deriv (holoNormalSection f θ) 0 = WithLp.toLp 2 (w, 0) := by
    have h0 := hev_deriv.self_of_nhds
    simpa [h0_line, hf'] using h0
  have hdiff_deriv : DifferentiableAt ℂ (deriv f) 0 := by
    have hcd1 : ContDiffAt ℂ 1 (deriv f) 0 := by
      have h1 := hf.fderiv_right (m := 1) (by norm_num)
      have hL := (ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ (Fin d)) (1 : ℂ)).contDiff (n := 1)
      have heq : deriv f = fun z => fderiv ℂ f z 1 := rfl
      rw [heq]
      exact hL.contDiffAt.comp 0 h1
    exact hcd1.differentiableAt (by norm_num)
  have h_deriv_comp_c : HasDerivAt (fun z : ℂ => deriv f (z * w))
      (w • deriv (deriv f) 0) ((0 : ℝ) : ℂ) := by
    have hz : HasDerivAt (fun z : ℂ => z * w) w ((0 : ℝ) : ℂ) := by
      simpa using (hasDerivAt_id ((0 : ℝ) : ℂ)).mul_const w
    have h := hdiff_deriv.hasDerivAt.scomp_of_eq ((0 : ℝ) : ℂ) hz (by simp)
    simpa [Function.comp_def] using h
  have h_deriv_comp_r : HasDerivAt (fun s : ℝ => w • deriv f ((s : ℂ) * w))
      ((w * w) • iteratedDeriv 2 f 0) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => deriv f ((s : ℂ) * w)) (w • deriv (deriv f) 0) 0 := by
      have hof : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) 0 := (hasDerivAt_id (0 : ℝ)).ofReal_comp
      simpa [Function.comp_def] using
        (h_deriv_comp_c.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt 0 hof
    have h2 : HasDerivAt (fun s : ℝ => w • deriv f ((s : ℂ) * w))
        (w • (w • deriv (deriv f) 0)) 0 := by
      let hL := (w • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin d))).restrictScalars ℝ
      simpa [hL, Function.comp_def] using hL.hasFDerivAt.comp_hasDerivAt 0 h1
    have h2_eq : deriv (deriv f) 0 = iteratedDeriv 2 f 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rwa [smul_smul, h2_eq] at h2
  have hd2 : iteratedDeriv 2 (holoNormalSection f θ) 0 =
      WithLp.toLp 2 (0, (w * w) • iteratedDeriv 2 f 0) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [Filter.EventuallyEq.deriv_eq hev_deriv]
    exact (hasDerivAt_toLp_prod (hasDerivAt_const 0 w) h_deriv_comp_r).deriv
  exact ⟨hd0, hd2⟩

theorem OMA.solution : type_of% @OMA.S_mo_441336.main := by
  constructor
  · intro d f hf _hf0 hf'
    set B := fderiv ℝ (fderiv ℝ f) 0
    let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let e₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let a := B e₁ e₁
    let b := (1 / 2 : ℝ) • (B e₁ e₂ + B e₂ e₁)
    let c := B e₂ e₂
    let H := (1 / 2 : ℝ) • (a + c)
    let u₀ := (1 / 2 : ℝ) • (a - c)
    let w₀ := b
    rcases exists_orthogonal_ellipse_axes u₀ w₀ with ⟨u, w, θ₀, huw, hrot⟩
    refine ⟨H, u, w, θ₀, huw, ?_⟩
    intro θ
    rcases realNormalSection_derivs hf hf' θ with ⟨hd1, hd2⟩
    have hcurv : curveCurvature (𝕜 := ℝ) (realNormalSection f θ) 0 =
        ‖B (unitDir θ) (unitDir θ)‖ := by
      unfold curveCurvature
      dsimp only
      rw [hd1, hd2]
      have hnv : ‖(WithLp.toLp 2 (unitDir θ, (0 : EuclideanSpace ℝ (Fin d))) :
          WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin d)))‖ = 1 := by
        rw [norm_toLp_prod_zero_right, norm_unitDir]
      have hinner : inner ℝ
          (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 2)), B (unitDir θ) (unitDir θ)) :
            WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin d)))
          (WithLp.toLp 2 (unitDir θ, (0 : EuclideanSpace ℝ (Fin d))) :
            WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin d))) = 0 := by
        rw [WithLp.prod_inner_apply]
        simp
      rw [hinner, hnv]
      simp [B]
    rw [hcurv]
    have hdir : unitDir θ = Real.cos θ • e₁ + Real.sin θ • e₂ := by
      ext i
      fin_cases i <;> simp [unitDir, e₁, e₂]
    have hB : B (unitDir θ) (unitDir θ) =
        H + Real.cos (2 * θ) • u₀ + Real.sin (2 * θ) • w₀ := by
      rw [hdir]
      simp only [map_add, map_smul, add_apply, smul_apply]
      have hcos2 : Real.cos (2 * θ) = 2 * Real.cos θ ^ 2 - 1 := Real.cos_two_mul θ
      have hsin2 : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ := Real.sin_two_mul θ
      have hpyth : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
      have hc1 : (1 / 2 : ℝ) + Real.cos (2 * θ) * (1 / 2 : ℝ) = Real.cos θ * Real.cos θ := by
        nlinarith
      have hc2 : (1 / 2 : ℝ) - Real.cos (2 * θ) * (1 / 2 : ℝ) = Real.sin θ * Real.sin θ := by
        nlinarith
      have hc3 : Real.sin (2 * θ) * (1 / 2 : ℝ) = Real.cos θ * Real.sin θ := by
        nlinarith
      have hc3' : Real.sin (2 * θ) * (1 / 2 : ℝ) = Real.sin θ * Real.cos θ := by
        nlinarith
      dsimp only [H, u₀, w₀, a, b, c]
      simp only [smul_add, smul_sub, smul_smul]
      rw [← hc1, ← hc2, ← hc3, ← hc3']
      simp only [add_smul, sub_smul]
      abel
    rw [hB, add_assoc, hrot θ, ← add_assoc]
  · intro d f hf _hf0 hf' θ
    set w : ℂ := Complex.exp (θ * Complex.I)
    rcases holoNormalSection_derivs hf hf' θ with ⟨hd1, hd2⟩
    unfold curveCurvature
    dsimp only
    rw [hd1, hd2]
    have hnw : ‖w‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
    have hnv : ‖(WithLp.toLp 2 (w, (0 : EuclideanSpace ℂ (Fin d))) :
        WithLp 2 (ℂ × EuclideanSpace ℂ (Fin d)))‖ = 1 := by
      rw [norm_toLp_prod_zero_right_complex, hnw]
    have hinner : inner ℂ
        (WithLp.toLp 2 ((0 : ℂ), (w * w) • iteratedDeriv 2 f 0) :
          WithLp 2 (ℂ × EuclideanSpace ℂ (Fin d)))
        (WithLp.toLp 2 (w, (0 : EuclideanSpace ℂ (Fin d))) :
          WithLp 2 (ℂ × EuclideanSpace ℂ (Fin d))) = 0 := by
      rw [WithLp.prod_inner_apply]
      simp
    rw [hinner, hnv]
    simp [norm_smul]
