import OMAStatements.S_mo_337288

/-!
Proof: take the high-frequency perturbation `g z = δ · exp (i M Re z₀)`. Then `|g| = δ`, `g` is
smooth, and the real derivative of `g` in the direction `e₀` has norm `δ M`. On the closed ball of
radius `1/2` (a compact subset of the unit ball where `f` is analytic) the derivative of `f` in the
direction `e₀` is bounded by some `B`; choosing `δ M = B + ε + 1` makes the gradient norm of
`f + g` exceed `ε` at every point of the half-ball, so the required implication holds everywhere.
-/

namespace OMA.S_mo_337288

open scoped ContDiff

theorem grad_ge {n : ℕ} (u : EuclideanSpace ℂ (Fin n) → ℂ) (z : EuclideanSpace ℂ (Fin n))
    (j : Fin n) : ‖fderiv ℝ u z (EuclideanSpace.single j (1 : ℂ))‖ ≤ gradNorm u z := by
  unfold gradNorm
  simp only
  have h1 : ‖fderiv ℝ u z (EuclideanSpace.single j (1 : ℂ))‖ ^ 2 ≤
      ∑ j : Fin n, (‖fderiv ℝ u z (EuclideanSpace.single j (1 : ℂ))‖ ^ 2 +
        ‖fderiv ℝ u z (Complex.I • EuclideanSpace.single j (1 : ℂ))‖ ^ 2) := by
    refine le_trans ?_ (Finset.single_le_sum (f := fun j : Fin n =>
      ‖fderiv ℝ u z (EuclideanSpace.single j (1 : ℂ))‖ ^ 2 +
        ‖fderiv ℝ u z (Complex.I • EuclideanSpace.single j (1 : ℂ))‖ ^ 2)
      (fun i _ => by positivity) (Finset.mem_univ j))
    nlinarith [sq_nonneg ‖fderiv ℝ u z (Complex.I • EuclideanSpace.single j (1 : ℂ))‖]
  have := Real.sqrt_le_sqrt h1
  rwa [Real.sqrt_sq (norm_nonneg _)] at this

end OMA.S_mo_337288

open scoped ContDiff in
open OMA.S_mo_337288 in
theorem OMA.solution : type_of% @OMA.S_mo_337288.main := by
  intro n hn f hf δ ε hδ hε
  set j0 : Fin n := ⟨0, hn⟩
  set e0 : EuclideanSpace ℂ (Fin n) := EuclideanSpace.single j0 (1 : ℂ)
  -- bound on the derivative of `f` in direction `e0` over the closed half-ball
  have hcd : ContDiffOn ℝ ∞ f (Metric.ball 0 1) :=
    (hf.contDiffOn (n := ∞) Metric.isOpen_ball.uniqueDiffOn).restrict_scalars ℝ
  have hcont : ContinuousOn (fun z => fderiv ℝ f z e0) (Metric.ball 0 1) :=
    (hcd.continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by simp)).clm_apply continuousOn_const
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : EuclideanSpace ℂ (Fin n)) (1 / 2)).exists_bound_of_continuousOn
    (hcont.mono (Metric.closedBall_subset_ball (by norm_num)))
  set B' := max B 0
  set M : ℝ := (B' + ε + 1) / δ
  have hM : δ * M = B' + ε + 1 := by
    simp only [M]; field_simp
  set L : EuclideanSpace ℂ (Fin n) →L[ℝ] ℂ := (Complex.I * (M : ℂ)) •
    (Complex.ofRealCLM.comp (Complex.reCLM.comp ((EuclideanSpace.proj j0).restrictScalars ℝ)))
  have hLre : ∀ z, (L z).re = 0 := by
    intro z; simp [L]
  have hLe : L e0 = Complex.I * (M : ℂ) := by
    simp [L, e0]
  refine ⟨fun z => (δ : ℂ) * Complex.exp (L z), ?_, ?_, ?_⟩
  · exact (contDiff_const.mul (Complex.contDiff_exp.comp L.contDiff)).contDiffOn
  · intro z _
    rw [norm_mul, Complex.norm_exp, hLre, Real.exp_zero, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hδ]
  · intro z hz _
    have hz1 : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1 :=
      Metric.ball_subset_ball (by norm_num) hz
    have hfd : DifferentiableAt ℝ f z :=
      ((hf z hz1).differentiableAt).restrictScalars ℝ
    have hg : HasFDerivAt (fun w => (δ : ℂ) * Complex.exp (L w))
        (((δ : ℂ) * Complex.exp (L z)) • L) z := by
      have h1 := ((Complex.hasDerivAt_exp (L z)).const_mul (δ : ℂ)).comp_hasFDerivAt z
        L.hasFDerivAt
      exact h1
    have hsum : fderiv ℝ (fun w => f w + (δ : ℂ) * Complex.exp (L w)) z e0 =
        fderiv ℝ f z e0 + ((δ : ℂ) * Complex.exp (L z)) * (Complex.I * (M : ℂ)) := by
      have h2 : HasFDerivAt (fun w => f w + (δ : ℂ) * Complex.exp (L w))
          (fderiv ℝ f z + ((δ : ℂ) * Complex.exp (L z)) • L) z := hfd.hasFDerivAt.add hg
      rw [h2.fderiv]
      simp [hLe]
    have hnorm : ‖((δ : ℂ) * Complex.exp (L z)) * (Complex.I * (M : ℂ))‖ = δ * M := by
      have hMpos : 0 < M := by positivity
      rw [norm_mul, norm_mul, Complex.norm_exp, hLre, Real.exp_zero, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hδ, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hMpos]
    have hBz : ‖fderiv ℝ f z e0‖ ≤ B' :=
      (hB z (Metric.ball_subset_closedBall hz)).trans (le_max_left _ _)
    have key := grad_ge (fun w => f w + (δ : ℂ) * Complex.exp (L w)) z j0
    rw [hsum] at key
    have tri := norm_sub_norm_le (((δ : ℂ) * Complex.exp (L z)) * (Complex.I * (M : ℂ)))
      (-fderiv ℝ f z e0)
    rw [sub_neg_eq_add, add_comm, norm_neg, hnorm] at tri
    linarith
