import FormalConjectures.Paper.DeGiorgi

-- Reduction DeGiorgi.DeGiorgi_le_eight.R1 of De Giorgi's conjecture — DeGiorgi le eight
-- Credit: @mucoucah
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Credit for proved ingredients (see proofs/DeGiorgi.DeGiorgi_le_eight.lean): cylindrical
-- dimension descent and reflection Laplacian adapted from Lettucrisp (DeGiorgi_ge_nine.R1.H2);
-- the Savin / asymptotic-limit split follows ZenimXD (DeGiorgi_eight.R1, PR 1464); strictMono_line
-- adapted from Robert Beathard (DeGiorgi_ge_nine.R1.H1.R1); hyperplanes from constant quotients
-- adapted from Elnasri (DeGiorgi_three.R1, PR 5218) and dk8827 (DeGiorgi_two.R1, PR 1171).
--
-- What is proved here (no sorry):
-- * cylindrical dimension descent: DeGiorgi_conclusion 8 implies DeGiorgi_conclusion n for 1 <= n <= 8;
-- * an Omori-Yau maximum principle giving u <= 1 for every bounded solution, hence the limit of
--   u along each e0-line at +infinity equals 1 as soon as it is at least 1 (H1);
-- * the limit -1 at -infinity, from H1 applied to the point reflection y -> -u(-y);
-- * hyperplane level sets from constant derivative quotients (the conclusion of H2).
-- Remaining:
-- * H1 (open core, dimension 8): along every e0-line a bounded solution with positive first
--   derivative gets arbitrarily close to 1 (only this one-sided statement at +infinity is needed).
-- * H2 (Savin, Ann. of Math. 169 (2009)) in dimension 8, in constant-derivative-quotient form.

namespace OMA.R_DeGiorgi_DeGiorgi_le_eight_R1

open ContDiff Set InnerProductSpace EuclideanGeometry Metric Filter Topology
open scoped Laplacian
section MaxPrinciple

variable {n : ℕ}


private lemma line_deriv {u : ℝ^n → ℝ} (hu : ContDiff ℝ 2 u) (x d : ℝ^n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => u (x + s • d)) (fderiv ℝ u (x + t • d) d) t :=
  (hu.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t
    (by simpa using (((hasDerivAt_id t).smul_const d).const_add x))

private lemma line_second {u : ℝ^n → ℝ} (hu : ContDiff ℝ 2 u) (x d : ℝ^n) :
    HasDerivAt (fun t : ℝ => fderiv ℝ u (x + t • d) d) (((fderiv ℝ (fderiv ℝ u) x d) d)) 0 := by
  have hF : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hl : HasDerivAt (fun t : ℝ => x + t • d) d 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const d).const_add x)
  have h := (hF.differentiable one_ne_zero (x + (0 : ℝ) • d)).hasFDerivAt.comp_hasDerivAt 0 hl
  have he := h.clm_apply (hasDerivAt_const (0 : ℝ) d)
  simpa using he

private lemma second_neg_dir (u : ℝ^n → ℝ) (x d : ℝ^n) :
    ((fderiv ℝ (fderiv ℝ u) x (-d)) (-d)) = ((fderiv ℝ (fderiv ℝ u) x d) d) := by
  simp

private lemma sum_second {u : ℝ^n → ℝ} (b : OrthonormalBasis (Fin n) ℝ (ℝ^n)) (x : ℝ^n) :
    (Δ u) x = ∑ i : Fin n, ((fderiv ℝ (fderiv ℝ u) x (b i)) (b i)) := by
  simp [laplacian_eq_iteratedFDeriv_orthonormalBasis u b, iteratedFDeriv_two_apply]

private lemma quadratic_deriv (a b c t : ℝ) :
    HasDerivAt (fun s : ℝ => a + b * s + c * s ^ 2) (b + 2 * c * t) t := by
  have h := (((hasDerivAt_id t).const_mul b).const_add a).add
    ((hasDerivAt_pow 2 t).const_mul c)
  change HasDerivAt (fun s : ℝ => a + b * s + c * s ^ 2) _ t at h
  simpa [mul_comm c, mul_assoc, mul_left_comm] using h

private lemma affine_deriv (a b t : ℝ) :
    HasDerivAt (fun s : ℝ => a + b * s) b t := by
  simpa using (((hasDerivAt_id t).const_mul b).const_add a)

private lemma local_max_second_nonpos {f g : ℝ → ℝ} {s : ℝ}
    (hf : ∀ t, HasDerivAt f (g t) t) (hg : HasDerivAt g s 0)
    (hm : IsLocalMax f 0) : s ≤ 0 := by
  by_contra! hs
  have hg0 : g 0 = 0 := (hf 0).deriv.symm.trans hm.deriv_eq_zero
  have hslope : Tendsto (fun t : ℝ => (t - 0)⁻¹ • (g t - g 0)) (𝓝[≠] (0 : ℝ)) (𝓝 s) :=
    hasDerivAt_iff_tendsto_slope.mp hg
  have hpos_ev : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), 0 < (t - 0)⁻¹ • (g t - g 0) :=
    hslope.eventually (lt_mem_nhds hs)
  have hcomb : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), 0 < (t - 0)⁻¹ • (g t - g 0) ∧ f t ≤ f 0 :=
    hpos_ev.and (hm.filter_mono nhdsWithin_le_nhds)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hcomb
  obtain ⟨δ, hδpos, hδ⟩ := hcomb
  have hhalf_pos : 0 < δ / 2 := half_pos hδpos
  have hcont : ContinuousOn f (Icc 0 (δ / 2)) :=
    fun t _ => (hf t).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (Ioo 0 (δ / 2)) :=
    fun t _ => (hf t).differentiableAt.differentiableWithinAt
  obtain ⟨c, ⟨hc0, hc1⟩, hcmvt⟩ := exists_deriv_eq_slope f hhalf_pos hcont hdiff
  have hc_dist : dist c 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hc0]
    linarith
  have hc_ne : c ≠ 0 := hc0.ne'
  have hgc_slope : 0 < (c - 0)⁻¹ • (g c - g 0) := (hδ hc_dist hc_ne).1
  rw [sub_zero, hg0, sub_zero, smul_eq_mul] at hgc_slope
  have hgc_pos : 0 < g c := by
    have hc_inv_pos : 0 < c⁻¹ := inv_pos.mpr hc0
    nlinarith
  have hhalf_dist : dist (δ / 2) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hhalf_pos]
    linarith
  have hle : f (δ / 2) ≤ f 0 := (hδ hhalf_dist hhalf_pos.ne').2
  have hslope_nonpos : (f (δ / 2) - f 0) / (δ / 2 - 0) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (by linarith)
  rw [(hf c).deriv] at hcmvt
  linarith

/-- Omori-Yau style maximum principle on `ℝ^n`: for any `C^2` function bounded above,
any basepoint `x₀`, and any `ε > 0`, there is a point `x` where `u x` is almost as large as
`u x₀` and `Δ u x ≤ 2 n ε`. -/
lemma exists_near_max_laplacian_le {u : ℝ^n → ℝ} (hu : ContDiff ℝ 2 u)
    {C : ℝ} (hC : ∀ x, u x ≤ C) (x₀ : ℝ^n) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : ℝ^n, u x₀ - ε * ‖x₀‖ ^ 2 ≤ u x ∧ (Δ u) x ≤ 2 * (n : ℝ) * ε := by
  let v : ℝ^n → ℝ := fun x => u x - ε * ‖x‖ ^ 2
  have hv_cont : Continuous v := by
    dsimp [v]
    exact hu.continuous.sub (continuous_const.mul (continuous_norm.pow 2))
  let R : ℝ := max ‖x₀‖ (Real.sqrt (max 0 ((C - v x₀) / ε))) + 1
  have hR_ge_x₀ : ‖x₀‖ ≤ R := by
    dsimp [R]
    linarith [le_max_left ‖x₀‖ (Real.sqrt (max 0 ((C - v x₀) / ε)))]
  have hR_ge_sqrt : Real.sqrt (max 0 ((C - v x₀) / ε)) ≤ R := by
    dsimp [R]
    linarith [le_max_right ‖x₀‖ (Real.sqrt (max 0 ((C - v x₀) / ε)))]
  have hx₀_mem : x₀ ∈ closedBall (0 : ℝ^n) R := by
    rw [mem_closedBall, dist_zero_right]
    exact hR_ge_x₀
  obtain ⟨x, hx_mem, hx_max⟩ := (isCompact_closedBall (0 : ℝ^n) R).exists_isMaxOn
    ⟨x₀, hx₀_mem⟩ hv_cont.continuousOn
  have hglobal : ∀ y : ℝ^n, v y ≤ v x := by
    intro y
    by_cases hy : y ∈ closedBall (0 : ℝ^n) R
    · exact isMaxOn_iff.mp hx_max y hy
    · have hnorm_gt : R < ‖y‖ := by
        rw [mem_closedBall, dist_zero_right, not_le] at hy
        exact hy
      have hsqrt_le_y : Real.sqrt (max 0 ((C - v x₀) / ε)) ≤ ‖y‖ :=
        hR_ge_sqrt.trans hnorm_gt.le
      have hsq : max 0 ((C - v x₀) / ε) ≤ ‖y‖ ^ 2 := by
        have hnn : 0 ≤ Real.sqrt (max 0 ((C - v x₀) / ε)) := Real.sqrt_nonneg _
        have h1 : (Real.sqrt (max 0 ((C - v x₀) / ε))) ^ 2 ≤ ‖y‖ ^ 2 :=
          sq_le_sq' (by linarith) hsqrt_le_y
        rwa [Real.sq_sqrt (le_max_left _ _)] at h1
      have hdiv : (C - v x₀) / ε ≤ ‖y‖ ^ 2 := (le_max_right _ _).trans hsq
      have hmul : C - v x₀ ≤ ε * ‖y‖ ^ 2 := by
        have h1 := (div_le_iff₀ hε).mp hdiv
        linarith
      have hvy : v y ≤ v x₀ := by
        dsimp [v]
        linarith [hC y]
      exact hvy.trans (isMaxOn_iff.mp hx_max x₀ hx₀_mem)
  refine ⟨x, ?_, ?_⟩
  · have hvx₀ : v x₀ ≤ v x := hglobal x₀
    dsimp [v] at hvx₀
    have hnn : 0 ≤ ε * ‖x‖ ^ 2 := by positivity
    linarith
  · let b := EuclideanSpace.basisFun (Fin n) ℝ
    rw [sum_second b x]
    have hterm : ∀ i : Fin n, ((fderiv ℝ (fderiv ℝ u) x (b i)) (b i)) ≤ 2 * ε := by
      intro i
      let e := b i
      have he : ‖e‖ = 1 := b.orthonormal.norm_eq_one i
      let a := ε * ‖x‖ ^ 2
      let b1 := 2 * ε * inner ℝ x e
      let F (t : ℝ) := u (x + t • e) - (a + b1 * t + ε * t ^ 2)
      let D (t : ℝ) := fderiv ℝ u (x + t • e) e - (b1 + 2 * ε * t)
      have hF_eq : ∀ t : ℝ, F t = v (x + t • e) := by
        intro t
        dsimp [F, v, a, b1]
        rw [norm_add_sq_real, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs,
          real_inner_smul_right]
        ring
      have hmF : IsLocalMax F 0 := by
        refine Filter.Eventually.of_forall fun t => ?_
        rw [hF_eq t, hF_eq 0, zero_smul, add_zero]
        exact hglobal (x + t • e)
      have hF : ∀ t, HasDerivAt F (D t) t := fun t =>
        (line_deriv hu x e t).sub (quadratic_deriv a b1 ε t)
      have hD : HasDerivAt D (((fderiv ℝ (fderiv ℝ u) x e) e) - 2 * ε) 0 :=
        (line_second hu x e).sub (affine_deriv b1 (2 * ε) 0)
      have hle := local_max_second_nonpos hF hD hmF
      linarith
    calc
      ∑ i : Fin n, ((fderiv ℝ (fderiv ℝ u) x (b i)) (b i)) ≤ ∑ _i : Fin n, (2 * ε) :=
        Finset.sum_le_sum fun i _ => hterm i
      _ = 2 * (n : ℝ) * ε := by
        simp [Finset.sum_const, nsmul_eq_mul]
        ring

/-- Upper bound `u x ≤ 1` for every bounded classical solution of `Δ u + u - u^3 = 0`. -/
lemma le_one_of_isBoundedSolution [NeZero n] {u : ℝ^n → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (x₀ : ℝ^n) : u x₀ ≤ 1 := by
  by_contra! hgt
  obtain ⟨C, hC⟩ := hu.bounded
  let δ := u x₀ - 1
  have hδ : 0 < δ := sub_pos.mpr hgt
  let s := 1 + δ / 2
  have hs1 : 1 < s := by dsimp [s]; linarith
  have hs_gap : 0 < s ^ 3 - s := by
    have hfac : s ^ 3 - s = s * (s - 1) * (s + 1) := by ring
    rw [hfac]
    have h1 : 0 < s := by linarith
    have h2 : 0 < s - 1 := by linarith
    have h3 : 0 < s + 1 := by linarith
    positivity
  let E := ‖x₀‖ ^ 2 + 1
  have hE : 0 < E := by dsimp [E]; positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  let ε := min (δ / (2 * E)) ((s ^ 3 - s) / (4 * (n : ℝ)))
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  obtain ⟨x, hx_val, hx_lap⟩ := exists_near_max_laplacian_le hu.regular
    (fun y => (le_abs_self (u y)).trans (hC y)) x₀ hε
  have hε_x₀ : ε * ‖x₀‖ ^ 2 ≤ δ / 2 := by
    calc
      ε * ‖x₀‖ ^ 2 ≤ ε * E := by
        apply mul_le_mul_of_nonneg_left _ hε.le
        dsimp [E]; linarith
      _ ≤ (δ / (2 * E)) * E := mul_le_mul_of_nonneg_right (min_le_left _ _) hE.le
      _ = δ / 2 := by field_simp
  have hux_ge : s ≤ u x := by
    dsimp [s, δ] at *
    linarith
  have hcub_mono : s ^ 3 - s ≤ (u x) ^ 3 - u x := by
    have hfac : (u x) ^ 3 - u x - (s ^ 3 - s) = (u x - s) * ((u x) ^ 2 + u x * s + s ^ 2 - 1) := by
      ring
    have h1 : 0 ≤ u x - s := sub_nonneg.mpr hux_ge
    have h2 : 0 ≤ (u x) ^ 2 + u x * s + s ^ 2 - 1 := by nlinarith
    linarith [mul_nonneg h1 h2]
  have hlap_lt : 2 * (n : ℝ) * ε < s ^ 3 - s := by
    have h1 : ε ≤ (s ^ 3 - s) / (4 * (n : ℝ)) := min_le_right _ _
    have h2 : 2 * (n : ℝ) * ε ≤ (s ^ 3 - s) / 2 := by
      calc
        2 * (n : ℝ) * ε ≤ 2 * (n : ℝ) * ((s ^ 3 - s) / (4 * (n : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (s ^ 3 - s) / 2 := by field_simp; ring
    linarith
  have hpde : (u x) ^ 3 - u x = (Δ u) x := by linarith [hu.solution x]
  linarith

/-- Negating a bounded solution yields another bounded solution. -/
lemma neg_isBoundedSolution [NeZero n] {u : ℝ^n → ℝ} (hu : DeGiorgi.IsBoundedSolution u) :
    DeGiorgi.IsBoundedSolution (-u) := by
  refine ⟨hu.regular.neg, ?_, ?_⟩
  · obtain ⟨C, hC⟩ := hu.bounded
    exact ⟨C, fun x => by simpa using hC x⟩
  · intro x
    rw [laplacian_neg]
    simp only [Pi.neg_apply]
    linear_combination (-1 : ℝ) * hu.solution x

/-- Global maximum principle: every bounded classical solution of `Δ u + u - u^3 = 0` on `ℝ^n`
satisfies `|u x| ≤ 1` everywhere. -/
lemma abs_le_one_of_isBoundedSolution [NeZero n] {u : ℝ^n → ℝ}
    (hu : DeGiorgi.IsBoundedSolution u) (x : ℝ^n) : |u x| ≤ 1 := by
  rw [abs_le]
  refine ⟨?_, le_one_of_isBoundedSolution hu x⟩
  have h := le_one_of_isBoundedSolution (neg_isBoundedSolution hu) x
  simp only [Pi.neg_apply] at h
  linarith

/-- Strict monotonicity of `u` along every line in the first coordinate direction. -/
lemma strictMono_line [NeZero n]
    {u : ℝ^n → ℝ} (hu_pos : DeGiorgi.HasPositiveDeriv u) (x : ℝ^n) :
    StrictMono (fun t : ℝ => u (x + t • EuclideanSpace.single (0 : Fin n) (1 : ℝ))) := by
  let e₀ : ℝ^n := EuclideanSpace.single (0 : Fin n) (1 : ℝ)
  refine strictMono_of_deriv_pos fun t => ?_
  have hpos : 0 < lineDeriv ℝ u (x + t • e₀) e₀ := hu_pos (x + t • e₀)
  have hshift :
      deriv (fun s : ℝ => u (x + s • e₀)) (t + 0) =
      deriv (fun s : ℝ => u (x + (t + s) • e₀)) 0 :=
    (deriv_comp_const_add (f := fun s : ℝ => u (x + s • e₀)) t 0).symm
  rw [add_zero] at hshift
  have hfun :
      (fun s : ℝ => u (x + (t + s) • e₀)) =
      (fun s : ℝ => u ((x + t • e₀) + s • e₀)) := by
    funext s
    rw [add_smul, add_assoc]
  rw [hshift, hfun]
  exact hpos

/-- Strict bounds `-1 < u x < 1` for every bounded solution with positive first derivative. -/
lemma abs_lt_one_of_pos_deriv [NeZero n] {u : ℝ^n → ℝ}
    (hu : DeGiorgi.IsBoundedSolution u) (hu_pos : DeGiorgi.HasPositiveDeriv u) (x : ℝ^n) :
    -1 < u x ∧ u x < 1 := by
  have hmono := strictMono_line hu_pos x
  have hlt1 : u (x + (0 : ℝ) • EuclideanSpace.single (0 : Fin n) (1 : ℝ)) <
      u (x + (1 : ℝ) • EuclideanSpace.single (0 : Fin n) (1 : ℝ)) := hmono (by norm_num)
  have hlt2 : u (x + (-1 : ℝ) • EuclideanSpace.single (0 : Fin n) (1 : ℝ)) <
      u (x + (0 : ℝ) • EuclideanSpace.single (0 : Fin n) (1 : ℝ)) := hmono (by norm_num)
  simp only [zero_smul, add_zero] at hlt1 hlt2
  have hb1 := (abs_le.mp (abs_le_one_of_isBoundedSolution hu
    (x + (1 : ℝ) • EuclideanSpace.single (0 : Fin n) (1 : ℝ)))).2
  have hb2 := (abs_le.mp (abs_le_one_of_isBoundedSolution hu
    (x + (-1 : ℝ) • EuclideanSpace.single (0 : Fin n) (1 : ℝ)))).1
  exact ⟨by linarith, by linarith⟩

/-- A bounded monotone solution cannot stay uniformly below any strictly negative threshold. -/
lemma exists_gt_of_neg_threshold [NeZero n] {u : ℝ^n → ℝ}
    (hu : DeGiorgi.IsBoundedSolution u) (hu_pos : DeGiorgi.HasPositiveDeriv u)
    {M : ℝ} (hM : M < 0) : ∃ x : ℝ^n, M < u x := by
  by_contra! hle
  have h0 : -1 < u 0 := (abs_lt_one_of_pos_deriv hu hu_pos 0).1
  let a := (u 0 - 1) / 2
  have ha_gt : -1 < a := by dsimp [a]; linarith
  have ha_lt : a < u 0 := by dsimp [a]; linarith
  have ha_neg : a < 0 := lt_of_lt_of_le ha_lt ((hle 0).trans hM.le)
  have h1a : 0 < 1 - a ^ 2 := by nlinarith
  have hgap : 0 < (-M) * (1 - a ^ 2) := mul_pos (by linarith) h1a
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  let ε := ((-M) * (1 - a ^ 2)) / (4 * (n : ℝ))
  have hε : 0 < ε := by positivity
  obtain ⟨x, hx_val, hx_lap⟩ := exists_near_max_laplacian_le hu.regular hle 0 hε
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    sub_zero] at hx_val
  have hux_ge : a < u x := ha_lt.trans_le hx_val
  have hux_le : u x ≤ M := hle x
  have hux_sq : (u x) ^ 2 ≤ a ^ 2 := by nlinarith
  have hcub_ge : (-M) * (1 - a ^ 2) ≤ (u x) ^ 3 - u x := by
    have h1 : 1 - a ^ 2 ≤ 1 - (u x) ^ 2 := by linarith
    have h2 : -M ≤ -(u x) := by linarith
    have h3 : 0 ≤ 1 - a ^ 2 := by nlinarith
    have h4 : (-M) * (1 - a ^ 2) ≤ (-(u x)) * (1 - (u x) ^ 2) :=
      mul_le_mul h2 h1 h3 (by linarith)
    linarith
  have hlap_lt : 2 * (n : ℝ) * ε < (-M) * (1 - a ^ 2) := by
    have h1 : 2 * (n : ℝ) * ε = ((-M) * (1 - a ^ 2)) / 2 := by
      dsimp [ε]; field_simp; ring
    linarith
  have hpde : (u x) ^ 3 - u x = (Δ u) x := by linarith [hu.solution x]
  linarith

/-- The values of a bounded solution along a line are bounded above. -/
lemma bddAbove_line [NeZero n]
    {u : ℝ^n → ℝ} (hu : DeGiorgi.IsBoundedSolution u) (x : ℝ^n) :
    BddAbove (Set.range (fun t : ℝ => u (x + t • EuclideanSpace.single (0 : Fin n) (1 : ℝ)))) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact le_one_of_isBoundedSolution hu _

/-- The values of a bounded solution along a line are bounded below. -/
lemma bddBelow_line [NeZero n]
    {u : ℝ^n → ℝ} (hu : DeGiorgi.IsBoundedSolution u) (x : ℝ^n) :
    BddBelow (Set.range (fun t : ℝ => u (x + t • EuclideanSpace.single (0 : Fin n) (1 : ℝ)))) := by
  refine ⟨-1, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact (abs_le.mp (abs_le_one_of_isBoundedSolution hu _)).1

/-- The supremum along every first-coordinate line is at most `1`. -/
lemma ciSup_line_le_one [NeZero n]
    {u : ℝ^n → ℝ} (hu : DeGiorgi.IsBoundedSolution u) (x : ℝ^n) :
    (⨆ t : ℝ, u (x + t • EuclideanSpace.single (0 : Fin n) (1 : ℝ))) ≤ 1 :=
  ciSup_le fun _ => le_one_of_isBoundedSolution hu _

/-- The infimum along every first-coordinate line is at least `-1`. -/
lemma neg_one_le_ciInf_line [NeZero n]
    {u : ℝ^n → ℝ} (hu : DeGiorgi.IsBoundedSolution u) (x : ℝ^n) :
    -1 ≤ (⨅ t : ℝ, u (x + t • EuclideanSpace.single (0 : Fin n) (1 : ℝ))) :=
  le_ciInf fun _ => (abs_le.mp (abs_le_one_of_isBoundedSolution hu _)).1

/-- The limit at plus infinity along the first coordinate exists and is the supremum over the line. -/
lemma tendsto_line_atTop [NeZero n]
    {u : ℝ^n → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hu_pos : DeGiorgi.HasPositiveDeriv u) (x : ℝ^n) :
    Tendsto (fun t : ℝ => u (x + t • EuclideanSpace.single (0 : Fin n) (1 : ℝ))) atTop
      (𝓝 (⨆ t : ℝ, u (x + t • EuclideanSpace.single (0 : Fin n) (1 : ℝ)))) :=
  tendsto_atTop_ciSup (strictMono_line hu_pos x).monotone (bddAbove_line hu x)

/-- The limit at minus infinity along the first coordinate exists and is the infimum over the line. -/
lemma tendsto_line_atBot [NeZero n]
    {u : ℝ^n → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hu_pos : DeGiorgi.HasPositiveDeriv u) (x : ℝ^n) :
    Tendsto (fun t : ℝ => u (x + t • EuclideanSpace.single (0 : Fin n) (1 : ℝ))) atBot
      (𝓝 (⨅ t : ℝ, u (x + t • EuclideanSpace.single (0 : Fin n) (1 : ℝ)))) :=
  tendsto_atBot_ciInf (strictMono_line hu_pos x).monotone (bddBelow_line hu x)

end MaxPrinciple

section SymmetryAndHyperplanes

variable {n : ℕ}


lemma negCLM_apply (y : ℝ^n) : (-ContinuousLinearMap.id ℝ (ℝ^n)) y = -y := by
  simp

/-- The Laplacian commutes with the point reflection `y ↦ -y`. -/
lemma laplacian_comp_neg {u : ℝ^n → ℝ} (hu : ContDiff ℝ 2 u) (x : ℝ^n) :
    (Δ (u ∘ (-ContinuousLinearMap.id ℝ (ℝ^n))) x) = Δ u (-x) := by
  have hL1 := laplacian_eq_iteratedFDeriv_orthonormalBasis (u ∘ (-ContinuousLinearMap.id ℝ (ℝ^n)))
    (EuclideanSpace.basisFun (Fin n) ℝ)
  have hL2 := laplacian_eq_iteratedFDeriv_orthonormalBasis u
    (EuclideanSpace.basisFun (Fin n) ℝ)
  rw [congrFun hL1 x, congrFun hL2 (-x)]
  have hcomp : ∀ w : Fin 2 → ℝ^n,
      iteratedFDeriv ℝ 2 (u ∘ (-ContinuousLinearMap.id ℝ (ℝ^n))) x w =
        iteratedFDeriv ℝ 2 u ((-ContinuousLinearMap.id ℝ (ℝ^n)) x) ((-ContinuousLinearMap.id ℝ (ℝ^n)) ∘ w) := by
    intro w
    have h := ((-ContinuousLinearMap.id ℝ (ℝ^n))).iteratedFDeriv_comp_right (i := 2) hu x (by norm_num)
    simpa [ContinuousMultilinearMap.compContinuousLinearMap_apply, Function.comp_def] using
      congrFun (congrArg DFunLike.coe h) w
  simp_rw [hcomp]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hw : ((-ContinuousLinearMap.id ℝ (ℝ^n)) ∘ ![EuclideanSpace.basisFun (Fin n) ℝ i,
        EuclideanSpace.basisFun (Fin n) ℝ i]) =
      fun k => (-1 : ℝ) • (![EuclideanSpace.basisFun (Fin n) ℝ i,
        EuclideanSpace.basisFun (Fin n) ℝ i] : Fin 2 → ℝ^n) k := by
    funext k
    simp [negCLM_apply]
  rw [negCLM_apply, hw]
  have h3 := (iteratedFDeriv ℝ 2 u (-x)).map_smul_univ (fun _ : Fin 2 => (-1 : ℝ))
    ![EuclideanSpace.basisFun (Fin n) ℝ i, EuclideanSpace.basisFun (Fin n) ℝ i]
  simp only [Fin.prod_univ_two, mul_neg, mul_one, neg_neg, one_smul] at h3
  exact h3

/-- The reflected function `y ↦ -u (-y)` is again a bounded solution. -/
lemma reflect_solution [NeZero n] {u : ℝ^n → ℝ} (hu : DeGiorgi.IsBoundedSolution u) :
    DeGiorgi.IsBoundedSolution (-(u ∘ (-ContinuousLinearMap.id ℝ (ℝ^n)))) := by
  have hreg : ContDiff ℝ 2 (u ∘ (-ContinuousLinearMap.id ℝ (ℝ^n))) := hu.regular.comp ((-ContinuousLinearMap.id ℝ (ℝ^n))).contDiff
  refine ⟨hreg.neg, ?_, ?_⟩
  · obtain ⟨C, hC⟩ := hu.bounded
    refine ⟨C, fun y => ?_⟩
    have h := hC (-y)
    simpa [negCLM_apply] using h
  · intro y
    have h1 : (Δ (u ∘ (-ContinuousLinearMap.id ℝ (ℝ^n))) y) = Δ u (-y) := laplacian_comp_neg hu.regular y
    have h2 := hu.solution (-y)
    rw [laplacian_neg]
    simp only [Pi.neg_apply, Function.comp_apply, h1, negCLM_apply]
    linear_combination (-1 : ℝ) * h2

/-- The reflected function `y ↦ -u (-y)` again has positive first partial derivative. -/
lemma reflect_pos [NeZero n] {u : ℝ^n → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hp : DeGiorgi.HasPositiveDeriv u) : DeGiorgi.HasPositiveDeriv (-(u ∘ (-ContinuousLinearMap.id ℝ (ℝ^n)))) := by
  intro x
  have hud : DifferentiableAt ℝ u ((-ContinuousLinearMap.id ℝ (ℝ^n)) x) :=
    (hu.regular.differentiable (by norm_num)) ((-ContinuousLinearMap.id ℝ (ℝ^n)) x)
  have h1 : HasFDerivAt (u ∘ (-ContinuousLinearMap.id ℝ (ℝ^n))) ((fderiv ℝ u ((-ContinuousLinearMap.id ℝ (ℝ^n)) x)).comp ((-ContinuousLinearMap.id ℝ (ℝ^n)))) x :=
    HasFDerivAt.comp x hud.hasFDerivAt ((-ContinuousLinearMap.id ℝ (ℝ^n))).hasFDerivAt
  have h2 : HasFDerivAt (-(u ∘ (-ContinuousLinearMap.id ℝ (ℝ^n)))) (-((fderiv ℝ u ((-ContinuousLinearMap.id ℝ (ℝ^n)) x)).comp ((-ContinuousLinearMap.id ℝ (ℝ^n))))) x := h1.neg
  rw [h2.differentiableAt.lineDeriv_eq_fderiv, h2.fderiv]
  have h3 := hp ((-ContinuousLinearMap.id ℝ (ℝ^n)) x)
  rw [hud.lineDeriv_eq_fderiv] at h3
  simpa [negCLM_apply] using h3

/-- A bounded monotone solution cannot stay uniformly above any strictly positive threshold
(dual to `exists_gt_of_neg_threshold` via reflection). -/
lemma exists_lt_of_pos_threshold [NeZero n] {u : ℝ^n → ℝ}
    (hu : DeGiorgi.IsBoundedSolution u) (hu_pos : DeGiorgi.HasPositiveDeriv u)
    {M : ℝ} (hM : 0 < M) : ∃ x : ℝ^n, u x < M := by
  obtain ⟨y, hy⟩ := exists_gt_of_neg_threshold (reflect_solution hu) (reflect_pos hu hu_pos)
    (M := -M) (by linarith)
  refine ⟨-y, ?_⟩
  simp only [Pi.neg_apply, Function.comp_apply, negCLM_apply] at hy
  linarith

/-- One-dimensional symmetry implies hyperplane level sets in arbitrary dimension `n ≥ 1`. -/
lemma hyperplanes_of_constant_quotient [NeZero n] (u : ℝ^n → ℝ)
    (hu : Differentiable ℝ u)
    (hv : ∀ x, 0 < fderiv ℝ u x (EuclideanSpace.single (0 : Fin n) (1 : ℝ)))
    (c : Fin n → ℝ)
    (hw : ∀ x (i : Fin n), fderiv ℝ u x (EuclideanSpace.single i (1 : ℝ)) =
      c i * fderiv ℝ u x (EuclideanSpace.single (0 : Fin n) (1 : ℝ))) :
    DeGiorgi.HasHyperplaneLevelSets u := by
  let e0 : ℝ^n := EuclideanSpace.single (0 : Fin n) (1 : ℝ)
  let L : ℝ^n →ₗ[ℝ] ℝ :=
    { toFun := fun d => ∑ i, c i * d i
      map_add' := by
        intro a b
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro r a
        simp [Finset.mul_sum, mul_left_comm] }
  have hL (d : ℝ^n) : L d = ∑ i, c i * d i := rfl
  have hc0 : c 0 = 1 := by
    have h := hw 0 0
    have hpos := hv 0
    have h2 : (c 0 - 1) * fderiv ℝ u 0 (EuclideanSpace.single (0 : Fin n) (1 : ℝ)) = 0 := by
      linear_combination (-1 : ℝ) * h
    rcases mul_eq_zero.mp h2 with h1 | h1
    · linarith
    · exact absurd h1 hpos.ne'
  have hLsingle (i : Fin n) : L (EuclideanSpace.single i (1 : ℝ)) = c i := by
    rw [hL]
    simp
  have hL0 : L e0 = 1 := by
    change L (EuclideanSpace.single (0 : Fin n) (1 : ℝ)) = 1
    rw [hLsingle, hc0]
  have hgradient (x d : ℝ^n) : fderiv ℝ u x d = fderiv ℝ u x e0 * L d := by
    have hlin : (fderiv ℝ u x : ℝ^n →ₗ[ℝ] ℝ) = (fderiv ℝ u x e0) • L := by
      apply (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.ext
      intro i
      simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
        ContinuousLinearMap.coe_coe, LinearMap.smul_apply, smul_eq_mul]
      rw [hLsingle, hw x i]
      ring
    have h := congrArg (fun f : ℝ^n →ₗ[ℝ] ℝ => f d) hlin
    simpa using h
  have hline (x d : ℝ^n) (t : ℝ) :
      HasDerivAt (fun s : ℝ => u (x + s • d)) (fderiv ℝ u (x + t • d) d) t :=
    (hu _).hasFDerivAt.comp_hasDerivAt t
      (by simpa using (((hasDerivAt_id t).smul_const d).const_add x))
  have hsame (x z : ℝ^n) (h : L x = L z) : u x = u z := by
    have hd : L (z - x) = 0 := by rw [map_sub, h, sub_self]
    have hconst (t : ℝ) : deriv (fun s : ℝ => u (x + s • (z - x))) t = 0 := by
      rw [(hline x (z - x) t).deriv, hgradient, hd, mul_zero]
    have h01 := is_const_of_deriv_eq_zero
      (fun t => (hline x (z - x) t).differentiableAt) hconst 0 1
    simpa [add_comm] using h01
  have hdifferent (x z : ℝ^n) (h : u x = u z) : L x = L z := by
    let t := L x - L z
    have hLz : L (z + t • e0) = L x := by
      rw [map_add, map_smul, hL0]
      simp [t]
    have hu0 : u (z + t • e0) = u z := (hsame _ _ hLz).trans h
    have hinj : Function.Injective (fun s : ℝ => u (z + s • e0)) := by
      apply StrictMono.injective
      apply strictMono_of_deriv_pos
      intro s
      rw [(hline z e0 s).deriv]
      exact hv _
    have ht : t = 0 := hinj (by simpa using hu0)
    exact sub_eq_zero.mp ht
  intro y hy
  obtain ⟨x, rfl⟩ := hy
  refine ⟨AffineSubspace.mk' x (LinearMap.ker L), ?_, ?_⟩
  · ext z
    change u z = u x ↔ z ∈ AffineSubspace.mk' x (LinearMap.ker L)
    rw [AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_ker, map_sub, sub_eq_zero]
    exact ⟨hdifferent z x, hsame z x⟩
  · have hsurj : Function.Surjective L := fun r => ⟨r • e0, by simp [hL0]⟩
    have hdim := L.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, finrank_euclideanSpace_fin] at hdim
    simp only [Module.finrank_self] at hdim
    rw [AffineSubspace.direction_mk']
    omega

end SymmetryAndHyperplanes

section DimensionDescent

private lemma proj_emb (m : ℕ) (y : ℝ^m) : ((LinearMap.toContinuousLinearMap ({ toFun := fun x => WithLp.toLp 2 (fun i : Fin m => x i.castSucc), map_add' := fun _ _ => by ext i; rfl, map_smul' := fun _ _ => by ext i; rfl } : ℝ^(m + 1) →ₗ[ℝ] ℝ^m) : ℝ^(m + 1) →L[ℝ] ℝ^m)) (((LinearMap.toContinuousLinearMap ({ toFun := fun y => WithLp.toLp 2 (Fin.snoc (fun i : Fin m => y i) (0 : ℝ)), map_add' := fun _ _ => by ext j; refine Fin.lastCases ?_ (fun i => ?_) j <;> simp [Fin.snoc_last, Fin.snoc_castSucc], map_smul' := fun _ _ => by ext j; refine Fin.lastCases ?_ (fun i => ?_) j <;> simp [Fin.snoc_last, Fin.snoc_castSucc] } : ℝ^m →ₗ[ℝ] ℝ^(m + 1)) : ℝ^m →L[ℝ] ℝ^(m + 1))) y) = y := by
  ext i
  simp [Fin.snoc_castSucc]

private lemma proj_single_castSucc (m : ℕ) (i : Fin m) :
    ((LinearMap.toContinuousLinearMap ({ toFun := fun x => WithLp.toLp 2 (fun i : Fin m => x i.castSucc), map_add' := fun _ _ => by ext i; rfl, map_smul' := fun _ _ => by ext i; rfl } : ℝ^(m + 1) →ₗ[ℝ] ℝ^m) : ℝ^(m + 1) →L[ℝ] ℝ^m)) (EuclideanSpace.single i.castSucc (1 : ℝ)) = EuclideanSpace.single i (1 : ℝ) := by
  ext j
  simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    PiLp.single_apply]
  by_cases h : j = i
  · subst h; simp
  · have h' : j.castSucc ≠ i.castSucc := fun hc => h (Fin.castSucc_injective m hc)
    simp [h, h']

private lemma proj_single_last (m : ℕ) :
    ((LinearMap.toContinuousLinearMap ({ toFun := fun x => WithLp.toLp 2 (fun i : Fin m => x i.castSucc), map_add' := fun _ _ => by ext i; rfl, map_smul' := fun _ _ => by ext i; rfl } : ℝ^(m + 1) →ₗ[ℝ] ℝ^m) : ℝ^(m + 1) →L[ℝ] ℝ^m)) (EuclideanSpace.single (Fin.last m) (1 : ℝ)) = 0 := by
  ext j
  simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    PiLp.zero_apply, PiLp.single_apply]
  have h : j.castSucc ≠ Fin.last m := Fin.castSucc_ne_last j
  simp [h]

private lemma proj_single_zero (m : ℕ) [NeZero m] :
    ((LinearMap.toContinuousLinearMap ({ toFun := fun x => WithLp.toLp 2 (fun i : Fin m => x i.castSucc), map_add' := fun _ _ => by ext i; rfl, map_smul' := fun _ _ => by ext i; rfl } : ℝ^(m + 1) →ₗ[ℝ] ℝ^m) : ℝ^(m + 1) →L[ℝ] ℝ^m)) (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) =
      EuclideanSpace.single (0 : Fin m) (1 : ℝ) := by
  have h0 : (0 : Fin (m + 1)) = (0 : Fin m).castSucc := by
    ext
    simp
  rw [h0]
  exact proj_single_castSucc m 0

private lemma laplacian_comp_proj {m : ℕ} {u : ℝ^m → ℝ} (hu : ContDiff ℝ 2 u) (x : ℝ^(m + 1)) :
    (Δ (u ∘ ((LinearMap.toContinuousLinearMap ({ toFun := fun x => WithLp.toLp 2 (fun i : Fin m => x i.castSucc), map_add' := fun _ _ => by ext i; rfl, map_smul' := fun _ _ => by ext i; rfl } : ℝ^(m + 1) →ₗ[ℝ] ℝ^m) : ℝ^(m + 1) →L[ℝ] ℝ^m))) x) = Δ u (((LinearMap.toContinuousLinearMap ({ toFun := fun x => WithLp.toLp 2 (fun i : Fin m => x i.castSucc), map_add' := fun _ _ => by ext i; rfl, map_smul' := fun _ _ => by ext i; rfl } : ℝ^(m + 1) →ₗ[ℝ] ℝ^m) : ℝ^(m + 1) →L[ℝ] ℝ^m)) x) := by
  have hL1 := laplacian_eq_iteratedFDeriv_orthonormalBasis (u ∘ ((LinearMap.toContinuousLinearMap ({ toFun := fun x => WithLp.toLp 2 (fun i : Fin m => x i.castSucc), map_add' := fun _ _ => by ext i; rfl, map_smul' := fun _ _ => by ext i; rfl } : ℝ^(m + 1) →ₗ[ℝ] ℝ^m) : ℝ^(m + 1) →L[ℝ] ℝ^m)))
    (EuclideanSpace.basisFun (Fin (m + 1)) ℝ)
  have hL2 := laplacian_eq_iteratedFDeriv_orthonormalBasis u
    (EuclideanSpace.basisFun (Fin m) ℝ)
  rw [congrFun hL1 x, congrFun hL2 (((LinearMap.toContinuousLinearMap ({ toFun := fun x => WithLp.toLp 2 (fun i : Fin m => x i.castSucc), map_add' := fun _ _ => by ext i; rfl, map_smul' := fun _ _ => by ext i; rfl } : ℝ^(m + 1) →ₗ[ℝ] ℝ^m) : ℝ^(m + 1) →L[ℝ] ℝ^m)) x)]
  have hcomp : ∀ w : Fin 2 → ℝ^(m + 1),
      iteratedFDeriv ℝ 2 (u ∘ ((LinearMap.toContinuousLinearMap ({ toFun := fun x => WithLp.toLp 2 (fun i : Fin m => x i.castSucc), map_add' := fun _ _ => by ext i; rfl, map_smul' := fun _ _ => by ext i; rfl } : ℝ^(m + 1) →ₗ[ℝ] ℝ^m) : ℝ^(m + 1) →L[ℝ] ℝ^m))) x w =
        iteratedFDeriv ℝ 2 u (((LinearMap.toContinuousLinearMap ({ toFun := fun x => WithLp.toLp 2 (fun i : Fin m => x i.castSucc), map_add' := fun _ _ => by ext i; rfl, map_smul' := fun _ _ => by ext i; rfl } : ℝ^(m + 1) →ₗ[ℝ] ℝ^m) : ℝ^(m + 1) →L[ℝ] ℝ^m)) x) (((LinearMap.toContinuousLinearMap ({ toFun := fun x => WithLp.toLp 2 (fun i : Fin m => x i.castSucc), map_add' := fun _ _ => by ext i; rfl, map_smul' := fun _ _ => by ext i; rfl } : ℝ^(m + 1) →ₗ[ℝ] ℝ^m) : ℝ^(m + 1) →L[ℝ] ℝ^m)) ∘ w) := by
    intro w
    have h := (((LinearMap.toContinuousLinearMap ({ toFun := fun x => WithLp.toLp 2 (fun i : Fin m => x i.castSucc), map_add' := fun _ _ => by ext i; rfl, map_smul' := fun _ _ => by ext i; rfl } : ℝ^(m + 1) →ₗ[ℝ] ℝ^m) : ℝ^(m + 1) →L[ℝ] ℝ^m))).iteratedFDeriv_comp_right (i := 2) hu x (by norm_num)
    simpa [ContinuousMultilinearMap.compContinuousLinearMap_apply, Function.comp_def] using
      congrFun (congrArg DFunLike.coe h) w
  simp_rw [hcomp]
  rw [Fin.sum_univ_castSucc]
  have hlast : iteratedFDeriv ℝ 2 u (((LinearMap.toContinuousLinearMap ({ toFun := fun x => WithLp.toLp 2 (fun i : Fin m => x i.castSucc), map_add' := fun _ _ => by ext i; rfl, map_smul' := fun _ _ => by ext i; rfl } : ℝ^(m + 1) →ₗ[ℝ] ℝ^m) : ℝ^(m + 1) →L[ℝ] ℝ^m)) x)
      (((LinearMap.toContinuousLinearMap ({ toFun := fun x => WithLp.toLp 2 (fun i : Fin m => x i.castSucc), map_add' := fun _ _ => by ext i; rfl, map_smul' := fun _ _ => by ext i; rfl } : ℝ^(m + 1) →ₗ[ℝ] ℝ^m) : ℝ^(m + 1) →L[ℝ] ℝ^m)) ∘ ![EuclideanSpace.basisFun (Fin (m + 1)) ℝ (Fin.last m),
        EuclideanSpace.basisFun (Fin (m + 1)) ℝ (Fin.last m)]) = 0 := by
    refine ContinuousMultilinearMap.map_coord_zero _ (0 : Fin 2) ?_
    simp [EuclideanSpace.basisFun_apply, proj_single_last]
    try rfl
  rw [hlast, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  ext k
  fin_cases k <;> simp [EuclideanSpace.basisFun_apply, proj_single_castSucc]

/-- Cylindrical dimension descent by one: `DeGiorgi_conclusion (m + 1)` implies
`DeGiorgi_conclusion m` for every `m ≥ 1`. -/
lemma deGiorgi_of_succ {m : ℕ} [NeZero m] (hsucc : DeGiorgi.DeGiorgi_conclusion (m + 1)) :
    DeGiorgi.DeGiorgi_conclusion m := by
  intro u ⟨hu_sol, hu_pos⟩
  let π := ((LinearMap.toContinuousLinearMap ({ toFun := fun x => WithLp.toLp 2 (fun i : Fin m => x i.castSucc), map_add' := fun _ _ => by ext i; rfl, map_smul' := fun _ _ => by ext i; rfl } : ℝ^(m + 1) →ₗ[ℝ] ℝ^m) : ℝ^(m + 1) →L[ℝ] ℝ^m))
  let ι := ((LinearMap.toContinuousLinearMap ({ toFun := fun y => WithLp.toLp 2 (Fin.snoc (fun i : Fin m => y i) (0 : ℝ)), map_add' := fun _ _ => by ext j; refine Fin.lastCases ?_ (fun i => ?_) j <;> simp [Fin.snoc_last, Fin.snoc_castSucc], map_smul' := fun _ _ => by ext j; refine Fin.lastCases ?_ (fun i => ?_) j <;> simp [Fin.snoc_last, Fin.snoc_castSucc] } : ℝ^m →ₗ[ℝ] ℝ^(m + 1)) : ℝ^m →L[ℝ] ℝ^(m + 1)))
  let v : ℝ^(m + 1) → ℝ := u ∘ π
  have hv_sol : DeGiorgi.IsBoundedSolution v := by
    refine ⟨hu_sol.regular.comp π.contDiff, ?_, ?_⟩
    · obtain ⟨C, hC⟩ := hu_sol.bounded
      exact ⟨C, fun x => hC (π x)⟩
    · intro x
      dsimp only [v]
      rw [laplacian_comp_proj hu_sol.regular x]
      exact hu_sol.solution (π x)
  have hv_pos : DeGiorgi.HasPositiveDeriv v := by
    intro x
    have hud : DifferentiableAt ℝ u (π x) :=
      (hu_sol.regular.differentiable (by norm_num)) (π x)
    have hvd : DifferentiableAt ℝ v x := hud.comp x π.differentiableAt
    rw [hvd.lineDeriv_eq_fderiv]
    have hfd : fderiv ℝ v x = (fderiv ℝ u (π x)).comp π := by
      have := HasFDerivAt.comp x hud.hasFDerivAt π.hasFDerivAt
      exact this.fderiv
    rw [hfd, ContinuousLinearMap.comp_apply, proj_single_zero m,
      ← hud.lineDeriv_eq_fderiv]
    exact hu_pos (π x)
  have hv_hyp : DeGiorgi.HasHyperplaneLevelSets v := hsucc v ⟨hv_sol, hv_pos⟩
  intro y hy
  obtain ⟨x₀, rfl⟩ := Set.mem_range.mp hy
  have hy_v : u x₀ ∈ Set.range v := ⟨ι x₀, by simp [v, π, ι, proj_emb]⟩
  obtain ⟨S, hS_eq, hS_dim⟩ := hv_hyp (u x₀) hy_v
  let T : AffineSubspace ℝ (ℝ^m) := S.comap ι.toLinearMap.toAffineMap
  have hT_mem : ∀ z : ℝ^m, z ∈ T ↔ ι z ∈ S := fun _ => Iff.rfl
  have hT_set : u ⁻¹' {u x₀} = (T : Set (ℝ^m)) := by
    ext z
    change u z = u x₀ ↔ z ∈ T
    rw [hT_mem]
    change u z = u x₀ ↔ ι z ∈ (S : Set (ℝ^(m + 1)))
    rw [← hS_eq]
    simp [v, π, ι, proj_emb]
  refine ⟨T, hT_set, ?_⟩
  have hx₀T : x₀ ∈ T := by
    change x₀ ∈ (T : Set (ℝ^m))
    rw [← hT_set]
    rfl
  have hx₀S : ι x₀ ∈ S := (hT_mem x₀).mp hx₀T
  have hT_dir : T.direction = S.direction.comap ι.toLinearMap := by
    ext w
    rw [Submodule.mem_comap, ← AffineSubspace.vadd_mem_iff_mem_direction w hx₀T,
      ← AffineSubspace.vadd_mem_iff_mem_direction (ι.toLinearMap w) hx₀S, hT_mem]
    simp [vadd_eq_add, map_add]
  have hι_inj : Function.Injective ι.toLinearMap := by
    intro a b h
    have := congrArg π h
    simpa [π, ι, proj_emb] using this
  let elast : ℝ^(m + 1) := EuclideanSpace.single (Fin.last m) (1 : ℝ)
  have hx₀_shift : elast +ᵥ ι x₀ ∈ S := by
    change elast +ᵥ ι x₀ ∈ (S : Set (ℝ^(m + 1)))
    rw [← hS_eq]
    simp [v, π, ι, elast, vadd_eq_add, map_add, proj_single_last, proj_emb]
  have helast_S : elast ∈ S.direction := by
    have := AffineSubspace.vsub_mem_direction hx₀_shift hx₀S
    simpa [vadd_vsub] using this
  have helast_not_range : elast ∉ LinearMap.range ι.toLinearMap := by
    rintro ⟨a, ha⟩
    have hcoord := congrArg (fun z : ℝ^(m + 1) => z (Fin.last m)) ha
    simp [ι, elast, Fin.snoc_last] at hcoord
  have hrange_dim : Module.finrank ℝ ↥(LinearMap.range ι.toLinearMap) = m := by
    rw [LinearMap.finrank_range_of_inj hι_inj, finrank_euclideanSpace_fin]
  have hlt : LinearMap.range ι.toLinearMap < S.direction ⊔ LinearMap.range ι.toLinearMap := by
    refine lt_of_le_of_ne le_sup_right ?_
    intro heq
    have : elast ∈ LinearMap.range ι.toLinearMap := by
      rw [heq]; exact Submodule.mem_sup_left helast_S
    exact helast_not_range this
  have hsup_gt : m < Module.finrank ℝ ↥(S.direction ⊔ LinearMap.range ι.toLinearMap) := by
    have h := Submodule.finrank_lt_finrank_of_lt hlt
    omega
  have hsup_le : Module.finrank ℝ ↥(S.direction ⊔ LinearMap.range ι.toLinearMap) ≤ m + 1 := by
    have := Submodule.finrank_le (S.direction ⊔ LinearMap.range ι.toLinearMap)
    rwa [finrank_euclideanSpace_fin] at this
  have hsup_eq : Module.finrank ℝ ↥(S.direction ⊔ LinearMap.range ι.toLinearMap) = m + 1 := by omega
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq S.direction (LinearMap.range ι.toLinearMap)
  have hinf_dim : Module.finrank ℝ ↥(S.direction ⊓ LinearMap.range ι.toLinearMap) = m - 1 := by
    simp only [Nat.add_sub_cancel] at hS_dim
    omega
  have hemb_proj_of_range : ∀ z ∈ LinearMap.range ι.toLinearMap, ι (π z) = z := by
    rintro z ⟨a, rfl⟩
    change ι (π (ι a)) = ι a
    rw [proj_emb]
  let e : ↥(S.direction.comap ι.toLinearMap) ≃ₗ[ℝ]
      ↥(S.direction ⊓ LinearMap.range ι.toLinearMap) :=
    { toFun := fun w => ⟨ι w.1, w.2, w.1, rfl⟩
      invFun := fun z => ⟨π z.1, by
        show ι (π z.1) ∈ S.direction
        rw [hemb_proj_of_range z.1 z.2.2]
        exact z.2.1⟩
      map_add' := fun _ _ => by ext; simp [map_add]
      map_smul' := fun _ _ => by ext; simp [map_smul]
      left_inv := fun w => Subtype.ext (proj_emb m w.1)
      right_inv := fun z => by
        apply Subtype.ext
        exact hemb_proj_of_range z.1 z.2.2 }
  have hcomap_dim : Module.finrank ℝ ↥(S.direction.comap ι.toLinearMap) =
      Module.finrank ℝ ↥(S.direction ⊓ LinearMap.range ι.toLinearMap) :=
    e.finrank_eq
  rw [hT_dir, hcomap_dim, hinf_dim]

/-- Cylindrical dimension descent by `k` steps. -/
lemma deGiorgi_add {m : ℕ} [NeZero m] (k : ℕ) :
    ∀ [NeZero (m + k)], DeGiorgi.DeGiorgi_conclusion (m + k) → DeGiorgi.DeGiorgi_conclusion m := by
  induction k with
  | zero =>
    intro _ hn
    simpa using hn
  | succ k ih =>
    intro _ hn
    have : NeZero (m + k) := ⟨Nat.ne_of_gt (Nat.add_pos_left (NeZero.pos m) k)⟩
    exact ih (deGiorgi_of_succ (by simpa [Nat.add_assoc] using hn))

/-- Cylindrical dimension descent for arbitrary `1 ≤ m ≤ n`. -/
lemma deGiorgi_of_le {m n : ℕ} [NeZero m] [NeZero n] (h : m ≤ n)
    (hn : DeGiorgi.DeGiorgi_conclusion n) : DeGiorgi.DeGiorgi_conclusion m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  exact deGiorgi_add k hn

end DimensionDescent

/-- Open core in dimension 8 (one-sided, at plus infinity only): along every line in the first
coordinate direction, a bounded solution with positive first partial derivative takes values
arbitrarily close to `1`. -/
def H1 : Prop :=
  ∀ u : EuclideanSpace ℝ (Fin 8) → ℝ, DeGiorgi.IsBoundedSolution u → DeGiorgi.HasPositiveDeriv u →
    ∀ (x : EuclideanSpace ℝ (Fin 8)) (c : ℝ), c < 1 →
      ∃ t : ℝ, c < u (x + t • EuclideanSpace.single 0 1)

/-- Savin's theorem in dimension 8 (Annals of Math. 169, 2009) in one-dimensional symmetry form:
a bounded solution with positive first partial derivative tending to `1` and `-1` as the first
coordinate tends to plus and minus infinity has constant derivative quotients. -/
def H2 : Prop :=
  ∀ u : EuclideanSpace ℝ (Fin 8) → ℝ, DeGiorgi.IsBoundedSolution u → DeGiorgi.HasPositiveDeriv u →
    (∀ x : EuclideanSpace ℝ (Fin 8),
      Tendsto (fun t : ℝ => u (x + t • EuclideanSpace.single 0 1)) atTop (𝓝 1) ∧
      Tendsto (fun t : ℝ => u (x + t • EuclideanSpace.single 0 1)) atBot (𝓝 (-1))) →
    ∃ c : Fin 8 → ℝ, ∀ (x : EuclideanSpace ℝ (Fin 8)) (i : Fin 8),
      fderiv ℝ u x (EuclideanSpace.single i 1) = c i * fderiv ℝ u x (EuclideanSpace.single 0 1)

theorem main : H1 → H2 → type_of% @DeGiorgi.DeGiorgi_le_eight := by
  intro h1 h2 n _ hn
  refine deGiorgi_of_le hn ?_
  have htop : ∀ v : ℝ^8 → ℝ, DeGiorgi.IsBoundedSolution v → DeGiorgi.HasPositiveDeriv v →
      ∀ x : ℝ^8, Tendsto (fun t : ℝ => v (x + t • EuclideanSpace.single (0 : Fin 8) (1 : ℝ)))
        atTop (𝓝 1) := by
    intro v hv hp x
    have hsup : (⨆ t : ℝ, v (x + t • EuclideanSpace.single (0 : Fin 8) (1 : ℝ))) = 1 := by
      refine le_antisymm (ciSup_line_le_one hv x) (le_of_forall_lt fun c hc => ?_)
      obtain ⟨t, ht⟩ := h1 v hv hp x c hc
      exact ht.trans_le (le_ciSup (bddAbove_line hv x) t)
    have h := tendsto_line_atTop hv hp x
    rwa [hsup] at h
  intro u ⟨hu, hp⟩
  have hbot : ∀ x : ℝ^8, Tendsto (fun t : ℝ => u (x + t • EuclideanSpace.single (0 : Fin 8) (1 : ℝ)))
      atBot (𝓝 (-1)) := by
    intro x
    have h := htop _ (reflect_solution hu) (reflect_pos hu hp) (-x)
    have h2 := h.neg.comp tendsto_neg_atBot_atTop
    refine h2.congr fun t => ?_
    simp only [Function.comp_apply, Pi.neg_apply, negCLM_apply, neg_neg]
    congr 1
    module
  obtain ⟨c, hc⟩ := h2 u hu hp (fun x => ⟨htop u hu hp x, hbot x⟩)
  have hud : Differentiable ℝ u := hu.regular.differentiable (by norm_num)
  have hv : ∀ x, 0 < fderiv ℝ u x (EuclideanSpace.single (0 : Fin 8) (1 : ℝ)) := by
    intro x
    simpa only [(hud x).lineDeriv_eq_fderiv] using hp x
  exact hyperplanes_of_constant_quotient u hud hv c hc

end OMA.R_DeGiorgi_DeGiorgi_le_eight_R1
