import OMAStatements.S_mo_506637

/-!
# Sharp linear order for weighted second derivatives on the three-dimensional ball

Source: https://mathoverflow.net/questions/506637
Credit: @i-kacba

Great-circle restrictions control the tangential derivatives. Harmonicity
then controls radial flux on the last interval of length 1/n. A polynomial
maximum principle converts the boundary gradient estimate into the weighted
Hessian bound. Real and imaginary parts of complex monomials attain the
matching order for each coordinate pair.
-/

section

/-! Bernstein-type bounds for a multivariate polynomial restricted to a parametrized ellipse. -/

open Complex Filter Set Asymptotics Bornology
open scoped Topology

namespace Mo506637

private theorem norm_le_exp_mul_im_of_nonneg {F : ℂ → ℂ} {a K M : ℝ}
    (hF : Differentiable ℂ F)
    (hgrowth : ∀ z : ℂ, ‖F z‖ ≤ K * Real.exp (a * |z.im|))
    (hreal : ∀ t : ℝ, ‖F t‖ ≤ M) {z : ℂ} (hz : 0 ≤ z.im) :
    ‖F z‖ ≤ M * Real.exp (a * z.im) := by
  let G (w : ℂ) := Complex.exp (-(a : ℂ) * w) * F (w * I)
  have hG : Differentiable ℂ G :=
    (differentiable_id.const_mul (-(a : ℂ))).cexp.mul
      (hF.comp (differentiable_id.mul_const I))
  have hnorm (w : ℂ) : ‖G w‖ = Real.exp (-(a * w.re)) * ‖F (w * I)‖ := by
    simp [G, Complex.norm_exp]
  have hbound (w : ℂ) (hw : 0 ≤ w.re) : ‖G w‖ ≤ K := by
    rw [hnorm]
    calc
      _ ≤ Real.exp (-(a * w.re)) * (K * Real.exp (a * w.re)) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        simpa only [Complex.mul_I_im, abs_of_nonneg hw] using hgrowth (w * I)
      _ = K := by rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hre : IsBoundedUnder (· ≤ ·) atTop (fun x : ℝ => ‖G x‖) := by
    refine ⟨K, ?_⟩
    change ∀ᶠ x : ℝ in atTop, ‖G x‖ ≤ K
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    exact hbound x (by simpa using hx)
  have hbig : ∃ c < (2 : ℝ), ∃ B : ℝ,
      G =O[cobounded ℂ ⊓ 𝓟 {w : ℂ | 0 < w.re}]
        (fun w : ℂ => Real.exp (B * ‖w‖ ^ c)) := by
    refine ⟨0, by norm_num, 0, IsBigO.of_bound K ?_⟩
    refine eventually_inf_principal.2 (Eventually.of_forall fun w hw => ?_)
    simpa using hbound w (le_of_lt hw)
  have him (t : ℝ) : ‖G ((t : ℂ) * I)‖ ≤ M := by
    have heq : ((t : ℂ) * I) * I = ((-t : ℝ) : ℂ) := by
      rw [mul_assoc, I_mul_I]
      simp
    simpa [hnorm, heq] using hreal (-t)
  have harg : (-z * I) * I = z := by rw [mul_assoc, I_mul_I]; simp
  have hGz := PhragmenLindelof.right_half_plane_of_bounded_on_real
    hG.diffContOnCl hbig hre him (z := -z * I) (by simpa using hz)
  rw [hnorm, harg] at hGz
  simp only [mul_I_re, neg_im, neg_neg] at hGz
  calc
    ‖F z‖ = (Real.exp (-(a * z.im)) * ‖F z‖) * Real.exp (a * z.im) := by
      rw [mul_comm (Real.exp (-(a * z.im))), mul_assoc, ← Real.exp_add,
        neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ M * Real.exp (a * z.im) := mul_le_mul_of_nonneg_right hGz (Real.exp_pos _).le

/-- An entire function of vertical exponential growth bounded by `M` on the real axis has
the same growth bound with prefactor `M`. -/
theorem norm_le_exp_mul_abs_im_of_real {F : ℂ → ℂ} {a K M : ℝ}
    (hF : Differentiable ℂ F)
    (hgrowth : ∀ z : ℂ, ‖F z‖ ≤ K * Real.exp (a * |z.im|))
    (hreal : ∀ t : ℝ, ‖F t‖ ≤ M) (z : ℂ) :
    ‖F z‖ ≤ M * Real.exp (a * |z.im|) := by
  by_cases hz : 0 ≤ z.im
  · simpa only [abs_of_nonneg hz] using
      norm_le_exp_mul_im_of_nonneg hF hgrowth hreal hz
  · have h := norm_le_exp_mul_im_of_nonneg
      (F := fun w : ℂ => F (-w)) (z := -z)
      (hF.comp differentiable_neg)
      (fun w => by simpa only [neg_im, abs_neg] using hgrowth (-w))
      (fun t => by simpa only [ofReal_neg] using hreal (-t))
      (by simpa using le_of_lt (not_le.mp hz))
    simpa only [neg_neg, neg_im, abs_of_neg (not_le.mp hz)] using h

private theorem norm_exp_mul_I_le (z : ℂ) :
    ‖Complex.exp (z * I)‖ ≤ Real.exp |z.im| := by
  rw [Complex.norm_exp, Complex.mul_I_re]
  exact Real.exp_le_exp.mpr (neg_le_abs _)

private theorem norm_cos_le (z : ℂ) : ‖Complex.cos z‖ ≤ Real.exp |z.im| := by
  have hp := norm_exp_mul_I_le z
  have hn : ‖Complex.exp (-z * I)‖ ≤ Real.exp |z.im| := by
    simpa only [Complex.neg_im, abs_neg] using norm_exp_mul_I_le (-z)
  have h := norm_add_le (Complex.exp (z * I)) (Complex.exp (-z * I))
  rw [← Complex.two_cos, norm_mul, Complex.norm_ofNat] at h
  linarith

private theorem norm_sin_le (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  have hp := norm_exp_mul_I_le z
  have hn : ‖Complex.exp (-z * I)‖ ≤ Real.exp |z.im| := by
    simpa only [Complex.neg_im, abs_neg] using norm_exp_mul_I_le (-z)
  have h := norm_sub_le (Complex.exp (-z * I)) (Complex.exp (z * I))
  have heq := congrArg norm (Complex.two_sin (x := z))
  rw [norm_mul, Complex.norm_ofNat, norm_mul, Complex.norm_I, mul_one] at heq
  linarith

/-- Evaluate a real multivariate polynomial along a parametrized ellipse. -/
noncomputable def trigRestriction {ι : Type*} (P : MvPolynomial ι ℝ) (A B : ι → ℝ) :
    ℝ → ℝ := fun t => MvPolynomial.eval (fun i => A i * Real.cos t + B i * Real.sin t) P

private noncomputable def trigExtension {ι : Type*} (P : MvPolynomial ι ℝ) (A B : ι → ℝ)
    (z : ℂ) : ℂ :=
  MvPolynomial.aeval (fun i => (A i : ℂ) * Complex.cos z + (B i : ℂ) * Complex.sin z) P

private theorem trigExtension_analyticAt {ι : Type*} (P : MvPolynomial ι ℝ) (A B : ι → ℝ)
    (z : ℂ) : AnalyticAt ℂ (trigExtension P A B) z := by
  refine AnalyticAt.aeval_mvPolynomial (f := fun z i =>
    (A i : ℂ) * Complex.cos z + (B i : ℂ) * Complex.sin z) (fun i => ?_) P
  exact (analyticAt_const.mul Complex.analyticAt_cos).add
    (analyticAt_const.mul Complex.analyticAt_sin)

private theorem trigExtension_ofReal {ι : Type*} (P : MvPolynomial ι ℝ) (A B : ι → ℝ)
    (t : ℝ) : trigExtension P A B t = (trigRestriction P A B t : ℂ) := by
  have heq :
      (fun i => (A i : ℂ) * Complex.cos (t : ℂ) + (B i : ℂ) * Complex.sin (t : ℂ)) =
        Complex.ofRealHom ∘ (fun i => A i * Real.cos t + B i * Real.sin t) := by
    funext i
    simp [Function.comp_apply]
  rw [trigExtension, trigRestriction, MvPolynomial.aeval_def, heq]
  change P.eval₂ Complex.ofRealHom _ = Complex.ofRealHom (MvPolynomial.eval _ P)
  rw [MvPolynomial.map_eval, MvPolynomial.eval₂_eq_eval_map]

private theorem trigExtension_growth {ι : Type*} (P : MvPolynomial ι ℝ) (A B : ι → ℝ)
    {n : ℕ} (hn : P.totalDegree ≤ n) :
    ∃ K : ℝ, ∀ z : ℂ, ‖trigExtension P A B z‖ ≤ K * Real.exp ((n : ℝ) * |z.im|) := by
  classical
  let W (i : ι) : ℝ := |A i| + |B i|
  let weight (d : ι →₀ ℕ) : ℝ := |P.coeff d| * ∏ i ∈ d.support, W i ^ d i
  refine ⟨∑ d ∈ P.support, weight d, fun z => ?_⟩
  let X (i : ι) : ℂ := (A i : ℂ) * Complex.cos z + (B i : ℂ) * Complex.sin z
  have hX (i : ι) : ‖X i‖ ≤ W i * Real.exp |z.im| := by
    calc
      _ ≤ |A i| * ‖Complex.cos z‖ + |B i| * ‖Complex.sin z‖ := by
        simpa only [X, norm_mul, Complex.norm_real, Real.norm_eq_abs] using
          norm_add_le ((A i : ℂ) * Complex.cos z) ((B i : ℂ) * Complex.sin z)
      _ ≤ |A i| * Real.exp |z.im| + |B i| * Real.exp |z.im| :=
        add_le_add (mul_le_mul_of_nonneg_left (norm_cos_le z) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (norm_sin_le z) (abs_nonneg _))
      _ = _ := (add_mul _ _ _).symm
  rw [trigExtension, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  have hd' : d.support.sum d ≤ n := (MvPolynomial.le_totalDegree hd).trans hn
  have hexp : (Real.exp |z.im|) ^ d.support.sum d ≤ Real.exp ((n : ℝ) * |z.im|) := by
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hd') (abs_nonneg _))
  change ‖(↑(P.coeff d) : ℂ) * ∏ i ∈ d.support, X i ^ d i‖ ≤ _
  simp only [norm_mul, norm_prod, norm_pow, norm_real,
    Real.norm_eq_abs]
  calc
    _ ≤ |P.coeff d| * ∏ i ∈ d.support, (W i * Real.exp |z.im|) ^ d i := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact Finset.prod_le_prod (fun _ _ => by positivity)
        (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hX i) _)
    _ = weight d * (Real.exp |z.im|) ^ d.support.sum d := by
      simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, weight, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left hexp (by dsimp [weight, W]; positivity)

private theorem analyticAt_iteratedDeriv {F : ℂ → ℂ}
    (hF : ∀ z, AnalyticAt ℂ F z) (k : ℕ) (z : ℂ) :
    AnalyticAt ℂ (iteratedDeriv k F) z := by
  induction k with
  | zero => simpa using hF z
  | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv

private theorem iteratedDeriv_realPart {F : ℂ → ℂ}
    (hF : ∀ z, AnalyticAt ℂ F z) (k : ℕ) :
    iteratedDeriv k (fun t : ℝ => (F t).re) =
      fun t : ℝ => (iteratedDeriv k F t).re := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]
    funext t
    exact ((analyticAt_iteratedDeriv hF k _).differentiableAt.hasDerivAt.real_of_complex).deriv

/-- Derivative estimates on the real axis for an entire function of vertical exponential type.
The constant in the complex growth hypothesis disappears from the bound. -/
theorem abs_iteratedDeriv_realPart_le {F : ℂ → ℂ} {a K M : ℝ}
    (hF : Differentiable ℂ F) (ha : 0 < a)
    (hgrowth : ∀ z : ℂ, ‖F z‖ ≤ K * Real.exp (a * |z.im|))
    (hreal : ∀ t : ℝ, ‖F t‖ ≤ M) (k : ℕ) (t : ℝ) :
    |iteratedDeriv k (fun x : ℝ => (F x).re) t| ≤ k.factorial * (Real.exp 1 * M) * a ^ k := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hreal 0)
  have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
    (c := (t : ℂ)) (C := Real.exp 1 * M) k (inv_pos.mpr ha) hF.diffContOnCl
    (fun z hz => by
      have him : |z.im| ≤ a⁻¹ := by
        have hdist := Metric.mem_sphere.mp hz
        rw [dist_eq_norm] at hdist
        simpa only [sub_im, ofReal_im, sub_zero] using
          (abs_im_le_norm (z - (t : ℂ))).trans_eq hdist
      have haz : a * |z.im| ≤ 1 := by
        calc
          _ ≤ a * a⁻¹ := mul_le_mul_of_nonneg_left him ha.le
          _ = 1 := mul_inv_cancel₀ ha.ne'
      calc
        _ ≤ M * Real.exp (a * |z.im|) :=
          norm_le_exp_mul_abs_im_of_real hF hgrowth hreal z
        _ ≤ M * Real.exp 1 :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr haz) hM
        _ = Real.exp 1 * M := mul_comm _ _)
  rw [iteratedDeriv_realPart hF.analyticAt]
  simpa only [inv_pow, div_inv_eq_mul] using
    (abs_re_le_norm (iteratedDeriv k F t)).trans hcauchy

/-- A polynomial restricted to a parametrized ellipse is real analytic. -/
theorem analyticAt_trigRestriction {ι : Type*} (P : MvPolynomial ι ℝ) (A B : ι → ℝ)
    (t : ℝ) : AnalyticAt ℝ (trigRestriction P A B) t := by
  refine AnalyticAt.aeval_mvPolynomial (f := fun t i =>
    A i * Real.cos t + B i * Real.sin t) (fun i => ?_) P
  exact (analyticAt_const.mul Real.analyticAt_cos).add
    (analyticAt_const.mul Real.analyticAt_sin)

/-- The restriction of a degree-at-most-`n` polynomial along a parametrized ellipse
has its `k`-th derivative bounded by
`k! * exp 1 * M * n^k` for every positive derivative order, if its absolute value is at most
`M` for all real parameters. This also applies when `n = 0`. -/
theorem abs_iteratedDeriv_trigRestriction_le {ι : Type*} (P : MvPolynomial ι ℝ) (A B : ι → ℝ)
    {n : ℕ} (hn : P.totalDegree ≤ n) {M : ℝ}
    (hM : ∀ t, |trigRestriction P A B t| ≤ M) {k : ℕ} (hk : 0 < k) (t : ℝ) :
    |iteratedDeriv k (trigRestriction P A B) t| ≤ k.factorial * (Real.exp 1 * M) * (n : ℝ) ^ k := by
  rcases n.eq_zero_or_pos with rfl | hnpos
  · have hdegree : P.totalDegree = 0 := Nat.eq_zero_of_le_zero hn
    have hconst : trigRestriction P A B = fun _ => P.coeff 0 := by
      funext x
      have hp := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdegree
      rw [trigRestriction]
      conv_lhs => rw [hp, MvPolynomial.eval_C]
    simp [hconst, iteratedDeriv_const, hk.ne']
  · obtain ⟨K, hK⟩ := trigExtension_growth P A B hn
    have heq : (fun x : ℝ => (trigExtension P A B x).re) = trigRestriction P A B := by
      funext x
      simp [trigExtension_ofReal]
    rw [← heq]
    apply abs_iteratedDeriv_realPart_le
      (fun z => (trigExtension_analyticAt P A B z).differentiableAt)
      (by exact_mod_cast hnpos) hK
    intro x
    simpa [trigExtension_ofReal] using hM x

/-- Uniform first- and second-derivative bounds for a polynomial along a parametrized ellipse.
The assumptions are imposed on the real restriction, and the constants are independent of the
number of variables, the parametrization, and the polynomial. -/
theorem bernstein_trigRestriction {ι : Type*} (P : MvPolynomial ι ℝ) (A B : ι → ℝ)
    {n : ℕ} (hn : P.totalDegree ≤ n) {M : ℝ}
    (hM : ∀ t, |trigRestriction P A B t| ≤ M) (t : ℝ) :
    |deriv (trigRestriction P A B) t| ≤ Real.exp 1 * M * n ∧
    |deriv (deriv (trigRestriction P A B)) t| ≤ 2 * (Real.exp 1 * M) * (n : ℝ) ^ 2 := by
  constructor
  · simpa [iteratedDeriv_one] using
      abs_iteratedDeriv_trigRestriction_le P A B hn hM (k := 1) (by decide) t
  · simpa [show (2 : ℕ) = 1 + 1 by decide, iteratedDeriv_succ, iteratedDeriv_one,
      Nat.factorial] using
      abs_iteratedDeriv_trigRestriction_le P A B hn hM (k := 2) (by decide) t

end Mo506637

end

section

/-! Orthonormal frame identities for the three-dimensional upper bound. -/

open scoped BigOperators RealInnerProductSpace

namespace Mo506637Frame

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- Extend a unit vector to an orthonormal basis with the vector at index zero. -/
theorem exists_orthonormalBasis_zero (θ : E) (hθ : ‖θ‖ = 1) :
    ∃ B : OrthonormalBasis (Fin 3) ℝ E, B 0 = θ := by
  let s : Set (Fin 3) := {0}
  have : Subsingleton s := (Set.subsingleton_coe s).mpr Set.subsingleton_singleton
  have hs : Orthonormal ℝ (s.domRestrict (fun _ => θ)) :=
    orthonormal_subsingleton_iff.mpr fun _ => hθ
  obtain ⟨B, hB⟩ := hs.exists_orthonormalBasis_extension_of_card_eq
    (finrank_euclideanSpace (𝕜 := ℝ) (ι := Fin 3))
  exact ⟨B, hB 0 (by simp [s])⟩

private theorem norm_circleVector_eq (B : OrthonormalBasis (Fin 3) ℝ E)
    {k : Fin 3} (hk : k ≠ 0) {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    ‖(WithLp.toLp 2 (fun i => (r * B 0 i) * Real.cos t + (r * B k i) * Real.sin t) : E)‖ = r := by
  have hvec :
      (WithLp.toLp 2 (fun i => (r * B 0 i) * Real.cos t + (r * B k i) * Real.sin t) : E) =
        (r * Real.cos t) • B 0 + (r * Real.sin t) • B k := by
    apply PiLp.ext
    intro i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [hvec, ← sq_eq_sq₀ (norm_nonneg _) hr]
  have hortho : ⟪(r * Real.cos t) • B 0, (r * Real.sin t) • B k⟫ = 0 := by
    rw [real_inner_smul_left, real_inner_smul_right, B.inner_eq_zero (Ne.symm hk)]
    ring
  calc
    _ = ‖(r * Real.cos t) • B 0‖ ^ 2 + ‖(r * Real.sin t) • B k‖ ^ 2 := by
      simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_real hortho
    _ = (r * Real.cos t) ^ 2 + (r * Real.sin t) ^ 2 := by
      simp only [norm_smul, B.norm_eq_one, mul_one, Real.norm_eq_abs, sq_abs]
    _ = r ^ 2 := by
      rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]

/-- The radius-`r` circle through the first and `k`-th basis directions lies in the unit ball. -/
theorem norm_circleVector_le_one (B : OrthonormalBasis (Fin 3) ℝ E)
    {k : Fin 3} (hk : k ≠ 0) {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (t : ℝ) :
    ‖(WithLp.toLp 2 (fun i => (r * B 0 i) * Real.cos t + (r * B k i) * Real.sin t) : E)‖ ≤ 1 :=
  (norm_circleVector_eq B hk hr₀ t).le.trans hr₁

private theorem sum_basis_coords_mul (B : OrthonormalBasis (Fin 3) ℝ E) (i j : Fin 3) :
    ∑ k, B k i * B k j = if i = j then 1 else 0 := by
  simpa [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right, eq_comm] using
    B.sum_inner_mul_inner (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- Summing the quadratic form on an orthonormal basis gives the trace of its matrix. -/
theorem sum_basis_quadratic_eq_trace (B : OrthonormalBasis (Fin 3) ℝ E)
    (H : Fin 3 → Fin 3 → ℝ) :
    ∑ k, ∑ i, ∑ j, B k i * B k j * H i j = ∑ i, H i i := by
  calc
    _ = ∑ i, ∑ j, ∑ k, B k i * B k j * H i j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = _ := by
      simp_rw [← Finset.sum_mul, sum_basis_coords_mul, ite_mul, one_mul, zero_mul]
      simp

/-- Each standard coordinate is bounded by the sum of the absolute orthonormal coordinates. -/
theorem abs_coord_le_sum_abs_basis_dot (B : OrthonormalBasis (Fin 3) ℝ E)
    (G : Fin 3 → ℝ) (j : Fin 3) :
    |G j| ≤ ∑ k, |∑ i, B k i * G i| := by
  have hrepr : ∑ k, B k j * (∑ i, B k i * G i) = G j := by
    let x : E := WithLp.toLp 2 G
    have h := B.sum_inner_mul_inner (EuclideanSpace.single j 1) x
    simpa [EuclideanSpace.inner_single_left, PiLp.inner_apply, x, mul_comm] using h
  calc
    |G j| = |∑ k, B k j * (∑ i, B k i * G i)| := by rw [hrepr]
    _ ≤ ∑ k, |B k j * (∑ i, B k i * G i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := Finset.sum_le_sum fun k _ => by
      have hk : |B k j| ≤ 1 := by
        simpa only [Real.norm_eq_abs, B.norm_eq_one] using PiLp.norm_apply_le (B k) j
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) hk

end Mo506637Frame

end

section

/-! Differentiation of a multivariate polynomial along radial and angular paths. -/

namespace Mo506637Polar

open MvPolynomial

noncomputable section

abbrev V := Fin 3 → ℝ
abbrev Poly := MvPolynomial (Fin 3) ℝ

def d1 (P : Poly) (x v : V) : ℝ :=
  ∑ i, v i * MvPolynomial.eval x (MvPolynomial.pderiv i P)

def d2 (P : Poly) (x v w : V) : ℝ :=
  ∑ i, ∑ j, v i * w j * MvPolynomial.eval x (MvPolynomial.pderiv i (MvPolynomial.pderiv j P))

/-- The chain rule for polynomial evaluation along a differentiable coordinate path. -/
theorem hasDerivAt_eval (P : Poly) {γ : ℝ → V} {v : V} {r : ℝ}
    (hγ : ∀ i, HasDerivAt (fun t => γ t i) (v i) r) :
    HasDerivAt (fun t => MvPolynomial.eval (γ t) P) (d1 P (γ r) v) r := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simpa [d1] using hasDerivAt_const r a
  | add p q hp hq =>
      simpa only [d1, map_add, mul_add, Finset.sum_add_distrib] using hp.fun_add hq
  | mul_X p k hp =>
      have hd : d1 (p * X k) (γ r) v =
          d1 p (γ r) v * γ r k + eval (γ r) p * v k := by
        simp only [d1, pderiv_mul, map_add, map_mul, eval_X, mul_add, Finset.sum_add_distrib]
        rw [Finset.sum_mul]
        simp_rw [← mul_assoc]
        congr 1
        simp [pderiv_X, Pi.single_apply, apply_ite, mul_comm]
      rw [hd]
      simpa only [map_mul, eval_X] using hp.fun_mul (hγ k)

private theorem d2_eq_sum_d1 (P : Poly) (x v w : V) :
    d2 P x v w = ∑ j, w j * d1 (pderiv j P) x v := by
  unfold d1 d2
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum, mul_left_comm (w _) (v _), mul_assoc]

private theorem hasDerivAt_d1 (P : Poly) {γ δ : ℝ → V} {v w : V} {r : ℝ}
    (hγ : ∀ i, HasDerivAt (fun t => γ t i) (v i) r)
    (hδ : ∀ i, HasDerivAt (fun t => δ t i) (w i) r) :
    HasDerivAt (fun t => d1 P (γ t) (δ t))
      (d1 P (γ r) w + d2 P (γ r) v (δ r)) r := by
  rw [d2_eq_sum_d1]
  unfold d1
  simp only [← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun j _ => (hδ j).mul (hasDerivAt_eval (pderiv j P) hγ)

theorem hasDerivAt_radial (P : Poly) (u : V) (r : ℝ) :
    HasDerivAt (fun t => MvPolynomial.eval (fun i => t * u i) P)
      (d1 P (fun i => r * u i) u) r :=
  hasDerivAt_eval P fun i => by simpa using (hasDerivAt_id r).mul_const (u i)

theorem hasDerivAt_radialFlow (P : Poly) (u : V) (r : ℝ) :
    HasDerivAt (fun t => t ^ 2 * d1 P (fun i => t * u i) u)
      (2 * r * d1 P (fun i => r * u i) u + r ^ 2 * d2 P (fun i => r * u i) u u) r := by
  have h := hasDerivAt_d1 P (γ := fun t i => t * u i) (δ := fun _ => u)
    (v := u) (w := fun _ => 0) (r := r)
    (fun i => by simpa using (hasDerivAt_id r).mul_const (u i))
    (fun i => hasDerivAt_const r (u i))
  have h' : HasDerivAt (fun t => d1 P (fun i => t * u i) u)
      (d2 P (fun i => r * u i) u u) r := by
    simpa [d1] using h
  simpa using ((hasDerivAt_id r).fun_pow 2).fun_mul h'

private def ellipse (u v : V) (t : ℝ) : V :=
  fun i => u i * Real.cos t + v i * Real.sin t

private theorem ellipse_zero (u v : V) : ellipse u v 0 = u := by
  funext i
  simp [ellipse]

private theorem hasDerivAt_ellipse (u v : V) (t : ℝ) (i : Fin 3) :
    HasDerivAt (fun s => ellipse u v s i) (ellipse v (fun j => -u j) t i) t := by
  have hd : ellipse v (fun j => -u j) t i = u i * (-Real.sin t) + v i * Real.cos t := by
    simp [ellipse, add_comm]
  rw [hd]
  exact ((Real.hasDerivAt_cos t).const_mul (u i)).fun_add
    ((Real.hasDerivAt_sin t).const_mul (v i))

private theorem hasDerivAt_trigRestriction (P : Poly) (u v : V) (t : ℝ) :
    HasDerivAt (Mo506637.trigRestriction P u v)
      (d1 P (ellipse u v t) (ellipse v (fun i => -u i) t)) t :=
  hasDerivAt_eval P (hasDerivAt_ellipse u v t)

theorem deriv_trigRestriction (P : Poly) (u v : V) :
    deriv (Mo506637.trigRestriction P u v) 0 = d1 P u v := by
  simpa only [ellipse_zero] using (hasDerivAt_trigRestriction P u v 0).deriv

private theorem deriv_deriv_trigRestriction (P : Poly) (u v : V) :
    deriv (deriv (Mo506637.trigRestriction P u v)) 0 =
      d1 P u (fun i => -u i) + d2 P u v v := by
  have hfun : deriv (Mo506637.trigRestriction P u v) =
      fun t => d1 P (ellipse u v t) (ellipse v (fun i => -u i) t) := by
    funext t
    exact (hasDerivAt_trigRestriction P u v t).deriv
  rw [hfun]
  simpa only [ellipse_zero] using
    (hasDerivAt_d1 P (hasDerivAt_ellipse u v 0)
      (hasDerivAt_ellipse v (fun i => -u i) 0)).deriv

private theorem d1_scale (P : Poly) (x u : V) (r : ℝ) :
    d1 P x (fun i => r * u i) = r * d1 P x u := by
  simp only [d1, Finset.mul_sum, mul_assoc]

private theorem d2_scale (P : Poly) (x v : V) (r : ℝ) :
    d2 P x (fun i => r * v i) (fun i => r * v i) = r ^ 2 * d2 P x v v := by
  simp only [d2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem deriv_deriv_trigRestriction_scaled (P : Poly) (u v : V) (r : ℝ) :
    deriv (deriv (Mo506637.trigRestriction P (fun i => r * u i) (fun i => r * v i))) 0 =
      r ^ 2 * d2 P (fun i => r * u i) v v - r * d1 P (fun i => r * u i) u := by
  rw [deriv_deriv_trigRestriction]
  have hneg : (fun i => -(r * u i)) = fun i => (-r) * u i := by
    funext i
    exact (neg_mul r (u i)).symm
  rw [hneg, d1_scale, d2_scale]
  ring

end

end Mo506637Polar

end

section

/-!
# Radial derivative bound for the harmonic polynomial argument

On the last interval of length 1/N, the mean value theorem locates a radius
where the derivative of a bounded radial restriction is at most 2N.
Control of the derivative of r²u′ then propagates that estimate to the sphere.
-/

namespace Mo506637Radial

open Set

theorem endpoint_bound (u du flowDerivative : ℝ → ℝ) (N K : ℝ)
    (hN : 1 ≤ N) (hK : 0 ≤ K)
    (hu : ∀ r, HasDerivAt u (du r) r)
    (hflow : ∀ r ∈ Icc (1-1/N) 1, HasDerivAt (fun t : ℝ ↦ t^2 * du t) (flowDerivative r) r)
    (hvalue : ∀ r ∈ Icc (1-1/N) 1, |u r| ≤ 1)
    (hangular : ∀ r ∈ Icc (1-1/N) 1, |flowDerivative r| ≤ K*N^2) :
    |du 1| ≤ (2+K)*N := by
  let a := 1-1/N
  have hNpos : 0 < N := by linarith
  have hlen : 1-a = 1/N := by dsimp [a]; ring
  have hlt : a < 1 := by dsimp [a]; linarith [one_div_pos.mpr hNpos]
  have ha : 0 ≤ a := sub_nonneg.mpr ((div_le_one hNpos).mpr hN)
  obtain ⟨s, hs, hsec⟩ := exists_hasDerivAt_eq_slope u du hlt
    (fun t _ ↦ (hu t).continuousAt.continuousWithinAt) (fun t _ ↦ hu t)
  have hu1 := hvalue 1 (right_mem_Icc.mpr hlt.le)
  have hua := hvalue a (left_mem_Icc.mpr hlt.le)
  have hgap : |u 1 - u a| ≤ 2 := (abs_sub (u 1) (u a)).trans (by linarith)
  have hds : |du s| ≤ 2*N := by
    rw [hsec, hlen, div_div_eq_mul_div, div_one, abs_mul, abs_of_pos hNpos]
    exact mul_le_mul_of_nonneg_right hgap hNpos.le
  have hss : s^2 ≤ 1 := by
    nlinarith [sq_nonneg (1-s), mul_nonneg (sub_nonneg.mpr hs.2.le) (show 0 ≤ 1+s by linarith [hs.1])]
  have hlast := norm_image_sub_le_of_norm_deriv_le_segment'
    (a := s) (b := 1) (f := fun r : ℝ ↦ r^2 * du r)
    (fun t ht ↦ (hflow t ⟨hs.1.le.trans ht.1, ht.2⟩).hasDerivWithinAt)
    (C := K*N^2) (fun t ht ↦ by
      simpa only [Real.norm_eq_abs] using hangular t ⟨hs.1.le.trans ht.1, ht.2.le⟩)
    1 (right_mem_Icc.mpr hs.2.le)
  simp only [one_pow, one_mul, Real.norm_eq_abs] at hlast
  have hlen' : 1-s ≤ 1/N := by linarith [hs.1]
  have hstep : K*N^2*(1-s) ≤ K*N :=
    calc
      _ ≤ K*N^2*(1/N) := mul_le_mul_of_nonneg_left hlen' (by positivity)
      _ = _ := by field_simp
  have hbefore : |s^2 * du s| ≤ 2*N := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg s)]
    exact (mul_le_of_le_one_left (abs_nonneg _) hss).trans hds
  have hadd := abs_add_le (du 1 - s^2 * du s) (s^2 * du s)
  rw [sub_add_cancel] at hadd
  linarith

end Mo506637Radial

end

section

open Filter Metric MvPolynomial Set
open scoped Topology

/-!
The weighted derivative estimate follows from the polynomial maximum principle applied to
the sum of the squared weighted derivative and twelve times the squared original polynomial.
Completing squares makes its Laplacian nonnegative on the unit ball.
-/

namespace Mo506637Interior

noncomputable section

abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev P := MvPolynomial (Fin 3) ℝ

/-- Polynomial evaluation on the Euclidean model of three-dimensional space. -/
def value (p : P) (x : E) : ℝ := MvPolynomial.eval (fun j => x j) p

/-- The sum of second coordinate derivatives. -/
def lap (p : P) : P := ∑ j : Fin 3, pderiv j (pderiv j p)

private def radiusSq : P := ∑ j : Fin 3, X j ^ 2

private lemma value_radiusSq (x : E) : value radiusSq x = ‖x‖ ^ 2 := by
  simp [value, radiusSq, EuclideanSpace.real_norm_sq_eq]

private lemma pderiv_radiusSq (i : Fin 3) :
    pderiv i radiusSq = 2 * X i := by
  rw [radiusSq, map_sum, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

private lemma pderiv_two_mul (i : Fin 3) (p : P) :
    pderiv i (2 * p) = 2 * pderiv i p := by
  rw [two_mul, map_add, two_mul]

private lemma lap_radiusSq : lap radiusSq = 6 := by
  simp only [lap, pderiv_radiusSq, pderiv_two_mul, pderiv_X_self, mul_one, Fin.sum_univ_three]
  ring

private lemma pderiv_comm (i j : Fin 3) (p : P) :
    pderiv i (pderiv j p) = pderiv j (pderiv i p) := by
  by_cases hij : i = j
  · subst j
    rfl
  ext m
  simp only [coeff_pderiv, Finsupp.add_apply, Finsupp.single_eq_of_ne hij,
    Finsupp.single_eq_of_ne (Ne.symm hij), add_zero]
  rw [add_right_comm m]
  ring

lemma lap_pderiv (i : Fin 3) (p : P) :
    lap (pderiv i p) = pderiv i (lap p) := by
  rw [lap, lap, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [pderiv_comm j i p, pderiv_comm j i (pderiv j p)]

lemma value_continuous (p : P) : Continuous (value p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have heval : value (C a) = fun _ => a := by
      funext x
      simp [value]
    rw [heval]
    exact continuous_const
  | add p q hp hq =>
    have heval : value (p + q) = value p + value q := by
      funext x
      exact map_add _ _ _
    rw [heval]
    exact hp.add hq
  | mul_X p j hp =>
    have heval : value (p * X j) = value p * fun x => x j := by
      funext x
      simp [value]
    rw [heval]
    exact hp.mul (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j)

private def coordinateLine (x : E) (i : Fin 3) (t : ℝ) : E :=
  x + t • PiLp.single (p := 2) i (1 : ℝ)

@[simp] private lemma coordinateLine_zero (x : E) (i : Fin 3) :
    coordinateLine x i 0 = x := by
  simp [coordinateLine]

private lemma coordinateLine_continuous (x : E) (i : Fin 3) :
    Continuous (coordinateLine x i) :=
  continuous_const.add (continuous_id.smul continuous_const)

private lemma hasDerivAt_value_coordinateLine (p : P) (x : E) (i : Fin 3) (t : ℝ) :
    HasDerivAt (fun s => value p (coordinateLine x i s))
      (value (pderiv i p) (coordinateLine x i t)) t := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simpa only [value, eval_C, pderiv_C, map_zero] using (hasDerivAt_const t a)
  | add p q hp hq =>
    simpa only [value, map_add, Pi.add_def] using hp.add hq
  | mul_X p j hp =>
    have hj : HasDerivAt (fun s => (coordinateLine x i s) j)
        (value (pderiv i (X j)) (coordinateLine x i t)) t := by
      by_cases h : j = i
      · subst j
        simpa [value, coordinateLine, PiLp.add_apply, PiLp.smul_apply] using (hasDerivAt_id t).const_add (x i)
      · simpa [value, coordinateLine, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply,
          Pi.single_eq_of_ne h, h] using (hasDerivAt_const t (x j))
    simpa only [value, pderiv_mul, map_mul, map_add, eval_X, Pi.mul_def] using hp.mul hj

private lemma second_deriv_nonpos_of_isLocalMax {f : ℝ → ℝ} {t : ℝ}
    (hf : IsLocalMax f t) (hc : ContinuousAt f t) : deriv (deriv f) t ≤ 0 := by
  by_contra! hpos
  have hmin := isLocalMin_of_deriv_deriv_pos hpos hf.deriv_eq_zero hc
  have heq : f =ᶠ[𝓝 t] fun _ => f t := by
    filter_upwards [hf, hmin] with s hs h's
    exact le_antisymm hs h's
  have hzero := heq.deriv.deriv_eq
  simp at hzero
  exact hpos.ne' hzero

private lemma second_pderiv_nonpos_of_isLocalMax (p : P) (x : E)
    (hm : IsLocalMax (value p) x) (i : Fin 3) : value (pderiv i (pderiv i p)) x ≤ 0 := by
  have hline := (coordinateLine_continuous x i).continuousAt (x := (0 : ℝ))
  have hmax : IsLocalMax (value p ∘ coordinateLine x i) 0 :=
    (show IsLocalMax (value p) (coordinateLine x i 0) by simpa using hm).comp_continuous hline
  have h₁ : deriv (value p ∘ coordinateLine x i) =
      value (pderiv i p) ∘ coordinateLine x i := by
    funext t
    exact (hasDerivAt_value_coordinateLine p x i t).deriv
  have h₂ := second_deriv_nonpos_of_isLocalMax hmax
    ((value_continuous p).comp (coordinateLine_continuous x i)).continuousAt
  rw [h₁] at h₂
  change deriv (fun t => value (pderiv i p) (coordinateLine x i t)) 0 ≤ 0 at h₂
  rw [(hasDerivAt_value_coordinateLine (pderiv i p) x i 0).deriv] at h₂
  simpa using h₂

private lemma maximum_of_strict_lap (p : P) {B : ℝ}
    (hlap : ∀ x : E, ‖x‖ < 1 → 0 < value (lap p) x)
    (hboundary : ∀ x : E, ‖x‖ = 1 → value p x ≤ B) (x : E) (hx : ‖x‖ ≤ 1) :
    value p x ≤ B := by
  have hx' : x ∈ closedBall (0 : E) 1 := by simpa using hx
  obtain ⟨y, hy, hm⟩ := (isCompact_closedBall (0 : E) 1).exists_isMaxOn
    ⟨x, hx'⟩ (value_continuous p).continuousOn
  have hy' : ‖y‖ ≤ 1 := by simpa using hy
  have hyb : ‖y‖ = 1 := by
    by_contra! hne
    have hlt : ‖y‖ < 1 := lt_of_le_of_ne hy' hne
    have hyn : closedBall (0 : E) 1 ∈ 𝓝 y :=
      mem_of_superset (isOpen_ball.mem_nhds (by simpa using hlt)) ball_subset_closedBall
    have hloc := hm.isLocalMax hyn
    have hnonpos : value (lap p) y ≤ 0 := by
      change (MvPolynomial.eval (fun j => y j)) (∑ j, pderiv j (pderiv j p)) ≤ 0
      rw [map_sum]
      exact Finset.sum_nonpos fun j _ => second_pderiv_nonpos_of_isLocalMax p y hloc j
    exact (not_lt_of_ge hnonpos) (hlap y hlt)
  exact (hm hx').trans (hboundary y hyb)

private lemma lap_add_perturbation (p : P) (ε : ℝ) :
    lap (p + C ε * radiusSq) = lap p + C ε * 6 := by
  unfold lap
  simp only [map_add, pderiv_C_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [show ∑ j : Fin 3, pderiv j (pderiv j radiusSq) = 6 from lap_radiusSq]

private lemma value_add_perturbation (p : P) (ε : ℝ) (x : E) :
    value (p + C ε * radiusSq) x = value p x + ε * ‖x‖ ^ 2 := by
  simpa only [value, map_add, map_mul, eval_C] using
    congrArg (fun r : ℝ => value p x + ε * r) (value_radiusSq x)

/-- Maximum principle for polynomials with nonnegative Laplacian on the unit ball. -/
theorem maximum_of_nonnegative_lap (p : P) {B : ℝ}
    (hlap : ∀ x : E, ‖x‖ < 1 → 0 ≤ value (lap p) x)
    (hboundary : ∀ x : E, ‖x‖ = 1 → value p x ≤ B) (x : E) (hx : ‖x‖ ≤ 1) :
    value p x ≤ B := by
  by_contra! h
  let ε := (value p x - B) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hbound := maximum_of_strict_lap (p + C ε * radiusSq) (B := B + ε) ?_ ?_ x hx
  · rw [value_add_perturbation] at hbound
    have hnn := mul_nonneg hε.le (sq_nonneg ‖x‖)
    dsimp [ε] at hbound hnn
    linarith
  · intro y hy
    rw [lap_add_perturbation]
    have hy' := hlap y hy
    simp only [value, map_add, map_mul, eval_C, map_ofNat] at hy' ⊢
    linarith
  · intro y hy
    have hy' := hboundary y hy
    rw [value_add_perturbation, hy, one_pow, mul_one]
    exact add_le_add_left hy' ε

private def weight : P := 1 - radiusSq

private lemma value_weight (x : E) : value weight x = 1 - ‖x‖ ^ 2 := by
  simpa only [value, weight, map_sub, map_one] using
    congrArg (fun r : ℝ => 1 - r) (value_radiusSq x)

private lemma pderiv_weight (j : Fin 3) : pderiv j weight = -(2 * X j) := by
  simp only [weight, map_sub, pderiv_one, pderiv_radiusSq, zero_sub]

private lemma pderiv_two (i : Fin 3) : pderiv i (2 : P) = 0 := by
  rw [show (2 : P) = 1 + 1 by ring, map_add, pderiv_one, add_zero]

private lemma pderiv_sq (i : Fin 3) (p : P) :
    pderiv i (p ^ 2) = 2 * p * pderiv i p := by
  rw [pderiv_pow]
  norm_num

private def auxiliary (H g : P) : P := (weight * g) ^ 2 + C 12 * H ^ 2

-- Complete the square in each coordinate of the derivative of the auxiliary polynomial.
private lemma auxiliary_lap (H g : P) (hH : lap H = 0) (hg : lap g = 0) :
    lap (auxiliary H g) =
      2 * (∑ j : Fin 3, (weight * pderiv j g - 4 * X j * g) ^ 2) +
      24 * ((∑ j : Fin 3, (pderiv j H) ^ 2) - g ^ 2) + 12 * weight * g ^ 2 := by
  have hweight : weight + (X (0 : Fin 3) ^ 2 + X (1 : Fin 3) ^ 2 + X (2 : Fin 3) ^ 2) = 1 := by
    rw [weight, radiusSq, Fin.sum_univ_three, sub_add_cancel]
  have hC : C (12 : ℝ) = (12 : P) := map_ofNat C 12
  simp only [lap, Fin.sum_univ_three] at hH hg
  simp only [lap, auxiliary, map_add, pderiv_C_mul]
  simp only [map_add, pderiv_sq, pderiv_mul, pderiv_weight, pderiv_X_self, map_neg, mul_one,
    pderiv_two, zero_mul, zero_add, Fin.sum_univ_three, hC]
  linear_combination (2 * weight ^ 2 * g) * hg + (24 * H) * hH - (24 * g ^ 2) * hweight

private lemma auxiliary_lap_nonneg (H : P) (i : Fin 3) (hH : lap H = 0)
    (x : E) (hx : ‖x‖ ≤ 1) : 0 ≤ value (lap (auxiliary H (pderiv i H))) x := by
  let g := pderiv i H
  have hg : lap g = 0 := by
    change lap (pderiv i H) = 0
    rw [lap_pderiv, hH, map_zero]
  have hw : 0 ≤ value weight x := by
    rw [value_weight]
    have hn := norm_nonneg x
    nlinarith
  have hsum : value g x ^ 2 ≤ ∑ j : Fin 3, value (pderiv j H) x ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (value (pderiv j H) x)) (Finset.mem_univ i)
  have hsum' : 0 ≤ ∑ j : Fin 3, (value weight x * value (pderiv j g) x -
      4 * x j * value g x) ^ 2 :=
    Finset.sum_nonneg fun j _ => sq_nonneg _
  change 0 ≤ value (lap (auxiliary H g)) x
  rw [auxiliary_lap H g hH hg]
  simp only [value, map_add, map_mul, map_ofNat, map_sum, map_pow, map_sub, eval_X]
    at hw hsum hsum' ⊢
  exact add_nonneg (add_nonneg (mul_nonneg (by norm_num) hsum')
    (mul_nonneg (by norm_num) (sub_nonneg.mpr hsum)))
    (mul_nonneg (mul_nonneg (by norm_num) hw) (sq_nonneg _))

private lemma value_auxiliary (H g : P) (x : E) :
    value (auxiliary H g) x =
      ((1 - ‖x‖ ^ 2) * value g x) ^ 2 + 12 * value H x ^ 2 := by
  simpa only [value, auxiliary, map_add, map_mul, map_pow, eval_C] using
    congrArg (fun w : ℝ => (w * value g x) ^ 2 + 12 * value H x ^ 2) (value_weight x)

/-- A degree-independent weighted bound on a coordinate derivative of a harmonic polynomial. -/
theorem weighted_pderiv_le (H : P)
    (hH : (∑ j : Fin 3, pderiv j (pderiv j H)) = 0)
    {M : ℝ} (hboundary : ∀ x : E, ‖x‖ = 1 → |value H x| ≤ M)
    (i : Fin 3) (x : E) (hx : ‖x‖ ≤ 1) :
    (1 - ‖x‖ ^ 2) * |value (pderiv i H) x| ≤ 4 * M := by
  have hM : 0 ≤ M := by
    let y : E := PiLp.single (p := 2) 0 (1 : ℝ)
    have hy : ‖y‖ = 1 := by simp [y]
    exact (abs_nonneg _).trans (hboundary y hy)
  have haux := maximum_of_nonnegative_lap (auxiliary H (pderiv i H)) (B := 12 * M ^ 2)
    (fun y hy => auxiliary_lap_nonneg H i hH y hy.le) ?_ x hx
  · rw [value_auxiliary] at haux
    have hnn : 0 ≤ 12 * value H x ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
    have hw : 0 ≤ 1 - ‖x‖ ^ 2 := by
      have hn := norm_nonneg x
      nlinarith
    apply (sq_le_sq₀ (mul_nonneg hw (abs_nonneg _)) (mul_nonneg (by norm_num) hM)).mp
    rw [mul_pow, sq_abs]
    nlinarith [sq_nonneg M]
  · intro y hy
    have hsq := (sq_le_sq₀ (abs_nonneg _) hM).mpr (hboundary y hy)
    rw [sq_abs] at hsq
    rw [value_auxiliary, hy]
    norm_num
    linarith

end

end Mo506637Interior

end

section

namespace OMA.S_mo_506637.Lower

open MvPolynomial
open scoped BigOperators

noncomputable section

private abbrev CPoly := MvPolynomial (Fin 3) ℂ

/-- Apply the real-part map to the coefficients of a complex polynomial. -/
private def realPart : CPoly →+ Poly where
  toFun P := ⟨Finsupp.mapRange Complex.re Complex.zero_re (AddMonoidAlgebra.coeff P)⟩
  map_zero' := by
    apply MvPolynomial.ext
    intro d
    change (Finsupp.mapRange Complex.re Complex.zero_re
      (AddMonoidAlgebra.coeff (0 : CPoly))) d = _
    simp
  map_add' P Q := by
    apply MvPolynomial.ext
    intro d
    change (Finsupp.mapRange Complex.re Complex.zero_re (AddMonoidAlgebra.coeff (P + Q))) d =
      (Finsupp.mapRange Complex.re Complex.zero_re (AddMonoidAlgebra.coeff P) +
        Finsupp.mapRange Complex.re Complex.zero_re (AddMonoidAlgebra.coeff Q)) d
    simp

private theorem coeff_realPart (P : CPoly) (d : Fin 3 →₀ ℕ) :
    MvPolynomial.coeff d (realPart P) = (MvPolynomial.coeff d P).re := rfl

private theorem pderiv_realPart (i : Fin 3) (P : CPoly) :
    pderiv i (realPart P) = realPart (pderiv i P) := by
  ext d
  simp [coeff_pderiv, coeff_realPart, Complex.mul_re]

private theorem eval_realPart (P : CPoly) (x : E) :
    eval (fun k => x k) (realPart P) = (eval (fun k => (x k : ℂ)) P).re := by
  classical
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq]
  change _ = Complex.reAddGroupHom (∑ d ∈ P.support,
    MvPolynomial.coeff d P * ∏ k ∈ d.support, (x k : ℂ) ^ d k)
  rw [map_sum]
  simp only [Complex.reAddGroupHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    ← Complex.ofReal_pow, ← Complex.ofReal_prod,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, coeff_realPart]
  apply Finset.sum_subset
  · exact Finsupp.support_mapRange (hf := Complex.zero_re)
  · intro d _ hd
    rw [MvPolynomial.notMem_support_iff, coeff_realPart] at hd
    rw [hd, zero_mul]

private def planeVar (a b : Fin 3) : CPoly := X a + C Complex.I * X b

private def planeCoord (a b : Fin 3) (x : E) : ℂ := (x a : ℂ) + (x b : ℂ) * Complex.I

private theorem eval_planeVar (a b : Fin 3) (x : E) :
    eval (fun k => (x k : ℂ)) (planeVar a b) = planeCoord a b x := by
  simp [planeVar, planeCoord, mul_comm]

private def planeDirection (a b k : Fin 3) : ℂ :=
  (if a = k then 1 else 0) + if b = k then Complex.I else 0

private theorem pderiv_planeVar (a b k : Fin 3) :
    pderiv k (planeVar a b) = C (planeDirection a b k) := by
  by_cases ha : a = k <;> by_cases hb : b = k <;>
    simp [planeVar, planeDirection, pderiv_X, ha, hb]

private theorem pderiv_planePow (a b k : Fin 3) (K : ℂ) (n : ℕ) :
    pderiv k (C K * planeVar a b ^ n) =
      C (K * (n : ℂ) * planeDirection a b k) * planeVar a b ^ (n - 1) := by
  rw [pderiv_C_mul, pderiv_pow, pderiv_planeVar, map_mul, map_mul, map_natCast]
  ring

private theorem second_planePow (a b i j : Fin 3) (K : ℂ) (n : ℕ) :
    pderiv i (pderiv j (C K * planeVar a b ^ n)) =
      C (K * (n : ℂ) * ((n - 1 : ℕ) : ℂ) *
        (planeDirection a b j * planeDirection a b i)) * planeVar a b ^ (n - 2) := by
  rw [pderiv_planePow, pderiv_planePow, Nat.sub_sub]
  congr 2
  ring

private theorem planePow_harmonic (a b : Fin 3) (hab : a ≠ b) (K : ℂ) (n : ℕ) :
    polynomialLaplacian (realPart (C K * planeVar a b ^ n)) = 0 := by
  unfold polynomialLaplacian
  simp_rw [pderiv_realPart, ← map_sum, second_planePow]
  suffices h :
      (∑ k : Fin 3, C (K * (n : ℂ) * ((n - 1 : ℕ) : ℂ) *
        (planeDirection a b k * planeDirection a b k)) * planeVar a b ^ (n - 2)) = 0 by
    rw [h, map_zero]
  rw [← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset (Fin 3)))]
  · simp [hab, Ne.symm hab, planeDirection]
    have hI : C Complex.I * C Complex.I = (-1 : CPoly) := by
      rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
    rw [hI]
    ring
  · intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [planeDirection, Ne.symm hk.1, Ne.symm hk.2]

private theorem planePow_homogeneous (a b : Fin 3) (K : ℂ) (n : ℕ) :
    (realPart (C K * planeVar a b ^ n)).IsHomogeneous n := by
  have hz : (planeVar a b).IsHomogeneous 1 :=
    (isHomogeneous_X ℂ a).add (isHomogeneous_C_mul_X Complex.I b)
  have hp : (C K * planeVar a b ^ n).IsHomogeneous n := by
    simpa using (hz.pow n).C_mul K
  intro d hd
  apply hp
  intro h
  exact hd (by rw [coeff_realPart, h, Complex.zero_re])

private def planePoint (a b : Fin 3) (z : ℂ) : E :=
  EuclideanSpace.single a z.re + EuclideanSpace.single b z.im

private theorem planeCoord_planePoint (a b : Fin 3) (hab : a ≠ b) (z : ℂ) :
    planeCoord a b (planePoint a b z) = z := by
  apply Complex.ext <;>
    simp [planeCoord, planePoint, hab, Ne.symm hab]

private theorem norm_planePoint (a b : Fin 3) (hab : a ≠ b) (z : ℂ) :
    ‖planePoint a b z‖ = ‖z‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq, Complex.sq_norm, Complex.normSq_apply]
  have hterm (k : Fin 3) :
      (planePoint a b z k) ^ 2 = (if k = a then z.re ^ 2 else 0) +
        (if k = b then z.im ^ 2 else 0) := by
    by_cases ha : k = a <;> by_cases hb : k = b
    · exact (hab (ha.symm.trans hb)).elim
    all_goals simp [planePoint, ha, hb, hab, Ne.symm hab]
  simp_rw [hterm, Finset.sum_add_distrib]
  simp [sq]

private theorem norm_planeCoord_le (a b : Fin 3) (hab : a ≠ b) (x : E) :
    ‖planeCoord a b x‖ ≤ ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Complex.sq_norm, planeCoord, Complex.normSq_add_mul_I, EuclideanSpace.real_norm_sq_eq]
  simpa [hab] using
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({a, b} : Finset (Fin 3)))
      (fun k _ _ => sq_nonneg (x k)))

private theorem eval_planePow (a b : Fin 3) (K : ℂ) (n : ℕ) (x : E) :
    eval (fun k => x k) (realPart (C K * planeVar a b ^ n)) =
      (K * planeCoord a b x ^ n).re := by
  rw [eval_realPart, map_mul, eval_C, map_pow, eval_planeVar]

private theorem planePow_normalized (a b : Fin 3) (hab : a ≠ b) (K : ℂ) (hK : ‖K‖ = 1)
    (n : ℕ) (hn : 0 < n) :
    ∃ x : E, ‖x‖ = 1 ∧ eval (fun k => x k) (realPart (C K * planeVar a b ^ n)) = 1 := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq K⁻¹ hn
  have hzNorm : ‖z‖ = 1 := by
    apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').mp
    simpa [norm_inv, hK] using congrArg (fun u : ℂ => ‖u‖) hz
  have hK0 : K ≠ 0 := by
    intro h
    simp [h] at hK
  refine ⟨planePoint a b z, (norm_planePoint a b hab z).trans hzNorm, ?_⟩
  rw [eval_planePow, planeCoord_planePoint a b hab, hz, mul_inv_cancel₀ hK0, Complex.one_re]

private theorem planePow_sup (a b : Fin 3) (hab : a ≠ b) (K : ℂ) (hK : ‖K‖ = 1)
    (n : ℕ) (x₁ : E) (hx₁ : ‖x₁‖ = 1)
    (heval : eval (fun k => x₁ k) (realPart (C K * planeVar a b ^ n)) = 1) :
    unitBallSup (realPart (C K * planeVar a b ^ n)) = 1 := by
  let S := ((fun x : E => |eval (fun k => x k) (realPart (C K * planeVar a b ^ n))|) ''
    {x : E | ‖x‖ ≤ 1})
  change sSup S = 1
  have hmem : (1 : ℝ) ∈ S := by
    refine ⟨x₁, hx₁.le, ?_⟩
    change |eval (fun k => x₁ k) (realPart (C K * planeVar a b ^ n))| = 1
    rw [heval, abs_one]
  have hbound (s : ℝ) (hs : s ∈ S) : s ≤ 1 := by
    obtain ⟨x, hx, rfl⟩ := hs
    change |eval (fun k => x k) (realPart (C K * planeVar a b ^ n))| ≤ 1
    rw [eval_planePow]
    calc
      |(K * planeCoord a b x ^ n).re| ≤ ‖K * planeCoord a b x ^ n‖ :=
        Complex.abs_re_le_norm _
      _ = ‖planeCoord a b x‖ ^ n := by rw [norm_mul, norm_pow, hK, one_mul]
      _ ≤ 1 := pow_le_one₀ (norm_nonneg _) ((norm_planeCoord_le a b hab x).trans hx)
  exact le_antisymm (csSup_le ⟨1, hmem⟩ hbound) (le_csSup ⟨1, hbound⟩ hmem)

private theorem planePow_second_at_radius (a b i j : Fin 3) (hab : a ≠ b) (K : ℂ)
    (hKdir : K * (planeDirection a b j * planeDirection a b i) = 1)
    (n : ℕ) (hn : 2 ≤ n) (r : ℝ) :
    eval (fun k => planePoint a b (r : ℂ) k)
        (pderiv i (pderiv j (realPart (C K * planeVar a b ^ n)))) =
      (n : ℝ) * ((n : ℝ) - 1) * r ^ (n - 2) := by
  rw [pderiv_realPart, pderiv_realPart, eval_realPart, second_planePow, map_mul, eval_C,
    map_pow, eval_planeVar, planeCoord_planePoint a b hab]
  have hCoeff : K * (n : ℂ) * ((n - 1 : ℕ) : ℂ) *
      (planeDirection a b j * planeDirection a b i) =
      (n : ℂ) * ((n - 1 : ℕ) : ℂ) := by
    calc
      _ = (K * (planeDirection a b j * planeDirection a b i)) *
          ((n : ℂ) * ((n - 1 : ℕ) : ℂ)) := by ring
      _ = _ := by rw [hKdir, one_mul]
  rw [hCoeff]
  simp only [← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    Complex.ofReal_re]
  rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]

private theorem radius_bound (n : ℕ) (hn : 2 ≤ n) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧
      (1 / 8 : ℝ) * (n : ℝ) ≤ (1 - r ^ 2) * ((n : ℝ) * ((n : ℝ) - 1) * r ^ (n - 2)) := by
  let δ : ℝ := 1 / (2 * (n : ℝ))
  let r : ℝ := 1 - δ
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδle : δ ≤ 1 := by
    change 1 / (2 * (n : ℝ)) ≤ 1
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have hr0 : 0 ≤ r := sub_nonneg.mpr hδle
  have hr1 : r ≤ 1 := sub_le_self _ hδ.le
  have hδprod : (n : ℝ) * δ = 1 / 2 := by dsimp [δ]; field_simp
  have hweight : δ ≤ 1 - r ^ 2 := by
    calc
      δ = 1 - r := by unfold r; ring
      _ ≤ 1 - r ^ 2 := by nlinarith [mul_nonneg hr0 (sub_nonneg.mpr hr1)]
  have hbern := one_add_mul_sub_le_pow (show (-1 : ℝ) ≤ r by linarith) (n - 2)
  rw [Nat.cast_sub hn, Nat.cast_ofNat] at hbern
  have hpow : (1 / 2 : ℝ) ≤ r ^ (n - 2) := by
    change 1 + ((n : ℝ) - 2) * ((1 - δ) - 1) ≤ r ^ (n - 2) at hbern
    nlinarith
  have hf : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) :=
    mul_nonneg hnpos.le (by linarith)
  refine ⟨r, hr0, hr1, ?_⟩
  calc
    (1 / 8 : ℝ) * (n : ℝ) ≤ ((n : ℝ) - 1) / 4 := by linarith
    _ = ((n : ℝ) * δ) * (((n : ℝ) - 1) * (1 / 2)) := by rw [hδprod]; ring
    _ = δ * ((n : ℝ) * ((n : ℝ) - 1) * (1 / 2)) := by ring
    _ ≤ (1 - r ^ 2) * ((n : ℝ) * ((n : ℝ) - 1) * r ^ (n - 2)) :=
      mul_le_mul hweight (mul_le_mul_of_nonneg_left hpow hf) (by positivity)
        (hδ.le.trans hweight)

theorem exists_witness (n : ℕ) (hn : 2 ≤ n) (i j : Fin 3) :
    ∃ (P : Poly) (x : E), Admissible n P ∧ ‖x‖ ≤ 1 ∧
      (1 / 8 : ℝ) * (n : ℝ) ≤ weightedSecond P i j x := by
  obtain ⟨b, K, hib, hK, hKdir⟩ : ∃ (b : Fin 3) (K : ℂ), i ≠ b ∧ ‖K‖ = 1 ∧
      K * (planeDirection i b j * planeDirection i b i) = 1 := by
    by_cases hij : i = j
    · obtain ⟨b, hib⟩ := exists_ne i
      refine ⟨b, 1, hib.symm, norm_one, ?_⟩
      simp [← hij, planeDirection, hib]
    · refine ⟨j, -Complex.I, hij, by simp, ?_⟩
      simp [planeDirection, hij, Ne.symm hij, Complex.I_mul_I]
  obtain ⟨x₁, hx₁, heval⟩ := planePow_normalized i b hib K hK n (by omega)
  obtain ⟨r, hr0, hr1, hbound⟩ := radius_bound n hn
  let P := realPart (C K * planeVar i b ^ n)
  let x := planePoint i b (r : ℂ)
  have hP : P ≠ 0 := by
    intro h
    change eval (fun k => x₁ k) P = 1 at heval
    simp [h] at heval
  have hxNorm : ‖x‖ = r := by
    rw [norm_planePoint i b hib, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]
  have hsecond := planePow_second_at_radius i b i j hib K hKdir n hn r
  have hnreal : (2 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨P, x, ⟨(planePow_homogeneous i b K n).totalDegree hP,
    planePow_harmonic i b hib K n, planePow_sup i b hib K hK n x₁ hx₁ heval⟩,
    hxNorm.trans_le hr1, ?_⟩
  rw [weightedSecond, hxNorm, hsecond, abs_of_nonneg]
  · exact hbound
  · exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (pow_nonneg hr0 _)

end

end OMA.S_mo_506637.Lower

end

section

namespace OMA.S_mo_506637.Upper

open MvPolynomial
open Mo506637Polar (d1 d2)
open Mo506637 (trigRestriction)
open Mo506637Interior (value)

private theorem abs_value_le {n : ℕ} {P : Poly} (hP : Admissible n P)
    (x : E) (hx : ‖x‖ ≤ 1) : |value P x| ≤ 1 := by
  have hc : IsCompact {y : E | ‖y‖ ≤ 1} := by
    simpa [Metric.closedBall, dist_zero_right] using (isCompact_closedBall (0 : E) 1)
  have hb := (hc.image (Mo506637Interior.value_continuous P).abs).bddAbove
  calc
    _ ≤ unitBallSup P := le_csSup hb ⟨x, hx, rfl⟩
    _ = 1 := hP.2.2

/-- Control the gradient at a boundary point using two great circles and the
radial derivative. The harmonicity equation identifies the derivative of the
radial flux with the negative sum of the two angular second derivatives. -/
theorem boundary_gradient {n : ℕ} (hn : 2 ≤ n) {P : Poly} (hP : Admissible n P)
    (j : Fin 3) (θ : E) (hθ : ‖θ‖ = 1) :
    |value (pderiv j P) θ| ≤ (2 + 6 * Real.exp 1) * n := by
  obtain ⟨B, rfl⟩ := Mo506637Frame.exists_orthonormalBasis_zero θ hθ
  let v (k : Fin 3) : Fin 3 → ℝ := fun i => B k i
  let z (r : ℝ) (k : Fin 3) : Fin 3 → ℝ := fun i => r * v k i
  let T (r : ℝ) (k : Fin 3) := trigRestriction P (z r 0) (z r k)
  let du (r : ℝ) := d1 P (z r 0) (v 0)
  let flow (r : ℝ) := 2*r*du r + r^2*d2 P (z r 0) (v 0) (v 0)
  have hcircle (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) (k : Fin 3) (hk : k ≠ 0) (t : ℝ) :
      |T r k t| ≤ 1 := by
    let x : E := WithLp.toLp 2 (fun i => z r 0 i * Real.cos t + z r k i * Real.sin t)
    change |value P x| ≤ 1
    exact abs_value_le hP x (Mo506637Frame.norm_circleVector_le_one B hk hr hr' t)
  have htangent (k : Fin 3) (hk : k ≠ 0) :
      |d1 P (v 0) (v k)| ≤ Real.exp 1 * n := by
    have h := (Mo506637.bernstein_trigRestriction P (z 1 0) (z 1 k)
      hP.1.le (hcircle 1 zero_le_one le_rfl k hk) 0).1
    simpa only [Mo506637Polar.deriv_trigRestriction, z, one_mul, mul_one] using h
  have hangular (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) : |flow r| ≤ 4 * Real.exp 1 * n^2 := by
    have hsecond (k : Fin 3) (hk : k ≠ 0) :
        |deriv (deriv (T r k)) 0| ≤ 2 * Real.exp 1 * n^2 := by
      simpa only [mul_one] using (Mo506637.bernstein_trigRestriction P (z r 0) (z r k)
        hP.1.le (hcircle r hr hr' k hk) 0).2
    have htrace : ∑ k, d2 P (z r 0) (v k) (v k) = 0 := by
      calc
        _ = ∑ i, eval (z r 0) (pderiv i (pderiv i P)) :=
          Mo506637Frame.sum_basis_quadratic_eq_trace B
            (fun i j => eval (z r 0) (pderiv i (pderiv j P)))
        _ = 0 := by
          simpa only [polynomialLaplacian, map_sum, map_zero] using
            congrArg (eval (z r 0)) hP.2.1
    rw [Fin.sum_univ_three] at htrace
    have hid : flow r = -(deriv (deriv (T r 1)) 0 + deriv (deriv (T r 2)) 0) := by
      dsimp only [flow, du, T, z]
      rw [Mo506637Polar.deriv_deriv_trigRestriction_scaled,
        Mo506637Polar.deriv_deriv_trigRestriction_scaled]
      linear_combination r^2 * htrace
    rw [hid, abs_neg]
    exact (abs_add_le _ _).trans (by linarith [hsecond 1 (by decide), hsecond 2 (by decide)])
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hstart : 0 ≤ 1 - 1 / (n : ℝ) :=
    sub_nonneg.mpr ((div_le_one (by linarith)).mpr hN)
  have hrad := Mo506637Radial.endpoint_bound (fun r => eval (z r 0) P) du flow n
    (4 * Real.exp 1) hN (by positivity)
    (Mo506637Polar.hasDerivAt_radial P (v 0))
    (fun r _ => Mo506637Polar.hasDerivAt_radialFlow P (v 0) r)
    (fun r hr => by
      simpa only [T, trigRestriction, Real.cos_zero, Real.sin_zero, mul_one, mul_zero,
        add_zero] using hcircle r (hstart.trans hr.1) hr.2 1 (by decide) 0)
    (fun r hr => hangular r (hstart.trans hr.1) hr.2)
  have hradial : |d1 P (v 0) (v 0)| ≤ (2 + 4 * Real.exp 1) * n := by
    simpa only [du, z, one_mul] using hrad
  have hcoord : |value (pderiv j P) (B 0)| ≤ ∑ k, |d1 P (v 0) (v k)| :=
    Mo506637Frame.abs_coord_le_sum_abs_basis_dot B (fun i => value (pderiv i P) (B 0)) j
  rw [Fin.sum_univ_three] at hcoord
  linarith [htangent 1 (by decide), htangent 2 (by decide)]

end OMA.S_mo_506637.Upper

open OMA.S_mo_506637 in
theorem OMA.solution : type_of% @OMA.S_mo_506637.main := by
  refine ⟨1/8, 4*(2+6*Real.exp 1), by norm_num, by positivity, ?_⟩
  intro n hn i j
  refine ⟨?_, Lower.exists_witness n hn i j⟩
  intro P hP x hx
  have hh : Mo506637Interior.lap (MvPolynomial.pderiv j P) = 0 := by
    rw [Mo506637Interior.lap_pderiv, show Mo506637Interior.lap P = 0 from hP.2.1, map_zero]
  calc
    weightedSecond P i j x ≤ 4 * ((2 + 6 * Real.exp 1) * n) :=
      Mo506637Interior.weighted_pderiv_le (MvPolynomial.pderiv j P) hh
        (Upper.boundary_gradient hn hP j) i x hx
    _ = _ := (mul_assoc _ _ _).symm

end
