import OMAStatements.S_mo_178013

/-!
# Disproof of MO 178013: Approximating the action of the U(N) exponential map

We refute `OMA.S_mo_178013.main` at `N = 2`, `M = 1`, `H = !![0, -1; 1, 0]`, and `x₀ = ![1, 0]`.
Since `‖γ t‖² = 1` identically, the second derivative of `∑ i, (re(γ t i)² + im(γ t i)²)` at `0`
is `0`. On the other hand, because `γ''(0) = 0`, differentiating twice gives
`2 ∑ i, ((re(γ' 0 i))² + (im(γ' 0 i))²) = 2 ‖H x₀‖² = 2`, a contradiction.
-/

namespace OMA.P178013

open OMA.S_mo_178013

private lemma contDiff_clm_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) {γ : ℝ → E} (hγ : ContDiff ℝ ⊤ γ) :
    ContDiff ℝ ⊤ (fun t => L (γ t)) :=
  L.contDiff.comp hγ

private lemma deriv_clm_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) {γ : ℝ → E} (hγ : Differentiable ℝ γ) (t : ℝ) :
    deriv (fun s => L (γ s)) t = L (deriv γ t) :=
  (L.hasFDerivAt.comp_hasDerivAt t (hγ t).hasDerivAt).deriv

private lemma hasDerivAt_sq_comp {g : ℝ → ℝ} (hg : ContDiff ℝ ⊤ g) (t : ℝ) :
    HasDerivAt (fun s => (g s) ^ 2) (2 * g t * deriv g t) t := by
  have hd0 : Differentiable ℝ g := hg.differentiable (by simp)
  have hmul := (hd0 t).hasDerivAt.fun_mul (hd0 t).hasDerivAt
  have hf : (fun i => g i * g i) = fun s => (g s) ^ 2 := by ext s; ring
  have hd : deriv g t * g t + g t * deriv g t = 2 * g t * deriv g t := by ring
  rwa [hf, hd] at hmul

private lemma deriv_differentiable_of_contDiff_top {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} (hf : ContDiff ℝ ⊤ f) :
    Differentiable ℝ (deriv f) := by
  have hle : (((1 + 1 : ℕ∞) : WithTop ℕ∞)) ≤ ⊤ := le_top
  have h1 : ContDiff ℝ (1 : ℕ∞) (deriv^[1] f) := (hf.of_le hle).iterate_deriv' 1
  simpa only [Function.iterate_one] using h1.differentiable (by simp)

private lemma second_deriv_sq {g : ℝ → ℝ} (hg : ContDiff ℝ ⊤ g) :
    HasDerivAt (fun t => 2 * g t * deriv g t)
      (2 * (deriv g 0) ^ 2 + 2 * g 0 * deriv (deriv g) 0) 0 := by
  have hd0 : Differentiable ℝ g := hg.differentiable (by simp)
  have hd1 : Differentiable ℝ (deriv g) := deriv_differentiable_of_contDiff_top hg
  have hmul := ((hd0 0).hasDerivAt.const_mul 2).fun_mul (hd1 0).hasDerivAt
  have hd : 2 * deriv g 0 * deriv g 0 + 2 * g 0 * deriv (deriv g) 0 =
      2 * (deriv g 0) ^ 2 + 2 * g 0 * deriv (deriv g) 0 := by ring
  rwa [hd] at hmul

end OMA.P178013

open OMA.S_mo_178013 OMA.P178013 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_178013.main) := by
  intro hmain
  let H : Matrix (Fin 2) (Fin 2) ℂ := !![0, -1; 1, 0]
  have hH : H.conjTranspose = -H := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [H]
  let x₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hx₀ : ‖x₀‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
    simp [x₀]
  obtain ⟨γ, hsm, hsph, hk1, hk2⟩ := hmain 2 1 (by norm_num) (by norm_num) H hH x₀ hx₀
  have hd1 : Differentiable ℝ γ := hsm.differentiable (by simp)
  have hd2 : Differentiable ℝ (deriv γ) := deriv_differentiable_of_contDiff_top hsm
  have hγ1 : deriv γ 0 = WithLp.toLp 2 (H.mulVec x₀.ofLp) := by
    have h := hk1 1 (le_refl 1)
    rwa [iteratedDeriv_one, pow_one] at h
  have hγ2 : deriv (deriv γ) 0 = 0 := by
    have h := hk2 2 (by norm_num)
    rwa [iteratedDeriv_succ, iteratedDeriv_one] at h
  let Lre (i : Fin 2) : EuclideanSpace ℂ (Fin 2) →L[ℝ] ℝ :=
    Complex.reCLM.comp ((EuclideanSpace.proj i).restrictScalars ℝ)
  let Lim (i : Fin 2) : EuclideanSpace ℂ (Fin 2) →L[ℝ] ℝ :=
    Complex.imCLM.comp ((EuclideanSpace.proj i).restrictScalars ℝ)
  have hL2 : ∀ (L : EuclideanSpace ℂ (Fin 2) →L[ℝ] ℝ),
      deriv (deriv (fun t => L (γ t))) 0 = 0 := by
    intro L
    have hfun : deriv (fun t => L (γ t)) = fun t => L (deriv γ t) := by
      ext t; exact deriv_clm_comp L hd1 t
    rw [hfun, deriv_clm_comp L hd2 0, hγ2, map_zero]
  have hsum_one : (fun t => (Lre 0 (γ t)) ^ 2 + (Lim 0 (γ t)) ^ 2 +
      (Lre 1 (γ t)) ^ 2 + (Lim 1 (γ t)) ^ 2) = fun _ => (1 : ℝ) := by
    ext t
    have hn : ‖γ t‖ ^ 2 = 1 := by rw [hsph t]; norm_num
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hn
    simp only [Lre, Lim, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      EuclideanSpace.proj, PiLp.proj_apply, Complex.reCLM_apply, Complex.imCLM_apply]
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hn
    linarith [sq ((γ t).ofLp 0).re, sq ((γ t).ofLp 0).im, sq ((γ t).ofLp 1).re, sq ((γ t).ofLp 1).im]
  have h_first : deriv (fun t => (Lre 0 (γ t)) ^ 2 + (Lim 0 (γ t)) ^ 2 +
      (Lre 1 (γ t)) ^ 2 + (Lim 1 (γ t)) ^ 2) = fun t =>
      2 * Lre 0 (γ t) * deriv (fun s => Lre 0 (γ s)) t +
      2 * Lim 0 (γ t) * deriv (fun s => Lim 0 (γ s)) t +
      2 * Lre 1 (γ t) * deriv (fun s => Lre 1 (γ s)) t +
      2 * Lim 1 (γ t) * deriv (fun s => Lim 1 (γ s)) t := by
    ext t
    have h0r := hasDerivAt_sq_comp (contDiff_clm_comp (Lre 0) hsm) t
    have h0i := hasDerivAt_sq_comp (contDiff_clm_comp (Lim 0) hsm) t
    have h1r := hasDerivAt_sq_comp (contDiff_clm_comp (Lre 1) hsm) t
    have h1i := hasDerivAt_sq_comp (contDiff_clm_comp (Lim 1) hsm) t
    exact (((h0r.add h0i).add h1r).add h1i).deriv
  have h_second : HasDerivAt (fun t =>
      2 * Lre 0 (γ t) * deriv (fun s => Lre 0 (γ s)) t +
      2 * Lim 0 (γ t) * deriv (fun s => Lim 0 (γ s)) t +
      2 * Lre 1 (γ t) * deriv (fun s => Lre 1 (γ s)) t +
      2 * Lim 1 (γ t) * deriv (fun s => Lim 1 (γ s)) t)
      ((2 * (deriv (fun s => Lre 0 (γ s)) 0) ^ 2 + 2 * Lre 0 (γ 0) * deriv (deriv (fun s => Lre 0 (γ s))) 0) +
       (2 * (deriv (fun s => Lim 0 (γ s)) 0) ^ 2 + 2 * Lim 0 (γ 0) * deriv (deriv (fun s => Lim 0 (γ s))) 0) +
       (2 * (deriv (fun s => Lre 1 (γ s)) 0) ^ 2 + 2 * Lre 1 (γ 0) * deriv (deriv (fun s => Lre 1 (γ s))) 0) +
       (2 * (deriv (fun s => Lim 1 (γ s)) 0) ^ 2 + 2 * Lim 1 (γ 0) * deriv (deriv (fun s => Lim 1 (γ s))) 0)) 0 := by
    have h0r := second_deriv_sq (contDiff_clm_comp (Lre 0) hsm)
    have h0i := second_deriv_sq (contDiff_clm_comp (Lim 0) hsm)
    have h1r := second_deriv_sq (contDiff_clm_comp (Lre 1) hsm)
    have h1i := second_deriv_sq (contDiff_clm_comp (Lim 1) hsm)
    exact ((h0r.add h0i).add h1r).add h1i
  have hzero : deriv (deriv (fun t => (Lre 0 (γ t)) ^ 2 + (Lim 0 (γ t)) ^ 2 +
      (Lre 1 (γ t)) ^ 2 + (Lim 1 (γ t)) ^ 2)) 0 = 0 := by
    rw [hsum_one]
    simp
  rw [h_first, h_second.deriv, hL2 (Lre 0), hL2 (Lim 0), hL2 (Lre 1), hL2 (Lim 1)] at hzero
  have hval : deriv (fun t => Lre 1 (γ t)) 0 = 1 := by
    rw [deriv_clm_comp (Lre 1) hd1 0, hγ1]
    simp [Lre, H, x₀]
  have hpos : 0 < 2 * (deriv (fun s => Lre 0 (γ s)) 0) ^ 2 +
      2 * (deriv (fun s => Lim 0 (γ s)) 0) ^ 2 +
      2 * (deriv (fun s => Lre 1 (γ s)) 0) ^ 2 +
      2 * (deriv (fun s => Lim 1 (γ s)) 0) ^ 2 := by
    rw [hval]
    positivity
  linarith
