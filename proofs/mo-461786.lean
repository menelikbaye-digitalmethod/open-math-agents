import OMAStatements.S_mo_461786

open OMA.S_mo_461786 MeasureTheory
open scoped Matrix Matrix.Norms.Frobenius BigOperators

private theorem prop_add (A : Mat) (s t : ℝ) :
    propagation A (s+t) = propagation A s * propagation A t := by
  simp only [propagation, add_smul]
  exact NormedSpace.exp_add_of_commute (((Commute.refl A).smul_left s).smul_right t)

private theorem prop_continuous (A : Mat) : Continuous (propagation A) :=
  (show Differentiable ℝ (propagation A) from
    fun t => (hasDerivAt_exp_smul_const A t).differentiableAt).continuous

private theorem cross_cov (A B : Mat) (s t : ℝ) :
    crossNoise A B s t =
      (∫ u in (0 : ℝ)..s, propagation A u * B * propagation Aᵀ u) * propagation Aᵀ (t-s) := by
  let f (u : ℝ) := propagation A u * B * propagation Aᵀ u
  let M := propagation Aᵀ (t-s)
  let L : Mat →L[ℝ] Mat := (ContinuousLinearMap.mul ℝ Mat).flip M
  have hc : Continuous f := ((prop_continuous A).mul continuous_const).mul (prop_continuous Aᵀ)
  have he (u : ℝ) : propagation Aᵀ (t-u) = propagation Aᵀ (s-u) * M := by
    dsimp [M]
    rw [← prop_add, show s-u+(t-s)=t-u by ring]
  have hL (u : ℝ) : propagation A (s-u) * B * propagation Aᵀ (t-u) = L (f (s-u)) := by
    change _ = (propagation A (s-u) * B * propagation Aᵀ (s-u)) * M
    rw [he, mul_assoc (propagation A (s-u) * B)]
  simp only [crossNoise, hL]
  change (∫ u in (0 : ℝ)..s, L (f (s-u))) = L (∫ u in (0 : ℝ)..s, f u)
  calc
    (∫ u in (0 : ℝ)..s, L (f (s-u))) = ∫ u in (0 : ℝ)..s, L (f u) := by
      simpa only [sub_self, sub_zero] using
        intervalIntegral.integral_comp_sub_left (f := fun u => L (f u)) (a := 0) (b := s) s
    _ = _ := L.intervalIntegral_comp_comm (hc.intervalIntegrable 0 s)

private theorem matrix_equilibrium (m l k : ℝ) (hm : m ≠ 0) (hl : l ≠ 0) (hk : k ≠ 0) :
    driftMatrix m l k * equilibriumCov m l k + equilibriumCov m l k * (driftMatrix m l k)ᵀ =
      -noiseCov m := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [driftMatrix, equilibriumCov, noiseCov, Matrix.mul_apply, Matrix.vecMul,
      dotProduct, Matrix.transpose_apply, Fin.sum_univ_two] <;>
    field_simp [hm, hl, hk] <;> ring

private theorem accumulated_noise (A B P : Mat) (hP : A*P+P*Aᵀ = -B) (t : ℝ) :
    (∫ u in (0 : ℝ)..t, propagation A u * B * propagation Aᵀ u) =
      P-propagation A t * P * propagation Aᵀ t := by
  have hD (u : ℝ) : HasDerivAt (fun v => -(propagation A v * P * propagation Aᵀ v))
      (propagation A u * B * propagation Aᵀ u) u := by
    have h₁ := (hasDerivAt_exp_smul_const A u).mul_const P
    have h₂ := hasDerivAt_exp_smul_const' Aᵀ u
    have h₃ : HasDerivAt (fun v => -(propagation A v * P * propagation Aᵀ v))
      (-((propagation A u * A * P) * propagation Aᵀ u +
        (propagation A u * P) * (Aᵀ * propagation Aᵀ u))) u := (h₁.mul h₂).neg
    have he : -((propagation A u * A * P) * propagation Aᵀ u +
        (propagation A u * P) * (Aᵀ * propagation Aᵀ u)) =
        propagation A u * B * propagation Aᵀ u := by
      calc
        _ = -(propagation A u * (A * P + P * Aᵀ) * propagation Aᵀ u) := by noncomm_ring
        _ = _ := by rw [hP, mul_neg, neg_mul, neg_neg]
    rwa [he] at h₃
  have hf : Continuous (fun u => propagation A u * B * propagation Aᵀ u) :=
    ((prop_continuous A).mul continuous_const).mul (prop_continuous Aᵀ)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hD u)
    (hf.intervalIntegrable 0 t)]
  simp [propagation, sub_eq_add_neg, add_comm]

private theorem exp_linear (r t : ℂ) :
    HasDerivAt (fun z : ℂ => Complex.exp (r*z)) (r*Complex.exp (r*t)) t := by
  simpa only [Function.comp_def, id_eq, mul_one, mul_comm (Complex.exp (r*t)) r] using
    (Complex.hasDerivAt_exp (r*t)).comp t ((hasDerivAt_id t).const_mul r)

private theorem impulse_equation (r₁ r₂ : ℂ) :
    impulse r₁ r₂ 0 = 0 ∧ impulseVel r₁ r₂ 0 = 1 ∧
    ∀ t : ℂ, HasDerivAt (impulse r₁ r₂) (impulseVel r₁ r₂ t) t ∧
      HasDerivAt (impulseVel r₁ r₂)
        ((r₁+r₂)*impulseVel r₁ r₂ t-(r₁*r₂)*impulse r₁ r₂ t) t := by
  by_cases he : r₁ = r₂
  · subst r₂
    have hfun : impulse r₁ r₁ = fun z => z * Complex.exp (r₁*z) := by
      funext z; simp [impulse]
    have hvel : impulseVel r₁ r₁ = fun z => (1+r₁*z) * Complex.exp (r₁*z) := by
      funext z; simp [impulseVel]
    rw [hfun,hvel]
    refine ⟨by simp, by simp, fun t => ⟨?_,?_⟩⟩
    · have h : HasDerivAt (fun z : ℂ => z * Complex.exp (r₁*z))
          (Complex.exp (r₁*t) + t*(r₁*Complex.exp (r₁*t))) t := by
        have h' := (hasDerivAt_id t).mul (exp_linear r₁ t)
        rw [show (id : ℂ → ℂ) * (fun z => Complex.exp (r₁*z)) =
          fun z => z * Complex.exp (r₁*z) by rfl] at h'
        simpa only [id_eq, one_mul] using h'
      rwa [show Complex.exp (r₁*t) + t*(r₁*Complex.exp (r₁*t)) =
        (1+r₁*t)*Complex.exp (r₁*t) by ring] at h
    · have h := ((hasDerivAt_id t).const_mul r₁).const_add 1
      have h' : HasDerivAt (fun z : ℂ => (1+r₁*z)*Complex.exp (r₁*z))
          (r₁*Complex.exp (r₁*t)+(1+r₁*t)*(r₁*Complex.exp (r₁*t))) t := by
        have h'' := h.mul (exp_linear r₁ t)
        simp only [id_eq] at h''
        rw [show (fun z : ℂ => 1+r₁*z) * (fun z => Complex.exp (r₁*z)) =
          fun z => (1+r₁*z)*Complex.exp (r₁*z) by rfl] at h''
        simpa only [id_eq, mul_one] using h''
      have hh : r₁*Complex.exp (r₁*t)+(1+r₁*t)*(r₁*Complex.exp (r₁*t)) =
          (r₁+r₁)*((1+r₁*t)*Complex.exp (r₁*t))-(r₁*r₁)*(t*Complex.exp (r₁*t)) := by
        ring
      rwa [hh] at h'
  · have hfun : impulse r₁ r₂ =
        fun z => (Complex.exp (r₁*z)-Complex.exp (r₂*z))/(r₁-r₂) := by
      funext z; simp [impulse,he]
    have hvel : impulseVel r₁ r₂ =
        fun z => (r₁*Complex.exp (r₁*z)-r₂*Complex.exp (r₂*z))/(r₁-r₂) := by
      funext z; simp [impulseVel,he]
    rw [hfun,hvel]
    refine ⟨by simp, by simp [sub_ne_zero.mpr he], fun t => ⟨?_,?_⟩⟩
    · exact ((exp_linear r₁ t).sub (exp_linear r₂ t)).div_const (r₁-r₂)
    · have h := (((exp_linear r₁ t).const_mul r₁).sub
        ((exp_linear r₂ t).const_mul r₂)).div_const (r₁-r₂)
      have hh :
          (r₁*(r₁*Complex.exp (r₁*t))-r₂*(r₂*Complex.exp (r₂*t)))/(r₁-r₂) =
          (r₁+r₂)*((r₁*Complex.exp (r₁*t)-r₂*Complex.exp (r₂*t))/(r₁-r₂))-
            (r₁*r₂)*((Complex.exp (r₁*t)-Complex.exp (r₂*t))/(r₁-r₂)) := by
        field_simp [sub_ne_zero.mpr he]
        ring
      rwa [hh] at h

theorem OMA.solution : type_of% @OMA.S_mo_461786.main := by
  refine ⟨cross_cov, ?_, impulse_equation⟩
  intro m l k hm hl hk
  let A := driftMatrix m l k
  let B := noiseCov m
  let P := equilibriumCov m l k
  have hP : A*P+P*Aᵀ = -B := matrix_equilibrium m l k hm hl hk
  refine ⟨hP, fun s t => ?_⟩
  rw [cross_cov, accumulated_noise _ _ _ hP]
