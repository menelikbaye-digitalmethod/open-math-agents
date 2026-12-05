import OMAStatements.S_mo_484259

/-!
Proof of MO 484259:
1. Compute the 1D Fourier series on `AddCircle 1` for the continuous 1-periodic function
   `x ↦ cosh (π * (1 - 2 * fract x)) / sinh π`, showing its `u`-th Fourier coefficient is
   `1 / (π * (1 + u ^ 2))`, hence `∑' u : ℤ, exp (2πi u θ) / (π (1 + u ^ 2)) = cosh(π(1 - 2{θ})) / sinh π`.
2. Lift by induction on `n` to the `n`-dimensional sum over `Fin n → ℤ`.
3. For an invertible matrix `M : Matrix (Fin n) (Fin n) ℤ` with `d = M.det ≠ 0` and `D = d.natAbs`,
   characterize `u ∈ Set.range (M.mulVec)` by `∀ i, d ∣ (M.adjugate.mulVec u) i`, rewrite the
   indicator via finite Fourier orthogonality over `q : Fin n → Fin D`, interchange sums by
   absolute summability, and take the real part.
-/

namespace OMA.P_mo_484259

open Filter Topology

lemma summable_inv_one_add_sq_int : Summable (fun u : ℤ => (1 : ℝ) / (1 + (u : ℝ) ^ 2)) := by
  have hnat : Summable (fun k : ℕ => (1 : ℝ) / (1 + (k : ℝ) ^ 2)) := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
      ((Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).comp_injective
        (fun a b h => Nat.succ_injective h))
    have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) ^ 2 := by positivity
    exact one_div_le_one_div_of_le hk (by linarith)
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨hnat, ?_⟩
  simpa using hnat

lemma summable_inv_pi_one_add_sq_int :
    Summable (fun u : ℤ => (1 : ℝ) / (Real.pi * (1 + (u : ℝ) ^ 2))) := by
  have h : (fun u : ℤ => (1 : ℝ) / (Real.pi * (1 + (u : ℝ) ^ 2))) =
      fun u : ℤ => Real.pi⁻¹ * ((1 : ℝ) / (1 + (u : ℝ) ^ 2)) := by
    ext u; field_simp [Real.pi_pos.ne']
  rw [h]
  exact summable_inv_one_add_sq_int.mul_left _

lemma fourierCoeff_cosh_div_sinh (u : ℤ) [Fact (0 < (1 : ℝ))] :
    fourierCoeff
      (AddCircle.liftIco (1 : ℝ) 0
        (fun t : ℝ => ((Real.cosh (Real.pi * (1 - 2 * t)) / Real.sinh Real.pi : ℝ) : ℂ))) u =
    1 / (Real.pi * (1 + (u : ℂ) ^ 2)) := by
  let g₀ : ℝ → ℂ :=
    fun t => ((Real.cosh (Real.pi * (1 - 2 * t)) / Real.sinh Real.pi : ℝ) : ℂ)
  rw [fourierCoeff_liftIco_eq, fourierCoeffOn_eq_integral]
  simp only [smul_eq_mul]
  rw [sub_zero, zero_add, one_div_one, one_smul]
  have hint_eq :
      (∫ t in (0 : ℝ)..1, fourier (T := (1 : ℝ)) (-u) (t : AddCircle (1 : ℝ)) * g₀ t) =
      (1 / ((2 : ℂ) * (Real.sinh Real.pi : ℂ))) *
        ((∫ t in (0 : ℝ)..1,
            Complex.exp (Real.pi + (-2 * Real.pi * (1 + Complex.I * u)) * t)) +
         (∫ t in (0 : ℝ)..1,
            Complex.exp (-Real.pi + (2 * Real.pi * (1 - Complex.I * u)) * t))) := by
    have hsinh_ne : (Real.sinh Real.pi : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sinh_pos_iff.mpr Real.pi_pos).ne'
    let c₁ : ℂ := -2 * Real.pi * (1 + Complex.I * u)
    let c₂ : ℂ := 2 * Real.pi * (1 - Complex.I * u)
    have hcont1 : Continuous (fun t : ℝ => Complex.exp (Real.pi + c₁ * t)) := by fun_prop
    have hcont2 : Continuous (fun t : ℝ => Complex.exp (-Real.pi + c₂ * t)) := by fun_prop
    rw [← intervalIntegral.integral_add (hcont1.intervalIntegrable 0 1) (hcont2.intervalIntegrable 0 1),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [fourier_coe_apply]
    simp only [g₀, Real.cosh_eq, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add,
      Complex.ofReal_exp, Complex.ofReal_ofNat, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_neg, Int.cast_neg, div_one]
    have hexp :
        Complex.exp (2 * Real.pi * Complex.I * (-u : ℂ) * t) *
          (Complex.exp (Real.pi * (1 - 2 * t)) + Complex.exp (-(Real.pi * (1 - 2 * t)))) =
        Complex.exp (Real.pi + c₁ * t) + Complex.exp (-Real.pi + c₂ * t) := by
      rw [mul_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1 <;> congr 1 <;> simp only [c₁, c₂] <;> ring
    calc
      Complex.exp (2 * Real.pi * Complex.I * (-u : ℂ) * t) *
          ((Complex.exp (Real.pi * (1 - 2 * t)) + Complex.exp (-(Real.pi * (1 - 2 * t)))) / 2 /
            Real.sinh Real.pi)
        = (1 / ((2 : ℂ) * Real.sinh Real.pi)) *
            (Complex.exp (2 * Real.pi * Complex.I * (-u : ℂ) * t) *
              (Complex.exp (Real.pi * (1 - 2 * t)) +
                Complex.exp (-(Real.pi * (1 - 2 * t))))) := by ring
      _ = (1 / ((2 : ℂ) * Real.sinh Real.pi)) *
            (Complex.exp (Real.pi + c₁ * t) + Complex.exp (-Real.pi + c₂ * t)) := by
          rw [hexp]
  change (∫ t in (0 : ℝ)..1, fourier (T := (1 : ℝ)) (-u) (t : AddCircle (1 : ℝ)) * g₀ t) = _
  rw [hint_eq]
  let c₁ : ℂ := -2 * Real.pi * (1 + Complex.I * u)
  let c₂ : ℂ := 2 * Real.pi * (1 - Complex.I * u)
  have hc1_ne : c₁ ≠ 0 := by
    intro h
    have h1 : (1 + Complex.I * (u : ℂ)) = 0 := by
      have h2pi : (-2 * (Real.pi : ℂ)) ≠ 0 := by
        exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
      exact (mul_eq_zero.mp h).resolve_left h2pi
    have hre := congrArg Complex.re h1
    simp at hre
  have hc2_ne : c₂ ≠ 0 := by
    intro h
    have h1 : (1 - Complex.I * (u : ℂ)) = 0 := by
      have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := by
        exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
      exact (mul_eq_zero.mp h).resolve_left h2pi
    have hre := congrArg Complex.re h1
    simp at hre
  have hi1 :
      (∫ t in (0 : ℝ)..1, Complex.exp (Real.pi + c₁ * t)) =
      (Complex.exp (-Real.pi) - Complex.exp Real.pi) / c₁ := by
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ => Complex.exp (Real.pi + c₁ * x) / c₁)
          (Complex.exp (Real.pi + c₁ * t)) t := by
      intro t _
      have hd : HasDerivAt (fun x : ℝ => (Real.pi : ℂ) + c₁ * (x : ℂ)) c₁ t := by
        simpa using ((Complex.ofRealCLM.hasDerivAt).const_mul c₁).const_add (Real.pi : ℂ)
      have hcomp := (Complex.hasDerivAt_exp _).comp t hd
      exact (hcomp.div_const c₁).congr_deriv (mul_div_cancel_right₀ _ hc1_ne)
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun t : ℝ => Complex.exp (Real.pi + c₁ * t)).intervalIntegrable 0 1)
    rw [hint]
    have h1_eq : Complex.exp (Real.pi + c₁ * ((1 : ℝ) : ℂ)) = Complex.exp (-Real.pi) := by
      have hexp_eq : (Real.pi : ℂ) + c₁ * ((1 : ℝ) : ℂ) =
          (-Real.pi : ℂ) + ((-u : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        simp only [c₁, Complex.ofReal_one, mul_one, Int.cast_neg]
        ring
      rw [hexp_eq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    simp only [Complex.ofReal_zero, mul_zero, add_zero, h1_eq]
    rw [← sub_div]
  have hi2 :
      (∫ t in (0 : ℝ)..1, Complex.exp (-Real.pi + c₂ * t)) =
      (Complex.exp Real.pi - Complex.exp (-Real.pi)) / c₂ := by
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ => Complex.exp (-Real.pi + c₂ * x) / c₂)
          (Complex.exp (-Real.pi + c₂ * t)) t := by
      intro t _
      have hd : HasDerivAt (fun x : ℝ => (-Real.pi : ℂ) + c₂ * (x : ℂ)) c₂ t := by
        simpa using ((Complex.ofRealCLM.hasDerivAt).const_mul c₂).const_add (-Real.pi : ℂ)
      have hcomp := (Complex.hasDerivAt_exp _).comp t hd
      exact (hcomp.div_const c₂).congr_deriv (mul_div_cancel_right₀ _ hc2_ne)
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun t : ℝ => Complex.exp (-Real.pi + c₂ * t)).intervalIntegrable 0 1)
    rw [hint]
    have h1_eq : Complex.exp (-Real.pi + c₂ * ((1 : ℝ) : ℂ)) = Complex.exp Real.pi := by
      have hexp_eq : (-Real.pi : ℂ) + c₂ * ((1 : ℝ) : ℂ) =
          (Real.pi : ℂ) + ((-u : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        simp only [c₂, Complex.ofReal_one, mul_one, Int.cast_neg]
        ring
      rw [hexp_eq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    simp only [Complex.ofReal_zero, mul_zero, add_zero, h1_eq]
    rw [← sub_div]
  rw [hi1, hi2]
  have hsinh_ne : (Real.sinh Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sinh_pos_iff.mpr Real.pi_pos).ne'
  have hsinh_eq : (Complex.exp Real.pi - Complex.exp (-Real.pi)) = 2 * (Real.sinh Real.pi : ℂ) := by
    rw [Real.sinh_eq]
    push_cast
    ring
  have hsinh_neg : (Complex.exp (-Real.pi) - Complex.exp Real.pi) = -(2 * (Real.sinh Real.pi : ℂ)) := by
    linear_combination -hsinh_eq
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hu_sq : (1 + (u : ℂ) ^ 2) ≠ 0 := by
    have hpos : (0 : ℝ) < 1 + (u : ℝ) ^ 2 := by positivity
    exact_mod_cast hpos.ne'
  rw [hsinh_eq, hsinh_neg]
  field_simp [hc1_ne, hc2_ne, hsinh_ne, hpi_ne, hu_sq]
  simp only [c₁, c₂]
  ring_nf
  rw [Complex.I_sq]
  ring

lemma hasSum_fourier_cauchy (x : ℝ) :
    HasSum
      (fun u : ℤ => Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) * (x : ℂ)) /
        (Real.pi * (1 + (u : ℂ) ^ 2)))
      (((Real.cosh (Real.pi * (1 - 2 * Int.fract x)) / Real.sinh Real.pi : ℝ) : ℂ)) := by
  have : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  let g₀ : ℝ → ℂ :=
    fun t => ((Real.cosh (Real.pi * (1 - 2 * t)) / Real.sinh Real.pi : ℝ) : ℂ)
  have hg0_eq : g₀ 0 = g₀ 1 := by
    simp only [g₀, mul_zero, sub_zero, mul_one]
    congr 2
    rw [show Real.pi * (1 - 2 : ℝ) = -Real.pi by ring, Real.cosh_neg]
  have hg0_cont : Continuous g₀ := by fun_prop
  let g : C(AddCircle (1 : ℝ), ℂ) :=
    ⟨AddCircle.liftIco (1 : ℝ) 0 g₀, AddCircle.liftIco_zero_continuous hg0_eq hg0_cont.continuousOn⟩
  have hsumm : Summable (fourierCoeff g) := by
    have hcoeff : fourierCoeff g = fun u : ℤ => 1 / (Real.pi * (1 + (u : ℂ) ^ 2)) := by
      ext u
      exact fourierCoeff_cosh_div_sinh u
    rw [hcoeff]
    refine Summable.of_norm ?_
    have hnorm : (fun u : ℤ => ‖(1 : ℂ) / (Real.pi * (1 + (u : ℂ) ^ 2))‖) =
        fun u : ℤ => (1 : ℝ) / (Real.pi * (1 + (u : ℝ) ^ 2)) := by
      ext u
      rw [norm_div, norm_one]
      have hpos : 0 < Real.pi * (1 + (u : ℝ) ^ 2) := by positivity
      have hcoe : (Real.pi * (1 + (u : ℂ) ^ 2)) = ((Real.pi * (1 + (u : ℝ) ^ 2) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hcoe, Complex.norm_real, Real.norm_of_nonneg hpos.le]
    rw [hnorm]
    exact summable_inv_pi_one_add_sq_int
  have hs := has_pointwise_sum_fourier_series_of_summable hsumm (x : AddCircle (1 : ℝ))
  have hval : g (x : AddCircle (1 : ℝ)) = g₀ (Int.fract x) := by
    have hcoe : (x : AddCircle (1 : ℝ)) = ((Int.fract x : ℝ) : AddCircle (1 : ℝ)) := by
      rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
      exact ⟨⌊x⌋, by rw [zsmul_eq_mul, mul_one, Int.fract]; ring⟩
    rw [hcoe]
    change AddCircle.liftIco (1 : ℝ) 0 g₀ ↑(Int.fract x) = g₀ (Int.fract x)
    exact AddCircle.liftIco_zero_coe_apply ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
  rw [hval] at hs
  refine hs.congr_fun fun u => ?_
  have hc := fourierCoeff_cosh_div_sinh u
  change fourierCoeff g u = 1 / (Real.pi * (1 + (u : ℂ) ^ 2)) at hc
  rw [hc, smul_eq_mul, fourier_coe_apply, Complex.ofReal_one, div_one]
  ring

private def splitFin (n : ℕ) : (Fin (n + 1) → ℤ) ≃ ℤ × (Fin n → ℤ) where
  toFun := fun u => (u 0, fun j => u j.succ)
  invFun := fun p => Fin.cons p.1 p.2
  left_inv := fun u => by ext i; refine Fin.cases rfl (fun _ => rfl) i
  right_inv := fun p => by ext <;> rfl

lemma summable_prod_cauchy (n : ℕ) :
    Summable (fun u : Fin n → ℤ =>
      ∏ j : Fin n, (1 : ℝ) / (Real.pi * (1 + (u j : ℝ) ^ 2))) := by
  induction n with
  | zero => exact Summable.of_finite
  | succ n ih =>
    have h1 : Summable (fun p : ℤ × (Fin n → ℤ) =>
        ((1 : ℝ) / (Real.pi * (1 + (p.1 : ℝ) ^ 2))) *
        (∏ j : Fin n, (1 : ℝ) / (Real.pi * (1 + (p.2 j : ℝ) ^ 2)))) :=
      Summable.mul_of_nonneg
        (f := fun u₀ : ℤ => (1 : ℝ) / (Real.pi * (1 + (u₀ : ℝ) ^ 2)))
        (g := fun u' : Fin n → ℤ => ∏ j : Fin n, (1 : ℝ) / (Real.pi * (1 + (u' j : ℝ) ^ 2)))
        summable_inv_pi_one_add_sq_int ih
        (fun _ => by positivity) (fun _ => Finset.prod_nonneg fun _ _ => by positivity)
    rw [← (splitFin n).symm.summable_iff]
    convert h1 using 1
    ext ⟨u₀, u'⟩
    rw [Function.comp_apply, Fin.prod_univ_succ]
    rfl

lemma tsum_prod_fourier_cauchy (n : ℕ) (θ : Fin n → ℝ) :
    (∑' u : Fin n → ℤ,
      ∏ j : Fin n,
        Complex.exp (2 * Real.pi * Complex.I * (u j : ℂ) * (θ j : ℂ)) /
          (Real.pi * (1 + (u j : ℂ) ^ 2))) =
    ∏ j : Fin n,
      ((Real.cosh (Real.pi * (1 - 2 * Int.fract (θ j))) / Real.sinh Real.pi : ℝ) : ℂ) := by
  induction n with
  | zero =>
    rw [tsum_fintype, Fintype.sum_unique]
    simp
  | succ n ih =>
    rw [← (splitFin n).symm.tsum_eq]
    have heq : (fun p : ℤ × (Fin n → ℤ) =>
        ∏ j : Fin (n + 1),
          Complex.exp (2 * Real.pi * Complex.I * ((splitFin n).symm p j : ℂ) * (θ j : ℂ)) /
            (Real.pi * (1 + ((splitFin n).symm p j : ℂ) ^ 2))) =
        fun p : ℤ × (Fin n → ℤ) =>
          (Complex.exp (2 * Real.pi * Complex.I * (p.1 : ℂ) * (θ 0 : ℂ)) /
            (Real.pi * (1 + (p.1 : ℂ) ^ 2))) *
          (∏ j : Fin n,
            Complex.exp (2 * Real.pi * Complex.I * (p.2 j : ℂ) * (θ j.succ : ℂ)) /
              (Real.pi * (1 + (p.2 j : ℂ) ^ 2))) := by
      ext ⟨u₀, u'⟩
      rw [Fin.prod_univ_succ]
      rfl
    rw [heq]
    have hs1 : Summable (fun u₀ : ℤ =>
        Complex.exp (2 * Real.pi * Complex.I * (u₀ : ℂ) * (θ 0 : ℂ)) /
          (Real.pi * (1 + (u₀ : ℂ) ^ 2))) :=
      (hasSum_fourier_cauchy (θ 0)).summable
    have hs1_norm : Summable (fun u₀ : ℤ =>
        ‖Complex.exp (2 * Real.pi * Complex.I * (u₀ : ℂ) * (θ 0 : ℂ)) /
          (Real.pi * (1 + (u₀ : ℂ) ^ 2))‖) := by
      have hnorm : (fun u₀ : ℤ =>
          ‖Complex.exp (2 * Real.pi * Complex.I * (u₀ : ℂ) * (θ 0 : ℂ)) /
            (Real.pi * (1 + (u₀ : ℂ) ^ 2))‖) =
          fun u₀ : ℤ => (1 : ℝ) / (Real.pi * (1 + (u₀ : ℝ) ^ 2)) := by
        ext u₀
        rw [norm_div]
        have hexp_eq : 2 * (Real.pi : ℂ) * Complex.I * (u₀ : ℂ) * (θ 0 : ℂ) =
            ((2 * Real.pi * (u₀ : ℝ) * θ 0 : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [hexp_eq, Complex.norm_exp_ofReal_mul_I]
        have hpos : 0 < Real.pi * (1 + (u₀ : ℝ) ^ 2) := by positivity
        have hcoe : (Real.pi * (1 + (u₀ : ℂ) ^ 2)) =
            ((Real.pi * (1 + (u₀ : ℝ) ^ 2) : ℝ) : ℂ) := by push_cast; rfl
        rw [hcoe, Complex.norm_real, Real.norm_of_nonneg hpos.le]
      rw [hnorm]
      exact summable_inv_pi_one_add_sq_int
    have hs2_norm : Summable (fun u' : Fin n → ℤ =>
        ‖∏ j : Fin n,
          Complex.exp (2 * Real.pi * Complex.I * (u' j : ℂ) * (θ j.succ : ℂ)) /
            (Real.pi * (1 + (u' j : ℂ) ^ 2))‖) := by
      have hnorm : (fun u' : Fin n → ℤ =>
          ‖∏ j : Fin n,
            Complex.exp (2 * Real.pi * Complex.I * (u' j : ℂ) * (θ j.succ : ℂ)) /
              (Real.pi * (1 + (u' j : ℂ) ^ 2))‖) =
          fun u' : Fin n → ℤ => ∏ j : Fin n, (1 : ℝ) / (Real.pi * (1 + (u' j : ℝ) ^ 2)) := by
        ext u'
        rw [norm_prod]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [norm_div]
        have hexp_eq : 2 * (Real.pi : ℂ) * Complex.I * (u' j : ℂ) * (θ j.succ : ℂ) =
            ((2 * Real.pi * (u' j : ℝ) * θ j.succ : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [hexp_eq, Complex.norm_exp_ofReal_mul_I]
        have hpos : 0 < Real.pi * (1 + (u' j : ℝ) ^ 2) := by positivity
        have hcoe : (Real.pi * (1 + (u' j : ℂ) ^ 2)) =
            ((Real.pi * (1 + (u' j : ℝ) ^ 2) : ℝ) : ℂ) := by push_cast; rfl
        rw [hcoe, Complex.norm_real, Real.norm_of_nonneg hpos.le]
      rw [hnorm]
      exact summable_prod_cauchy n
    have hs2 : Summable (fun u' : Fin n → ℤ =>
        ∏ j : Fin n,
          Complex.exp (2 * Real.pi * Complex.I * (u' j : ℂ) * (θ j.succ : ℂ)) /
            (Real.pi * (1 + (u' j : ℂ) ^ 2))) := hs2_norm.of_norm
    have hprod := summable_mul_of_summable_norm hs1_norm hs2_norm
    rw [← hs1.tsum_mul_tsum hs2 hprod, Fin.prod_univ_succ, (hasSum_fourier_cauchy (θ 0)).tsum_eq,
      ih (fun j => θ j.succ)]

lemma geom_root_unity_sum {D : ℕ} (hD : 0 < D) (d v : ℤ) (hd : d.natAbs = D) :
    (∑ r : Fin D, Complex.exp (2 * Real.pi * Complex.I * ((r : ℕ) : ℂ) * (v : ℂ) / (d : ℂ))) =
    if d ∣ v then (D : ℂ) else 0 := by
  have hd_ne : (d : ℂ) ≠ 0 := by
    intro h0
    have h0' : d = 0 := Int.cast_eq_zero.mp h0
    subst h0'
    simp at hd
    omega
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (v : ℂ) / (d : ℂ))
  have hsum_eq :
      (∑ r : Fin D, Complex.exp (2 * Real.pi * Complex.I * ((r : ℕ) : ℂ) * (v : ℂ) / (d : ℂ))) =
      ∑ r ∈ Finset.range D, ζ ^ r := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [ζ, ← Complex.exp_nat_mul]
    congr 1
    ring
  rw [hsum_eq]
  by_cases hdiv : d ∣ v
  · rw [if_pos hdiv]
    obtain ⟨m, rfl⟩ := hdiv
    have hζ1 : ζ = 1 := by
      simp only [ζ]
      have harg : 2 * (Real.pi : ℂ) * Complex.I * ((d * m : ℤ) : ℂ) / (d : ℂ) =
          (m : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp [hd_ne]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    simp [hζ1]
  · rw [if_neg hdiv]
    have hζ_ne1 : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨m, hm⟩ := h1
      have h2piI : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 := by
        simp [Real.pi_pos.ne', Complex.I_ne_zero]
      have hvd : (v : ℂ) / (d : ℂ) = (m : ℂ) := by
        have hm' : (v : ℂ) / (d : ℂ) * (2 * Real.pi * Complex.I) =
            (m : ℂ) * (2 * Real.pi * Complex.I) := by
          linear_combination hm
        exact mul_right_cancel₀ h2piI hm'
      have hvm : (v : ℂ) = ((d * m : ℤ) : ℂ) := by
        push_cast
        rw [← hvd]
        field_simp [hd_ne]
      exact hdiv ⟨m, Int.cast_injective hvm⟩
    rw [geom_sum_eq hζ_ne1]
    have hζD : ζ ^ D = 1 := by
      simp only [ζ, ← Complex.exp_nat_mul]
      rcases Int.natAbs_eq d with hpos | hneg
      · have hDc : (D : ℂ) = (d : ℂ) := by
          have : (D : ℤ) = d := by omega
          exact_mod_cast this
        have harg : (D : ℂ) * (2 * Real.pi * Complex.I * (v : ℂ) / (d : ℂ)) =
            (v : ℂ) * (2 * Real.pi * Complex.I) := by
          rw [hDc]
          field_simp [hd_ne]
        rw [harg, Complex.exp_int_mul_two_pi_mul_I]
      · have hDc : (D : ℂ) = -(d : ℂ) := by
          have : (D : ℤ) = -d := by omega
          exact_mod_cast this
        have harg : (D : ℂ) * (2 * Real.pi * Complex.I * (v : ℂ) / (d : ℂ)) =
            ((-v : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          rw [hDc]
          push_cast
          field_simp [hd_ne]
        rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    rw [hζD, sub_self, zero_div]

end OMA.P_mo_484259

open OMA.P_mo_484259

theorem OMA.solution : type_of% @OMA.S_mo_484259.main := by
  intro n M hdet
  classical
  let D : ℕ := M.det.natAbs
  have hD_pos : 0 < D := Int.natAbs_pos.mpr hdet
  have hDc_ne : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  have hdc_ne : (M.det : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hdet
  let T : (Fin n → ℤ) → (Fin n → ℤ) := fun k j => ∑ i : Fin n, M j i * k i
  have hT_mulVec : ∀ k : Fin n → ℤ, T k = M.mulVec k := fun k => rfl
  have hT_inj : Function.Injective T := by
    intro k₁ k₂ hk
    have hmul : M.adjugate.mulVec (M.mulVec k₁) = M.adjugate.mulVec (M.mulVec k₂) :=
      congrArg M.adjugate.mulVec hk
    simp only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
      Matrix.one_mulVec] at hmul
    ext i
    exact mul_left_cancel₀ hdet (congrFun hmul i)
  have hmem_range : ∀ u : Fin n → ℤ, u ∈ Set.range T ↔ ∀ i : Fin n, M.det ∣ M.adjugate.mulVec u i := by
    intro u
    constructor
    · rintro ⟨k, rfl⟩ i
      have hmul : M.adjugate.mulVec (M.mulVec k) = M.det • k := by
        rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
      rw [hT_mulVec, hmul]
      exact dvd_mul_right M.det (k i)
    · intro hdvd
      choose k hk using hdvd
      refine ⟨k, ?_⟩
      have hvk : M.adjugate.mulVec u = M.det • k := by
        ext i; exact hk i
      have hmul := congrArg M.mulVec hvk
      rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.mulVec_smul] at hmul
      ext j
      exact mul_left_cancel₀ hdet (congrFun hmul j).symm
  let w : (Fin n → ℤ) → ℝ := fun u => ∏ j : Fin n, (1 : ℝ) / (Real.pi * (1 + (u j : ℝ) ^ 2))
  have hw_summ : Summable w := summable_prod_cauchy n
  have hLHS_real :
      (1 / Real.pi ^ n) *
        (∑' k : Fin n → ℤ,
          ∏ j : Fin n, 1 / (1 + (∑ i : Fin n, (M j i : ℝ) * (k i : ℝ)) ^ 2)) =
      ∑' u : Fin n → ℤ, if u ∈ Set.range T then w u else 0 := by
    have hpi_prod : ∀ k : Fin n → ℤ,
        (1 / Real.pi ^ n) *
          (∏ j : Fin n, (1 : ℝ) / (1 + (∑ i : Fin n, (M j i : ℝ) * (k i : ℝ)) ^ 2)) =
        w (T k) := by
      intro k
      have hpi1 : (1 / Real.pi ^ n) = ∏ _j : Fin n, (1 : ℝ) / Real.pi := by
        simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_div]
      rw [hpi1, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp only [T, Int.cast_sum, Int.cast_mul]
      field_simp [Real.pi_pos.ne']
    rw [← tsum_mul_left]
    simp_rw [hpi_prod]
    have hwT : Summable (fun k => w (T k)) := hw_summ.comp_injective hT_inj
    rw [← tsum_range (f := w) (g := T) hT_inj]
    rw [tsum_subtype (Set.range T) w]
    refine tsum_congr fun u => Set.indicator_apply (Set.range T) w u
  let wC : (Fin n → ℤ) → ℂ := fun u => (w u : ℂ)
  have hLHS_complex :
      ((∑' u : Fin n → ℤ, if u ∈ Set.range T then w u else 0 : ℝ) : ℂ) =
      ∑' u : Fin n → ℤ, if u ∈ Set.range T then wC u else 0 := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun u => ?_
    split_ifs <;> simp [wC]
  have hind : ∀ u : Fin n → ℤ,
      (if u ∈ Set.range T then (1 : ℂ) else 0) =
      (1 / (D : ℂ) ^ n) * ∑ q : Fin n → Fin D,
        ∏ j : Fin n, Complex.exp (2 * Real.pi * Complex.I * (u j : ℂ) *
          (((∑ i : Fin n, (M.adjugate i j : ℝ) * ((q i : ℕ) : ℝ)) / (M.det : ℝ) : ℝ) : ℂ)) := by
    intro u
    have hprod_sum :
        (∑ q : Fin n → Fin D,
          ∏ j : Fin n, Complex.exp (2 * Real.pi * Complex.I * (u j : ℂ) *
            (((∑ i : Fin n, (M.adjugate i j : ℝ) * ((q i : ℕ) : ℝ)) / (M.det : ℝ) : ℝ) : ℂ))) =
        ∏ i : Fin n, ∑ r : Fin D,
          Complex.exp (2 * Real.pi * Complex.I * ((r : ℕ) : ℂ) *
            ((M.adjugate.mulVec u i : ℤ) : ℂ) / (M.det : ℂ)) := by
      have hterm_eq : ∀ q : Fin n → Fin D,
          (∏ j : Fin n, Complex.exp (2 * Real.pi * Complex.I * (u j : ℂ) *
            (((∑ i : Fin n, (M.adjugate i j : ℝ) * ((q i : ℕ) : ℝ)) / (M.det : ℝ) : ℝ) : ℂ))) =
          ∏ i : Fin n,
            Complex.exp (2 * Real.pi * Complex.I * ((q i : ℕ) : ℂ) *
              ((M.adjugate.mulVec u i : ℤ) : ℂ) / (M.det : ℂ)) := by
        intro q
        rw [← Complex.exp_sum, ← Complex.exp_sum]
        congr 1
        simp only [Matrix.mulVec, dotProduct]
        have hdet_coe : (((M.det : ℤ) : ℝ) : ℂ) = (M.det : ℂ) := Complex.ofReal_intCast M.det
        set dc : ℂ := (M.det : ℂ)
        simp only [Complex.ofReal_div, hdet_coe]
        push_cast
        simp_rw [mul_div_assoc', Finset.mul_sum, Finset.sum_div]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring
      simp_rw [hterm_eq]
      exact (Fintype.prod_sum (fun i (r : Fin D) =>
        Complex.exp (2 * Real.pi * Complex.I * ((r : ℕ) : ℂ) *
          ((M.adjugate.mulVec u i : ℤ) : ℂ) / (M.det : ℂ)))).symm
    rw [hprod_sum]
    simp_rw [geom_root_unity_sum hD_pos M.det _ rfl]
    by_cases hu : u ∈ Set.range T
    · rw [if_pos hu]
      have hdvd := (hmem_range u).mp hu
      have hprod_D : (∏ i : Fin n, if M.det ∣ M.adjugate.mulVec u i then (D : ℂ) else 0) =
          (D : ℂ) ^ n := by
        simp [hdvd, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hprod_D, one_div, inv_mul_cancel₀ (pow_ne_zero n hDc_ne)]
    · rw [if_neg hu]
      have hnot : ∃ i : Fin n, ¬ M.det ∣ M.adjugate.mulVec u i := by
        by_contra hall
        push Not at hall
        exact hu ((hmem_range u).mpr hall)
      obtain ⟨i₀, hi₀⟩ := hnot
      have hprod_zero :
          (∏ i : Fin n, if M.det ∣ M.adjugate.mulVec u i then (D : ℂ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
      rw [hprod_zero, mul_zero]
  have hsum_swap :
      (∑' u : Fin n → ℤ, if u ∈ Set.range T then wC u else 0) =
      (1 / (D : ℂ) ^ n) * ∑ q : Fin n → Fin D,
        ∑' u : Fin n → ℤ,
          ∏ j : Fin n,
            Complex.exp (2 * Real.pi * Complex.I * (u j : ℂ) *
              (((∑ i : Fin n, (M.adjugate i j : ℝ) * ((q i : ℕ) : ℝ)) / (M.det : ℝ) : ℝ) : ℂ)) /
              (Real.pi * (1 + (u j : ℂ) ^ 2)) := by
    have hrew : (fun u : Fin n → ℤ => if u ∈ Set.range T then wC u else 0) =
        fun u : Fin n → ℤ =>
          (1 / (D : ℂ) ^ n) * ∑ q : Fin n → Fin D,
            ∏ j : Fin n,
              Complex.exp (2 * Real.pi * Complex.I * (u j : ℂ) *
                (((∑ i : Fin n, (M.adjugate i j : ℝ) * ((q i : ℕ) : ℝ)) / (M.det : ℝ) : ℝ) : ℂ)) /
                (Real.pi * (1 + (u j : ℂ) ^ 2)) := by
      ext u
      have h1 : (if u ∈ Set.range T then wC u else 0) =
          wC u * (if u ∈ Set.range T then (1 : ℂ) else 0) := by
        split_ifs <;> simp
      rw [h1, hind u, mul_left_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun q _ => ?_
      have hw_coe : wC u = ∏ j : Fin n, ((1 : ℂ) / (Real.pi * (1 + (u j : ℂ) ^ 2))) := by
        simp only [wC, w, Complex.ofReal_prod, Complex.ofReal_div, Complex.ofReal_one,
          Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_intCast]
      rw [hw_coe, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      ring
    rw [hrew, tsum_mul_left]
    congr 1
    refine (hasSum_sum fun q _ => ?_).tsum_eq
    refine Summable.hasSum (Summable.of_norm_bounded hw_summ fun u => ?_)
    rw [norm_prod]
    refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j _ => ?_
    rw [norm_div]
    have hexp_eq :
        2 * (Real.pi : ℂ) * Complex.I * (u j : ℂ) *
          (((∑ i : Fin n, (M.adjugate i j : ℝ) * ((q i : ℕ) : ℝ)) / (M.det : ℝ) : ℝ) : ℂ) =
        ((2 * Real.pi * (u j : ℝ) *
          ((∑ i : Fin n, (M.adjugate i j : ℝ) * ((q i : ℕ) : ℝ)) / (M.det : ℝ)) : ℝ) : ℂ) *
          Complex.I := by
      push_cast; ring
    rw [hexp_eq, Complex.norm_exp_ofReal_mul_I]
    have hpos : 0 < Real.pi * (1 + (u j : ℝ) ^ 2) := by positivity
    have hcoe : (Real.pi * (1 + (u j : ℂ) ^ 2)) =
        ((Real.pi * (1 + (u j : ℝ) ^ 2) : ℝ) : ℂ) := by push_cast; rfl
    rw [hcoe, Complex.norm_real, Real.norm_of_nonneg hpos.le]
  have hcomplex_eq :
      ((∑' u : Fin n → ℤ, if u ∈ Set.range T then w u else 0 : ℝ) : ℂ) =
      ((1 / (D : ℝ) ^ n *
        ∑ q : Fin n → Fin D,
          ∏ j : Fin n,
            Real.cosh
              (Real.pi * (1 - 2 * Int.fract
                ((∑ i : Fin n, (M.adjugate i j : ℝ) * ((q i : ℕ) : ℝ)) / (M.det : ℝ)))) /
              Real.sinh Real.pi : ℝ) : ℂ) := by
    rw [hLHS_complex, hsum_swap]
    have hq_eq : ∀ q : Fin n → Fin D,
        (∑' u : Fin n → ℤ,
          ∏ j : Fin n,
            Complex.exp (2 * Real.pi * Complex.I * (u j : ℂ) *
              (((∑ i : Fin n, (M.adjugate i j : ℝ) * ((q i : ℕ) : ℝ)) / (M.det : ℝ) : ℝ) : ℂ)) /
              (Real.pi * (1 + (u j : ℂ) ^ 2))) =
        ∏ j : Fin n,
          ((Real.cosh
              (Real.pi * (1 - 2 * Int.fract
                ((∑ i : Fin n, (M.adjugate i j : ℝ) * ((q i : ℕ) : ℝ)) / (M.det : ℝ)))) /
              Real.sinh Real.pi : ℝ) : ℂ) := fun q =>
      tsum_prod_fourier_cauchy n _
    simp_rw [hq_eq]
    push_cast
    rfl
  rw [hLHS_real]
  exact Complex.ofReal_injective hcomplex_eq
