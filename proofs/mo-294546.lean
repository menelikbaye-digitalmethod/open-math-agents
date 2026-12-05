import OMAStatements.S_mo_294546

open Matrix OMA.S_mo_294546

/-!
## Part 1: Circle (`S¹`) Fourier Derivative-to-Multiplier, Parseval, and Sobolev Equivalence
-/

private lemma hasDerivAt_exp_fourier (n : ℤ) (θ : ℝ) :
    HasDerivAt (fun t : ℝ => Complex.exp (2 * Real.pi * Complex.I * n * t))
      ((2 * Real.pi * Complex.I * n) * Complex.exp (2 * Real.pi * Complex.I * n * θ)) θ := by
  have h1 : HasDerivAt (fun t : ℝ => (2 * Real.pi * Complex.I * (n : ℂ)) * (t : ℂ))
      (2 * Real.pi * Complex.I * (n : ℂ)) θ := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (2 * Real.pi * Complex.I * (n : ℂ))
  simpa [mul_comm] using h1.cexp

private lemma hasDerivAt_sum_trig (S : Finset ℤ) (a : ℤ → ℂ) (θ : ℝ) :
    HasDerivAt (fun t : ℝ => ∑ n ∈ S, a n * Complex.exp (2 * Real.pi * Complex.I * n * t))
      (∑ n ∈ S, (2 * Real.pi * Complex.I * n) * a n * Complex.exp (2 * Real.pi * Complex.I * n * θ)) θ := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa using hasDerivAt_const θ (0 : ℂ)
  | @insert m S hm ih =>
    have hterm : HasDerivAt (fun t : ℝ => a m * Complex.exp (2 * Real.pi * Complex.I * m * t))
        ((2 * Real.pi * Complex.I * m) * a m * Complex.exp (2 * Real.pi * Complex.I * m * θ)) θ := by
      have h := (hasDerivAt_exp_fourier m θ).const_mul (a m)
      simpa [mul_assoc, mul_left_comm, mul_comm] using h
    have hadd := hterm.fun_add ih
    simpa [Finset.sum_insert hm] using hadd

private lemma iteratedDeriv_trigPoly (S : Finset ℤ) (c : ℤ → ℂ) (k : ℕ) :
    iteratedDeriv k (trigPoly S c) =
      fun θ : ℝ => ∑ n ∈ S, (2 * Real.pi * Complex.I * n) ^ k * c n *
        Complex.exp (2 * Real.pi * Complex.I * n * θ) := by
  induction k with
  | zero =>
    ext θ
    simp [iteratedDeriv_zero, trigPoly]
  | succ k ih =>
    ext θ
    rw [iteratedDeriv_succ, ih]
    have hd := hasDerivAt_sum_trig S (fun n => (2 * Real.pi * Complex.I * n) ^ k * c n) θ
    rw [hd.deriv]
    refine Finset.sum_congr rfl fun n _ => ?_
    ring

private lemma integral_exp_fourier (m : ℤ) :
    (∫ θ in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * m * θ)) =
      if m = 0 then 1 else 0 := by
  split_ifs with hm
  · simp [hm]
  · set a : ℂ := 2 * Real.pi * Complex.I * m
    have ha : a ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero) ?_
      · exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      · exact Int.cast_ne_zero.mpr hm
    let F : ℝ → ℂ := fun θ => a⁻¹ * Complex.exp (a * θ)
    have hF : ∀ θ ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (Complex.exp (a * θ)) θ := by
      intro θ _
      have h := (hasDerivAt_exp_fourier m θ).const_mul a⁻¹
      have heq : a⁻¹ * (a * Complex.exp (a * θ)) = Complex.exp (a * θ) := by
        rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]
      rw [← heq]
      exact h
    have hint : IntervalIntegrable (fun θ : ℝ => Complex.exp (a * θ)) MeasureTheory.volume 0 1 :=
      (by fun_prop : Continuous fun θ : ℝ => Complex.exp (a * θ)).intervalIntegrable 0 1
    have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint
    have h1 : Complex.exp (a * 1) = 1 := by
      have heq : a * 1 = (m : ℂ) * (2 * Real.pi * Complex.I) := by
        simp [a]; ring
      rw [heq]
      exact Complex.exp_int_mul_two_pi_mul_I m
    have h0 : Complex.exp (a * 0) = 1 := by simp
    change (∫ θ in (0 : ℝ)..1, Complex.exp (a * θ)) = 0
    rw [hval]
    dsimp [F]
    rw [h1, h0, sub_self]

private lemma circle_deriv_fourier (S : Finset ℤ) (c : ℤ → ℂ) (k : ℕ) (n : ℤ) :
    (∫ θ in (0 : ℝ)..1,
        iteratedDeriv k (trigPoly S c) θ * Complex.exp (-(2 * Real.pi * Complex.I * n * θ))) =
      (2 * Real.pi * Complex.I * n) ^ k * (if n ∈ S then c n else 0) := by
  rw [iteratedDeriv_trigPoly]
  have hrew : (fun θ : ℝ =>
      (∑ m ∈ S, (2 * Real.pi * Complex.I * m) ^ k * c m *
        Complex.exp (2 * Real.pi * Complex.I * m * θ)) *
        Complex.exp (-(2 * Real.pi * Complex.I * n * θ))) =
      fun θ : ℝ => ∑ m ∈ S, ((2 * Real.pi * Complex.I * m) ^ k * c m) *
        Complex.exp (2 * Real.pi * Complex.I * ((m - n : ℤ) : ℂ) * θ) := by
    ext θ
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hrew, intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul, integral_exp_fourier, sub_eq_zero]
    classical
    by_cases hn : n ∈ S
    · rw [if_pos hn]
      rw [Finset.sum_eq_single n]
      · simp
      · intro m _ hmn
        simp [hmn]
      · intro h; exact absurd hn h
    · rw [if_neg hn, mul_zero]
      refine Finset.sum_eq_zero fun m hm => ?_
      have hmn : m ≠ n := fun h => hn (h ▸ hm)
      simp [hmn]
  · intro m _
    exact (by fun_prop : Continuous fun θ : ℝ =>
      ((2 * Real.pi * Complex.I * m) ^ k * c m) *
        Complex.exp (2 * Real.pi * Complex.I * ((m - n : ℤ) : ℂ) * θ)).intervalIntegrable 0 1

private lemma star_exp_fourier (m : ℤ) (θ : ℝ) :
    star (Complex.exp (2 * Real.pi * Complex.I * m * θ)) =
      Complex.exp (-(2 * Real.pi * Complex.I * m * θ)) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, map_intCast]
  ring

private lemma parseval_trigPoly (S : Finset ℤ) (a : ℤ → ℂ) :
    (∫ θ in (0 : ℝ)..1, ‖trigPoly S a θ‖ ^ 2) = ∑ n ∈ S, ‖a n‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  have hpoint : (fun θ : ℝ => ((‖trigPoly S a θ‖ ^ 2 : ℝ) : ℂ)) =
      fun θ : ℝ => ∑ n ∈ S, ∑ m ∈ S, (a n * star (a m)) *
        Complex.exp (2 * Real.pi * Complex.I * ((n - m : ℤ) : ℂ) * θ) := by
    ext θ
    have hnorm : ((‖trigPoly S a θ‖ ^ 2 : ℝ) : ℂ) = trigPoly S a θ * star (trigPoly S a θ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hnorm, trigPoly, star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [star_mul, star_exp_fourier]
    have hexp : Complex.exp (2 * Real.pi * Complex.I * n * θ) *
        Complex.exp (-(2 * Real.pi * Complex.I * m * θ)) =
        Complex.exp (2 * Real.pi * Complex.I * ((n - m : ℤ) : ℂ) * θ) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc
      a n * Complex.exp (2 * Real.pi * Complex.I * n * θ) *
          (Complex.exp (-(2 * Real.pi * Complex.I * m * θ)) * star (a m))
        = (a n * star (a m)) * (Complex.exp (2 * Real.pi * Complex.I * n * θ) *
            Complex.exp (-(2 * Real.pi * Complex.I * m * θ))) := by ring
      _ = (a n * star (a m)) *
            Complex.exp (2 * Real.pi * Complex.I * ((n - m : ℤ) : ℂ) * θ) := by rw [hexp]
  rw [hpoint, intervalIntegral.integral_finsetSum]
  · rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [intervalIntegral.integral_finsetSum]
    · simp_rw [intervalIntegral.integral_const_mul, integral_exp_fourier, sub_eq_zero]
      rw [Finset.sum_eq_single n]
      · rw [if_pos rfl, mul_one, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      · intro m _ hmn
        simp [Ne.symm hmn]
      · intro h; exact absurd hn h
    · intro m _
      exact (by fun_prop : Continuous fun θ : ℝ => (a n * star (a m)) *
        Complex.exp (2 * Real.pi * Complex.I * ((n - m : ℤ) : ℂ) * θ)).intervalIntegrable 0 1
  · intro n _
    exact (by fun_prop : Continuous fun θ : ℝ => ∑ m ∈ S, (a n * star (a m)) *
      Complex.exp (2 * Real.pi * Complex.I * ((n - m : ℤ) : ℂ) * θ)).intervalIntegrable 0 1

private lemma circle_parseval_deriv (S : Finset ℤ) (c : ℤ → ℂ) (k : ℕ) :
    (∫ θ in (0 : ℝ)..1, ‖iteratedDeriv k (trigPoly S c) θ‖ ^ 2) =
      ∑ n ∈ S, (2 * Real.pi * n) ^ (2 * k) * ‖c n‖ ^ 2 := by
  have h1 : iteratedDeriv k (trigPoly S c) =
      trigPoly S (fun n => (2 * Real.pi * Complex.I * n) ^ k * c n) := by
    ext θ
    rw [iteratedDeriv_trigPoly, trigPoly]
  rw [h1, parseval_trigPoly]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [norm_mul, mul_pow, norm_pow]
  congr 1
  have hnorm : ‖(2 : ℂ) * Real.pi * Complex.I * n‖ = |2 * Real.pi * n| := by
    have hre : (2 : ℂ) * Real.pi * Complex.I * n = ((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hre, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm, ← pow_mul, mul_comm k 2, pow_mul, sq_abs, ← pow_mul]

private lemma circle_sobolev_equiv (m : ℕ) (S : Finset ℤ) (c : ℤ → ℂ) :
    circleSobolevNormSq m S c ≤ ∑ n ∈ S, (1 + (2 * Real.pi * n) ^ 2) ^ m * ‖c n‖ ^ 2 ∧
    ∑ n ∈ S, (1 + (2 * Real.pi * n) ^ 2) ^ m * ‖c n‖ ^ 2 ≤
      (2 : ℝ) ^ m * circleSobolevNormSq m S c ∧
    ∑ n ∈ S, (1 + (n : ℝ) ^ 2) ^ m * ‖c n‖ ^ 2 ≤
      (2 : ℝ) ^ m * circleSobolevNormSq m S c ∧
    circleSobolevNormSq m S c ≤
      (2 * Real.pi) ^ (2 * m) * ∑ n ∈ S, (1 + (n : ℝ) ^ 2) ^ m * ‖c n‖ ^ 2 := by
  have hsob : circleSobolevNormSq m S c =
      ∑ n ∈ S, (∑ k ∈ Finset.range (m + 1), ((2 * Real.pi * n) ^ 2) ^ k) * ‖c n‖ ^ 2 := by
    unfold circleSobolevNormSq
    simp_rw [circle_parseval_deriv]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_mul]
  have hbin : ∀ x : ℝ, (1 + x) ^ m = ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * x ^ k := by
    intro x
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [mul_comm]
  have hchoose_ge : ∀ k ∈ Finset.range (m + 1), (1 : ℝ) ≤ (m.choose k : ℝ) := by
    intro k hk
    exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  have hchoose_le : ∀ k ∈ Finset.range (m + 1), (m.choose k : ℝ) ≤ (2 : ℝ) ^ m := by
    intro k hk
    have hnat : m.choose k ≤ 2 ^ m := by
      calc m.choose k ≤ ∑ j ∈ Finset.range (m + 1), m.choose j :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) hk
        _ = 2 ^ m := Nat.sum_range_choose m
    exact_mod_cast hnat
  have h1 : circleSobolevNormSq m S c ≤ ∑ n ∈ S, (1 + (2 * Real.pi * n) ^ 2) ^ m * ‖c n‖ ^ 2 := by
    rw [hsob]
    refine Finset.sum_le_sum fun n _ => ?_
    rw [hbin]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    refine Finset.sum_le_sum fun k hk => ?_
    have hxk : 0 ≤ ((2 * Real.pi * n) ^ 2) ^ k := pow_nonneg (sq_nonneg _) k
    simpa using mul_le_mul_of_nonneg_right (hchoose_ge k hk) hxk
  have h2 : ∑ n ∈ S, (1 + (2 * Real.pi * n) ^ 2) ^ m * ‖c n‖ ^ 2 ≤
      (2 : ℝ) ^ m * circleSobolevNormSq m S c := by
    rw [hsob, Finset.mul_sum]
    refine Finset.sum_le_sum fun n _ => ?_
    rw [hbin, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    exact mul_le_mul_of_nonneg_right (hchoose_le k hk) (pow_nonneg (sq_nonneg _) k)
  have h2pi_sq : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := by
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    nlinarith
  have h3 : ∑ n ∈ S, (1 + (n : ℝ) ^ 2) ^ m * ‖c n‖ ^ 2 ≤
      (2 : ℝ) ^ m * circleSobolevNormSq m S c := by
    refine le_trans ?_ h2
    refine Finset.sum_le_sum fun n _ => ?_
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    refine pow_le_pow_left₀ (by positivity) ?_ m
    have : (n : ℝ) ^ 2 ≤ (2 * Real.pi * n) ^ 2 := by
      rw [mul_pow]
      nlinarith [sq_nonneg (n : ℝ)]
    linarith
  have h4 : circleSobolevNormSq m S c ≤
      (2 * Real.pi) ^ (2 * m) * ∑ n ∈ S, (1 + (n : ℝ) ^ 2) ^ m * ‖c n‖ ^ 2 := by
    refine le_trans h1 ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n _ => ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [pow_mul, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ m
    rw [mul_add, mul_one, mul_pow]
    linarith
  exact ⟨h1, h2, h3, h4⟩

/-!
## Part 2: Non-Abelian Finite Groups & Explicit `S₃` Peter–Weyl Sobolev Isomorphism
-/

private lemma hsNormSq_eq_sum {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    hsNormSq M = ∑ i : Fin d, ∑ j : Fin d, ‖M i j‖ ^ 2 := by
  unfold hsNormSq
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma hsNormSq_nonneg {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    0 ≤ hsNormSq M := by
  rw [hsNormSq_eq_sum]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma hsNormSq_smul {d : ℕ} (c : ℂ) (M : Matrix (Fin d) (Fin d) ℂ) :
    hsNormSq (c • M) = ‖c‖ ^ 2 * hsNormSq M := by
  simp only [hsNormSq_eq_sum, Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private lemma groupFourier_add {G : Type*} [Group G] [Fintype G] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) ℂ) (f₁ f₂ : G → ℂ) :
    groupFourier ρ (f₁ + f₂) = groupFourier ρ f₁ + groupFourier ρ f₂ := by
  unfold groupFourier
  simp [Pi.add_apply, add_smul, Finset.sum_add_distrib, smul_add]

private lemma groupFourier_haarConv {G : Type*} [Group G] [Fintype G] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) ℂ) (k f : G → ℂ) :
    groupFourier ρ (haarConv k f) = groupFourier ρ k * groupFourier ρ f := by
  unfold groupFourier haarConv
  calc ((Fintype.card G : ℂ)⁻¹) • ∑ g : G,
        (((Fintype.card G : ℂ)⁻¹) * ∑ h : G, k h * f (h⁻¹ * g)) • ρ g
      = ((Fintype.card G : ℂ)⁻¹) • ((Fintype.card G : ℂ)⁻¹) •
          ∑ g : G, ∑ h : G, (k h * f (h⁻¹ * g)) • ρ g := by
          have hstep : ∀ g : G, (((Fintype.card G : ℂ)⁻¹) * ∑ h : G, k h * f (h⁻¹ * g)) • ρ g =
              ((Fintype.card G : ℂ)⁻¹) • ∑ h : G, (k h * f (h⁻¹ * g)) • ρ g := fun g => by
            rw [mul_smul, Finset.sum_smul]
          simp_rw [hstep, ← Finset.smul_sum]
    _ = ((Fintype.card G : ℂ)⁻¹) • ((Fintype.card G : ℂ)⁻¹) •
          ∑ h : G, ∑ g : G, (k h * f (h⁻¹ * g)) • ρ g := by
          rw [Finset.sum_comm]
    _ = ((Fintype.card G : ℂ)⁻¹) • ((Fintype.card G : ℂ)⁻¹) •
          ∑ h : G, ∑ u : G, (k h * f u) • (ρ h * ρ u) := by
          congr 2
          refine Finset.sum_congr rfl fun h _ => ?_
          refine Fintype.sum_equiv (Equiv.mulLeft h⁻¹) _ _ fun g => ?_
          change (k h * f (h⁻¹ * g)) • ρ g = (k h * f (h⁻¹ * g)) • (ρ h * ρ (h⁻¹ * g))
          rw [← map_mul, mul_inv_cancel_left]
    _ = (((Fintype.card G : ℂ)⁻¹) • ∑ h : G, k h • ρ h) *
          (((Fintype.card G : ℂ)⁻¹) • ∑ u : G, f u • ρ u) := by
          rw [Matrix.smul_mul, Matrix.mul_smul, Finset.sum_mul]
          congr 2
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]

private lemma groupFourier_central_comm {G : Type*} [Group G] [Fintype G] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) ℂ) {k : G → ℂ} (hk : IsCentralKernel k) (x : G) :
    groupFourier ρ k * ρ x = ρ x * groupFourier ρ k := by
  unfold groupFourier
  rw [Matrix.smul_mul, Matrix.mul_smul]
  congr 1
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Fintype.sum_equiv (MulAut.conj x⁻¹).toEquiv _ _ fun h => ?_
  change (k h • ρ h) * ρ x = ρ x * (k (x⁻¹ * h * (x⁻¹)⁻¹) • ρ (x⁻¹ * h * (x⁻¹)⁻¹))
  rw [hk x⁻¹ h, Matrix.smul_mul, Matrix.mul_smul, ← map_mul, ← map_mul]
  congr 2
  group

private lemma groupFourier_hermitian {G : Type*} [Group G] [Fintype G] {d : ℕ}
    {ρ : G →* Matrix (Fin d) (Fin d) ℂ} (hρ : IsUnitaryRep ρ)
    {k : G → ℂ} (hk : IsHermitianKernel k) :
    (groupFourier ρ k)ᴴ = groupFourier ρ k := by
  unfold groupFourier
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  have hcard : star ((Fintype.card G : ℂ)⁻¹) = (Fintype.card G : ℂ)⁻¹ := by simp
  rw [hcard]
  congr 1
  refine Fintype.sum_equiv (Equiv.inv G) _ _ fun g => ?_
  simp only [Equiv.inv_apply, Matrix.conjTranspose_smul, hk g, hρ g]

private lemma finite_group_schur_multiplier
    (G : Type) [Group G] [Fintype G] (d : ℕ)
    (k : G → ℂ) (ρ : G →* Matrix (Fin d) (Fin d) ℂ)
    (hcent : IsCentralKernel k) (hherm : IsHermitianKernel k)
    (hunit : IsUnitaryRep ρ) (hirr : IsSchurIrrep ρ) :
    ∃ lam : ℝ,
      groupFourier ρ k = (lam : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) ∧
      ∀ (f : G → ℂ) (m : ℕ),
        groupFourier ρ ((fun u => u + haarConv k u)^[m] f) =
          (((1 + lam) ^ m : ℝ) : ℂ) • groupFourier ρ f := by
  obtain ⟨c, hc⟩ := hirr.2 (groupFourier ρ k) (groupFourier_central_comm ρ hcent)
  have hself : (groupFourier ρ k)ᴴ = groupFourier ρ k := groupFourier_hermitian hunit hherm
  have hstar : star c = c := by
    let i0 : Fin d := ⟨0, hirr.1⟩
    have h0 := congr_fun (congr_fun hself i0) i0
    rw [hc] at h0
    simpa [Matrix.conjTranspose_apply, Matrix.one_apply] using h0
  set lam : ℝ := c.re
  have hcre : c = (lam : ℂ) := by
    apply Complex.ext
    · simp [lam]
    · have him : (star c).im = c.im := congr_arg Complex.im hstar
      rw [Complex.star_def, Complex.conj_im] at him
      simp only [Complex.ofReal_im]
      linarith
  have hklam : groupFourier ρ k = (lam : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    rw [hc, hcre]
  refine ⟨lam, hklam, fun f m => ?_⟩
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', groupFourier_add, groupFourier_haarConv, hklam,
      Matrix.smul_mul, one_mul, ih, smul_smul, ← add_smul]
    congr 1
    push_cast
    ring

/-!
### Explicit `S₃` Construction and Peter–Weyl / Sobolev Isomorphism
-/

private noncomputable def s3Omega : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

private lemma s3Omega_sq : s3Omega ^ 2 = star s3Omega := by
  apply Complex.ext <;> simp [s3Omega, sq]
  · nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  · ring

private lemma s3Omega_cube : s3Omega ^ 3 = 1 := by
  rw [pow_succ, s3Omega_sq]
  apply Complex.ext <;> simp [s3Omega]
  · nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  · ring

private lemma s3Omega_sum : 1 + s3Omega + s3Omega ^ 2 = 0 := by
  apply Complex.ext <;> simp [s3Omega, sq]
  · nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  · ring

private lemma s3Omega_ne_sq : s3Omega ≠ s3Omega ^ 2 := by
  intro h
  have him : s3Omega.im = (s3Omega ^ 2).im := congr_arg Complex.im h
  rw [s3Omega_sq] at him
  simp [s3Omega] at him
  have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  linarith

private def s3Rho0 : Equiv.Perm (Fin 3) →* Matrix (Fin 1) (Fin 1) ℂ where
  toFun _ := 1
  map_one' := rfl
  map_mul' _ _ := by simp

private def s3Rho1 : Equiv.Perm (Fin 3) →* Matrix (Fin 1) (Fin 1) ℂ where
  toFun σ := ((Equiv.Perm.sign σ : ℤ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
  map_one' := by simp
  map_mul' σ τ := by
    rw [map_mul, Units.val_mul, Int.cast_mul, Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul]

private def s3Rot : Equiv.Perm (Fin 3) :=
  Equiv.swap 0 1 * Equiv.swap 1 2

private def s3Ref : Equiv.Perm (Fin 3) :=
  Equiv.swap 0 1

private noncomputable def s3MatR : Matrix (Fin 2) (Fin 2) ℂ :=
  !![s3Omega, 0; 0, s3Omega ^ 2]

private noncomputable def s3MatS : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; 1, 0]

private noncomputable def s3Rho2Fun (σ : Equiv.Perm (Fin 3)) : Matrix (Fin 2) (Fin 2) ℂ :=
  match σ 0, σ 1 with
  | 0, 1 => 1
  | 1, 2 => s3MatR
  | 2, 0 => s3MatR * s3MatR
  | 1, 0 => s3MatS
  | 0, 2 => s3MatS * s3MatR
  | 2, 1 => s3MatS * (s3MatR * s3MatR)
  | _, _ => 1

private lemma s3_elems (σ : Equiv.Perm (Fin 3)) :
    σ = 1 ∨ σ = s3Rot ∨ σ = s3Rot * s3Rot ∨
    σ = s3Ref ∨ σ = s3Ref * s3Rot ∨ σ = s3Ref * (s3Rot * s3Rot) := by
  decide +revert

private lemma s3MatR_cube : s3MatR * s3MatR * s3MatR = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [s3MatR, Matrix.mul_apply, Fin.sum_univ_two]
  · have : s3Omega * s3Omega * s3Omega = s3Omega ^ 3 := by ring
    rw [this, s3Omega_cube]
  · have : s3Omega ^ 2 * s3Omega ^ 2 * s3Omega ^ 2 = (s3Omega ^ 3) ^ 2 := by ring
    rw [this, s3Omega_cube]; norm_num

private lemma s3MatS_sq : s3MatS * s3MatS = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [s3MatS, Matrix.mul_apply, Fin.sum_univ_two]

private lemma s3MatR_mul_S : s3MatR * s3MatS = s3MatS * (s3MatR * s3MatR) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [s3MatR, s3MatS, Matrix.mul_apply, Fin.sum_univ_two]
  · have : s3Omega ^ 2 * s3Omega ^ 2 = s3Omega ^ 3 * s3Omega := by ring
    rw [this, s3Omega_cube, one_mul]
  · ring

private lemma s3MatR2_mul_S : (s3MatR * s3MatR) * s3MatS = s3MatS * s3MatR := by
  calc (s3MatR * s3MatR) * s3MatS = s3MatR * (s3MatR * s3MatS) := by rw [Matrix.mul_assoc]
    _ = s3MatR * (s3MatS * (s3MatR * s3MatR)) := by rw [s3MatR_mul_S]
    _ = (s3MatR * s3MatS) * (s3MatR * s3MatR) := by rw [Matrix.mul_assoc]
    _ = (s3MatS * (s3MatR * s3MatR)) * (s3MatR * s3MatR) := by rw [s3MatR_mul_S]
    _ = s3MatS * ((s3MatR * s3MatR * s3MatR) * s3MatR) := by simp only [Matrix.mul_assoc]
    _ = s3MatS * s3MatR := by rw [s3MatR_cube, one_mul]

private lemma s3Rho2Fun_vals :
    s3Rho2Fun 1 = 1 ∧
    s3Rho2Fun s3Rot = s3MatR ∧
    s3Rho2Fun (s3Rot * s3Rot) = s3MatR * s3MatR ∧
    s3Rho2Fun s3Ref = s3MatS ∧
    s3Rho2Fun (s3Ref * s3Rot) = s3MatS * s3MatR ∧
    s3Rho2Fun (s3Ref * (s3Rot * s3Rot)) = s3MatS * (s3MatR * s3MatR) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl

private lemma s3_perm_eq_table :
    (s3Rot * (s3Rot * s3Rot) = 1) ∧
    (s3Ref * s3Ref = 1) ∧
    (s3Rot * s3Ref = s3Ref * (s3Rot * s3Rot)) ∧
    ((s3Rot * s3Rot) * s3Ref = s3Ref * s3Rot) ∧
    (s3Rot * (s3Ref * s3Rot) = s3Ref) ∧
    (s3Rot * (s3Ref * (s3Rot * s3Rot)) = s3Ref * s3Rot) ∧
    ((s3Rot * s3Rot) * (s3Ref * s3Rot) = s3Ref * (s3Rot * s3Rot)) ∧
    ((s3Rot * s3Rot) * (s3Ref * (s3Rot * s3Rot)) = s3Ref) ∧
    ((s3Ref * s3Rot) * s3Rot = s3Ref * (s3Rot * s3Rot)) ∧
    ((s3Ref * s3Rot) * (s3Rot * s3Rot) = s3Ref) ∧
    ((s3Ref * s3Rot) * s3Ref = s3Rot * s3Rot) ∧
    ((s3Ref * s3Rot) * (s3Ref * s3Rot) = 1) ∧
    ((s3Ref * s3Rot) * (s3Ref * (s3Rot * s3Rot)) = s3Rot) ∧
    ((s3Ref * (s3Rot * s3Rot)) * s3Rot = s3Ref) ∧
    ((s3Ref * (s3Rot * s3Rot)) * (s3Rot * s3Rot) = s3Ref * s3Rot) ∧
    ((s3Ref * (s3Rot * s3Rot)) * s3Ref = s3Rot) ∧
    ((s3Ref * (s3Rot * s3Rot)) * (s3Ref * s3Rot) = s3Rot * s3Rot) ∧
    ((s3Ref * (s3Rot * s3Rot)) * (s3Ref * (s3Rot * s3Rot)) = 1) ∧
    (s3Ref * (s3Ref * s3Rot) = s3Rot) ∧
    (s3Ref * (s3Ref * (s3Rot * s3Rot)) = s3Rot * s3Rot) := by
  decide

private lemma s3Mat_group_rel :
    (s3MatR * (s3MatR * s3MatR) = 1) ∧
    ((s3MatR * s3MatR) * (s3MatR * s3MatR) = s3MatR) ∧
    (s3MatR * (s3MatS * s3MatR) = s3MatS) ∧
    (s3MatR * (s3MatS * (s3MatR * s3MatR)) = s3MatS * s3MatR) ∧
    ((s3MatR * s3MatR) * (s3MatS * s3MatR) = s3MatS * (s3MatR * s3MatR)) ∧
    ((s3MatR * s3MatR) * (s3MatS * (s3MatR * s3MatR)) = s3MatS) ∧
    ((s3MatS * s3MatR) * (s3MatR * s3MatR) = s3MatS) ∧
    ((s3MatS * s3MatR) * s3MatS = s3MatR * s3MatR) ∧
    ((s3MatS * s3MatR) * (s3MatS * s3MatR) = 1) ∧
    ((s3MatS * s3MatR) * (s3MatS * (s3MatR * s3MatR)) = s3MatR) ∧
    ((s3MatS * (s3MatR * s3MatR)) * s3MatR = s3MatS) ∧
    ((s3MatS * (s3MatR * s3MatR)) * (s3MatR * s3MatR) = s3MatS * s3MatR) ∧
    ((s3MatS * (s3MatR * s3MatR)) * s3MatS = s3MatR) ∧
    ((s3MatS * (s3MatR * s3MatR)) * (s3MatS * s3MatR) = s3MatR * s3MatR) ∧
    ((s3MatS * (s3MatR * s3MatR)) * (s3MatS * (s3MatR * s3MatR)) = 1) ∧
    (s3MatS * (s3MatS * s3MatR) = s3MatR) ∧
    (s3MatS * (s3MatS * (s3MatR * s3MatR)) = s3MatR * s3MatR) := by
  have hR3 : s3MatR * (s3MatR * s3MatR) = 1 := by
    rw [← Matrix.mul_assoc]; exact s3MatR_cube
  have hR4 : (s3MatR * s3MatR) * (s3MatR * s3MatR) = s3MatR := by
    calc (s3MatR * s3MatR) * (s3MatR * s3MatR)
        = (s3MatR * s3MatR * s3MatR) * s3MatR := by simp only [Matrix.mul_assoc]
      _ = s3MatR := by rw [s3MatR_cube, one_mul]
  have hRS : s3MatR * s3MatS = s3MatS * (s3MatR * s3MatR) := s3MatR_mul_S
  have hR2S : (s3MatR * s3MatR) * s3MatS = s3MatS * s3MatR := s3MatR2_mul_S
  have hS2 : s3MatS * s3MatS = 1 := s3MatS_sq
  refine ⟨hR3, hR4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc s3MatR * (s3MatS * s3MatR) = (s3MatR * s3MatS) * s3MatR := by simp only [Matrix.mul_assoc]
      _ = s3MatS * (s3MatR * s3MatR * s3MatR) := by rw [hRS]; simp only [Matrix.mul_assoc]
      _ = s3MatS := by rw [s3MatR_cube, mul_one]
  · calc s3MatR * (s3MatS * (s3MatR * s3MatR))
        = (s3MatR * s3MatS) * (s3MatR * s3MatR) := by simp only [Matrix.mul_assoc]
      _ = s3MatS * ((s3MatR * s3MatR) * (s3MatR * s3MatR)) := by rw [hRS]; simp only [Matrix.mul_assoc]
      _ = s3MatS * s3MatR := by rw [hR4]
  · calc (s3MatR * s3MatR) * (s3MatS * s3MatR)
        = ((s3MatR * s3MatR) * s3MatS) * s3MatR := by simp only [Matrix.mul_assoc]
      _ = s3MatS * (s3MatR * s3MatR) := by rw [hR2S, Matrix.mul_assoc]
  · calc (s3MatR * s3MatR) * (s3MatS * (s3MatR * s3MatR))
        = ((s3MatR * s3MatR) * s3MatS) * (s3MatR * s3MatR) := by simp only [Matrix.mul_assoc]
      _ = s3MatS * (s3MatR * (s3MatR * s3MatR)) := by rw [hR2S]; simp only [Matrix.mul_assoc]
      _ = s3MatS := by rw [hR3, mul_one]
  · calc (s3MatS * s3MatR) * (s3MatR * s3MatR)
        = s3MatS * (s3MatR * (s3MatR * s3MatR)) := by simp only [Matrix.mul_assoc]
      _ = s3MatS := by rw [hR3, mul_one]
  · calc (s3MatS * s3MatR) * s3MatS = s3MatS * (s3MatR * s3MatS) := by simp only [Matrix.mul_assoc]
      _ = (s3MatS * s3MatS) * (s3MatR * s3MatR) := by rw [hRS]; simp only [Matrix.mul_assoc]
      _ = s3MatR * s3MatR := by rw [hS2, one_mul]
  · calc (s3MatS * s3MatR) * (s3MatS * s3MatR)
        = (s3MatS * (s3MatR * s3MatS)) * s3MatR := by simp only [Matrix.mul_assoc]
      _ = ((s3MatS * s3MatS) * (s3MatR * s3MatR)) * s3MatR := by rw [hRS]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hS2, one_mul, s3MatR_cube]
  · calc (s3MatS * s3MatR) * (s3MatS * (s3MatR * s3MatR))
        = s3MatS * ((s3MatR * s3MatS) * (s3MatR * s3MatR)) := by simp only [Matrix.mul_assoc]
      _ = (s3MatS * s3MatS) * ((s3MatR * s3MatR) * (s3MatR * s3MatR)) := by
            rw [hRS]; simp only [Matrix.mul_assoc]
      _ = s3MatR := by rw [hS2, one_mul, hR4]
  · calc (s3MatS * (s3MatR * s3MatR)) * s3MatR
        = s3MatS * (s3MatR * s3MatR * s3MatR) := by simp only [Matrix.mul_assoc]
      _ = s3MatS := by rw [s3MatR_cube, mul_one]
  · calc (s3MatS * (s3MatR * s3MatR)) * (s3MatR * s3MatR)
        = s3MatS * ((s3MatR * s3MatR) * (s3MatR * s3MatR)) := by simp only [Matrix.mul_assoc]
      _ = s3MatS * s3MatR := by rw [hR4]
  · calc (s3MatS * (s3MatR * s3MatR)) * s3MatS
        = s3MatS * ((s3MatR * s3MatR) * s3MatS) := by simp only [Matrix.mul_assoc]
      _ = (s3MatS * s3MatS) * s3MatR := by rw [hR2S]; simp only [Matrix.mul_assoc]
      _ = s3MatR := by rw [hS2, one_mul]
  · calc (s3MatS * (s3MatR * s3MatR)) * (s3MatS * s3MatR)
        = s3MatS * (((s3MatR * s3MatR) * s3MatS) * s3MatR) := by simp only [Matrix.mul_assoc]
      _ = (s3MatS * s3MatS) * (s3MatR * s3MatR) := by rw [hR2S]; simp only [Matrix.mul_assoc]
      _ = s3MatR * s3MatR := by rw [hS2, one_mul]
  · calc (s3MatS * (s3MatR * s3MatR)) * (s3MatS * (s3MatR * s3MatR))
        = s3MatS * (((s3MatR * s3MatR) * s3MatS) * (s3MatR * s3MatR)) := by
            simp only [Matrix.mul_assoc]
      _ = (s3MatS * s3MatS) * (s3MatR * (s3MatR * s3MatR)) := by
            rw [hR2S]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hS2, hR3, one_mul]
  · rw [← Matrix.mul_assoc, hS2, one_mul]
  · rw [← Matrix.mul_assoc, hS2, one_mul]

private noncomputable def s3Rho2 : Equiv.Perm (Fin 3) →* Matrix (Fin 2) (Fin 2) ℂ where
  toFun := s3Rho2Fun
  map_one' := rfl
  map_mul' σ τ := by
    have hV := s3Rho2Fun_vals
    have hP := s3_perm_eq_table
    have hM := s3Mat_group_rel
    have hP2 : (s3Rot * s3Rot) * (s3Rot * s3Rot) = s3Rot := by decide
    have hP3 : (s3Rot * s3Rot) * s3Rot = 1 := by decide
    have hM_sr_r : (s3MatS * s3MatR) * s3MatR = s3MatS * (s3MatR * s3MatR) := Matrix.mul_assoc _ _ _
    rcases s3_elems σ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases s3_elems τ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [one_mul, mul_one, hP, hP2, hP3, hV, hM, hM_sr_r,
      s3MatR_cube, s3MatS_sq, s3MatR_mul_S, s3MatR2_mul_S]

private lemma s3Rho2_apply (σ : Equiv.Perm (Fin 3)) : s3Rho2 σ = s3Rho2Fun σ := rfl

private lemma s3MatR_conjTranspose : s3MatRᴴ = s3MatR * s3MatR := by
  have h1 : starRingEnd ℂ s3Omega = s3Omega * s3Omega := by
    rw [← Complex.star_def, ← s3Omega_sq, sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [s3MatR, Matrix.conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_two, h1]
  ring

private lemma s3MatS_conjTranspose : s3MatSᴴ = s3MatS := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [s3MatS, Matrix.conjTranspose_apply]

private lemma s3Rho0_unitary_irrep : IsUnitaryRep s3Rho0 ∧ IsSchurIrrep s3Rho0 := by
  refine ⟨fun g => by simp [s3Rho0], Nat.zero_lt_one, fun M _ => ?_⟩
  refine ⟨M 0 0, ?_⟩
  ext i j
  fin_cases i; fin_cases j
  simp

private lemma s3Rho1_unitary_irrep : IsUnitaryRep s3Rho1 ∧ IsSchurIrrep s3Rho1 := by
  refine ⟨fun g => ?_, Nat.zero_lt_one, fun M _ => ?_⟩
  · simp [s3Rho1, Matrix.conjTranspose_smul]
  · refine ⟨M 0 0, ?_⟩
    ext i j
    fin_cases i; fin_cases j
    simp

private lemma s3Rho2_unitary_irrep : IsUnitaryRep s3Rho2 ∧ IsSchurIrrep s3Rho2 := by
  have hunit : IsUnitaryRep s3Rho2 := by
    intro σ
    have hV := s3Rho2Fun_vals
    have hM := s3Mat_group_rel
    have hinv1 : (s3Rot : Equiv.Perm (Fin 3))⁻¹ = s3Rot * s3Rot := by decide
    have hinv2 : (s3Rot * s3Rot : Equiv.Perm (Fin 3))⁻¹ = s3Rot := by decide
    have hinv3 : (s3Ref : Equiv.Perm (Fin 3))⁻¹ = s3Ref := by decide
    have hinv4 : (s3Ref * s3Rot : Equiv.Perm (Fin 3))⁻¹ = s3Ref * s3Rot := by decide
    have hinv5 : (s3Ref * (s3Rot * s3Rot) : Equiv.Perm (Fin 3))⁻¹ = s3Ref * (s3Rot * s3Rot) := by decide
    simp only [s3Rho2_apply]
    rcases s3_elems σ with rfl | rfl | rfl | rfl | rfl | rfl
    · simp [hV.1]
    · rw [hinv1, hV.2.1, hV.2.2.1, s3MatR_conjTranspose]
    · rw [hinv2, hV.2.2.1, hV.2.1, Matrix.conjTranspose_mul, s3MatR_conjTranspose, hM.2.1]
    · rw [hinv3, hV.2.2.2.1, s3MatS_conjTranspose]
    · rw [hinv4, hV.2.2.2.2.1, Matrix.conjTranspose_mul, s3MatR_conjTranspose,
        s3MatS_conjTranspose, s3MatR2_mul_S]
    · rw [hinv5, hV.2.2.2.2.2, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        s3MatR_conjTranspose, s3MatS_conjTranspose, hM.2.1, s3MatR_mul_S]
  have hirr : IsSchurIrrep s3Rho2 := by
    refine ⟨by norm_num, fun M hM => ?_⟩
    have hR := hM s3Rot
    have hS := hM s3Ref
    simp only [s3Rho2_apply] at hR hS
    rw [s3Rho2Fun_vals.2.1] at hR
    rw [s3Rho2Fun_vals.2.2.2.1] at hS
    have h01 : M 0 1 = 0 := by
      have h := congr_fun (congr_fun hR 0) 1
      simp [s3MatR, Matrix.mul_apply, Fin.sum_univ_two] at h
      have hdiff : (s3Omega ^ 2 - s3Omega) * M 0 1 = 0 := by linear_combination h
      have hne : s3Omega ^ 2 - s3Omega ≠ 0 := sub_ne_zero.mpr (Ne.symm s3Omega_ne_sq)
      exact (mul_eq_zero.mp hdiff).resolve_left hne
    have h10 : M 1 0 = 0 := by
      have h := congr_fun (congr_fun hR 1) 0
      simp [s3MatR, Matrix.mul_apply, Fin.sum_univ_two] at h
      have hdiff : (s3Omega - s3Omega ^ 2) * M 1 0 = 0 := by linear_combination h
      have hne : s3Omega - s3Omega ^ 2 ≠ 0 := sub_ne_zero.mpr s3Omega_ne_sq
      exact (mul_eq_zero.mp hdiff).resolve_left hne
    have h00 : M 0 0 = M 1 1 := by
      have h := congr_fun (congr_fun hS 0) 1
      simpa [s3MatS, Matrix.mul_apply, Fin.sum_univ_two] using h
    refine ⟨M 0 0, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h01, h10, h00]
  exact ⟨hunit, hirr⟩

private lemma s3_char_orth (u : Equiv.Perm (Fin 3)) :
    (s3Rho0 u).trace + (s3Rho1 u).trace + 2 * (s3Rho2 u).trace =
      if u = 1 then 6 else 0 := by
  have htrR : s3MatR.trace = -1 := by
    simp [s3MatR, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
    linear_combination s3Omega_sum
  have htrR2 : (s3MatR * s3MatR).trace = -1 := by
    simp [s3MatR, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
    have h4 : s3Omega ^ 2 * s3Omega ^ 2 = s3Omega ^ 3 * s3Omega := by ring
    rw [h4, s3Omega_cube, one_mul]
    linear_combination s3Omega_sum
  have htrS : s3MatS.trace = 0 := by
    simp [s3MatS, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
  have htrSR : (s3MatS * s3MatR).trace = 0 := by
    simp [s3MatS, s3MatR, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
  have htrSR2 : (s3MatS * (s3MatR * s3MatR)).trace = 0 := by
    simp [s3MatS, s3MatR, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
  have hV := s3Rho2Fun_vals
  have hsRot : Equiv.Perm.sign s3Rot = 1 := by decide
  have hsRot2 : Equiv.Perm.sign (s3Rot * s3Rot) = 1 := by decide
  have hsRef : Equiv.Perm.sign s3Ref = -1 := by decide
  have hsRefR : Equiv.Perm.sign (s3Ref * s3Rot) = -1 := by decide
  have hsRefR2 : Equiv.Perm.sign (s3Ref * (s3Rot * s3Rot)) = -1 := by decide
  have hne1 : s3Rot ≠ 1 := by decide
  have hne2 : s3Rot * s3Rot ≠ 1 := by decide
  have hne3 : s3Ref ≠ 1 := by decide
  have hne4 : s3Ref * s3Rot ≠ 1 := by decide
  have hne5 : s3Ref * (s3Rot * s3Rot) ≠ 1 := by decide
  rw [s3Rho2_apply]
  rcases s3_elems u with rfl | rfl | rfl | rfl | rfl | rfl
  · simp [s3Rho0, s3Rho1, hV.1]; norm_num
  · simp [s3Rho0, s3Rho1, hV.2.1, htrR, hsRot, hne1]; norm_num
  · simp [s3Rho0, s3Rho1, hV.2.2.1, htrR2, hsRot2, hne2]; norm_num
  · simp [s3Rho0, s3Rho1, hV.2.2.2.1, htrS, hsRef, hne3]
  · simp [s3Rho0, s3Rho1, hV.2.2.2.2.1, htrSR, hsRefR, hne4]
  · simp [s3Rho0, s3Rho1, hV.2.2.2.2.2, htrSR2, hsRefR2, hne5]

private lemma s3_peter_weyl_inversion (f : Equiv.Perm (Fin 3) → ℂ) (g : Equiv.Perm (Fin 3)) :
    f g = (groupFourier s3Rho0 f * (s3Rho0 g)ᴴ).trace +
          (groupFourier s3Rho1 f * (s3Rho1 g)ᴴ).trace +
          2 * (groupFourier s3Rho2 f * (s3Rho2 g)ᴴ).trace := by
  have hcard : (Fintype.card (Equiv.Perm (Fin 3)) : ℂ) = 6 := by
    norm_num [Fintype.card_perm]
  have hterm : ∀ {d : ℕ} (ρ : Equiv.Perm (Fin 3) →* Matrix (Fin d) (Fin d) ℂ),
      IsUnitaryRep ρ →
      (groupFourier ρ f * (ρ g)ᴴ).trace =
        (6 : ℂ)⁻¹ * ∑ h : Equiv.Perm (Fin 3), f h * (ρ (h * g⁻¹)).trace := by
    intro d ρ hρ
    unfold groupFourier
    rw [hcard, Matrix.smul_mul, Matrix.trace_smul, Finset.sum_mul, Matrix.trace_sum, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, hρ g, ← map_mul, smul_eq_mul]
  rw [hterm s3Rho0 s3Rho0_unitary_irrep.1, hterm s3Rho1 s3Rho1_unitary_irrep.1,
    hterm s3Rho2 s3Rho2_unitary_irrep.1]
  have hcomb :
      (6 : ℂ)⁻¹ * ∑ h, f h * (s3Rho0 (h * g⁻¹)).trace +
      (6 : ℂ)⁻¹ * ∑ h, f h * (s3Rho1 (h * g⁻¹)).trace +
      2 * ((6 : ℂ)⁻¹ * ∑ h, f h * (s3Rho2 (h * g⁻¹)).trace) =
      (6 : ℂ)⁻¹ * ∑ h, f h *
        ((s3Rho0 (h * g⁻¹)).trace + (s3Rho1 (h * g⁻¹)).trace + 2 * (s3Rho2 (h * g⁻¹)).trace) := by
    simp only [← mul_assoc, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    ring
  rw [hcomb]
  simp_rw [s3_char_orth, mul_inv_eq_one]
  rw [Finset.sum_eq_single g]
  · simp only [↓reduceIte]; ring
  · intro h _ hhg
    simp [hhg]
  · intro h; exact absurd (Finset.mem_univ g) h

private lemma s3_plancherel (f : Equiv.Perm (Fin 3) → ℂ) :
    (1 / 6 : ℝ) * ∑ g : Equiv.Perm (Fin 3), ‖f g‖ ^ 2 =
      hsNormSq (groupFourier s3Rho0 f) +
      hsNormSq (groupFourier s3Rho1 f) +
      2 * hsNormSq (groupFourier s3Rho2 f) := by
  have hcard : (Fintype.card (Equiv.Perm (Fin 3)) : ℂ) = 6 := by
    norm_num [Fintype.card_perm]
  have htr : ∀ {d : ℕ} (ρ : Equiv.Perm (Fin 3) →* Matrix (Fin d) (Fin d) ℂ),
      IsUnitaryRep ρ →
      ((groupFourier ρ f)ᴴ * groupFourier ρ f).trace =
        (36 : ℂ)⁻¹ * ∑ g : Equiv.Perm (Fin 3), ∑ h : Equiv.Perm (Fin 3),
          star (f g) * f h * (ρ (g⁻¹ * h)).trace := by
    intro d ρ hρ
    unfold groupFourier
    rw [hcard, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul]
    have h36 : star ((6 : ℂ)⁻¹) * (6 : ℂ)⁻¹ = (36 : ℂ)⁻¹ := by
      simp; norm_num
    rw [h36, smul_eq_mul]
    congr 1
    rw [Finset.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.trace_smul, hρ g, ← map_mul, smul_eq_mul]
  have hC : ((groupFourier s3Rho0 f)ᴴ * groupFourier s3Rho0 f).trace +
      ((groupFourier s3Rho1 f)ᴴ * groupFourier s3Rho1 f).trace +
      2 * ((groupFourier s3Rho2 f)ᴴ * groupFourier s3Rho2 f).trace =
      (6 : ℂ)⁻¹ * ∑ g : Equiv.Perm (Fin 3), star (f g) * f g := by
    rw [htr s3Rho0 s3Rho0_unitary_irrep.1, htr s3Rho1 s3Rho1_unitary_irrep.1,
      htr s3Rho2 s3Rho2_unitary_irrep.1]
    have hcomb :
        (36 : ℂ)⁻¹ * ∑ g, ∑ h, star (f g) * f h * (s3Rho0 (g⁻¹ * h)).trace +
        (36 : ℂ)⁻¹ * ∑ g, ∑ h, star (f g) * f h * (s3Rho1 (g⁻¹ * h)).trace +
        2 * ((36 : ℂ)⁻¹ * ∑ g, ∑ h, star (f g) * f h * (s3Rho2 (g⁻¹ * h)).trace) =
        (36 : ℂ)⁻¹ * ∑ g, ∑ h, star (f g) * f h *
          ((s3Rho0 (g⁻¹ * h)).trace + (s3Rho1 (g⁻¹ * h)).trace +
            2 * (s3Rho2 (g⁻¹ * h)).trace) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => ?_
      ring
    rw [hcomb]
    simp_rw [s3_char_orth, inv_mul_eq_one]
    have hcollapse : ∀ g : Equiv.Perm (Fin 3),
        (∑ h : Equiv.Perm (Fin 3), star (f g) * f h * if g = h then (6 : ℂ) else 0) =
          star (f g) * f g * 6 := by
      intro g
      rw [Finset.sum_eq_single g]
      · simp
      · intro h _ hhg
        simp [Ne.symm hhg]
      · intro h; exact absurd (Finset.mem_univ g) h
    simp_rw [hcollapse, ← Finset.sum_mul]
    ring
  have hre := congr_arg Complex.re hC
  have hLHS :
      (((groupFourier s3Rho0 f)ᴴ * groupFourier s3Rho0 f).trace +
       ((groupFourier s3Rho1 f)ᴴ * groupFourier s3Rho1 f).trace +
       2 * ((groupFourier s3Rho2 f)ᴴ * groupFourier s3Rho2 f).trace).re =
      hsNormSq (groupFourier s3Rho0 f) +
      hsNormSq (groupFourier s3Rho1 f) +
      2 * hsNormSq (groupFourier s3Rho2 f) := by
    simp [hsNormSq]
  have hRHS :
      ((6 : ℂ)⁻¹ * ∑ g : Equiv.Perm (Fin 3), star (f g) * f g).re =
      (1 / 6 : ℝ) * ∑ g : Equiv.Perm (Fin 3), ‖f g‖ ^ 2 := by
    have h6 : ((6 : ℂ)⁻¹) = ((1 / 6 : ℝ) : ℂ) := by norm_num
    rw [h6, Complex.re_ofReal_mul, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  linarith

private def s3LapKernel (g : Equiv.Perm (Fin 3)) : ℂ :=
  if g = 1 then 18 else if Equiv.Perm.sign g = -1 then -6 else 0

private lemma s3_univ_eq :
    (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
      {1, s3Rot, s3Rot * s3Rot, s3Ref, s3Ref * s3Rot, s3Ref * (s3Rot * s3Rot)} := by
  decide

private lemma haarConv_s3LapKernel (f : Equiv.Perm (Fin 3) → ℂ) :
    haarConv s3LapKernel f = s3Laplacian f := by
  ext g
  unfold haarConv s3Laplacian
  have hcard : (Fintype.card (Equiv.Perm (Fin 3)) : ℂ) = 6 := by
    norm_num [Fintype.card_perm]
  rw [hcard, s3_univ_eq]
  have hnodup : (1 : Equiv.Perm (Fin 3)) ∉ ({s3Rot, s3Rot * s3Rot, s3Ref, s3Ref * s3Rot, s3Ref * (s3Rot * s3Rot)} : Finset _) ∧
      s3Rot ∉ ({s3Rot * s3Rot, s3Ref, s3Ref * s3Rot, s3Ref * (s3Rot * s3Rot)} : Finset _) ∧
      s3Rot * s3Rot ∉ ({s3Ref, s3Ref * s3Rot, s3Ref * (s3Rot * s3Rot)} : Finset _) ∧
      s3Ref ∉ ({s3Ref * s3Rot, s3Ref * (s3Rot * s3Rot)} : Finset _) ∧
      s3Ref * s3Rot ∉ ({s3Ref * (s3Rot * s3Rot)} : Finset _) := by decide
  rw [Finset.sum_insert hnodup.1, Finset.sum_insert hnodup.2.1,
    Finset.sum_insert hnodup.2.2.1, Finset.sum_insert hnodup.2.2.2.1,
    Finset.sum_insert hnodup.2.2.2.2, Finset.sum_singleton]
  have hk1 : s3LapKernel 1 = 18 := rfl
  have hk2 : s3LapKernel s3Rot = 0 := by
    have : s3Rot ≠ 1 ∧ Equiv.Perm.sign s3Rot = 1 := by decide
    simp [s3LapKernel, this.1, this.2]
  have hk3 : s3LapKernel (s3Rot * s3Rot) = 0 := by
    have : s3Rot * s3Rot ≠ 1 ∧ Equiv.Perm.sign (s3Rot * s3Rot) = 1 := by decide
    simp [s3LapKernel, this.1, this.2]
  have hk4 : s3LapKernel s3Ref = -6 := by
    have : s3Ref ≠ 1 ∧ Equiv.Perm.sign s3Ref = -1 := by decide
    simp [s3LapKernel, this.1, this.2]
  have hk5 : s3LapKernel (s3Ref * s3Rot) = -6 := by
    have : s3Ref * s3Rot ≠ 1 ∧ Equiv.Perm.sign (s3Ref * s3Rot) = -1 := by decide
    simp [s3LapKernel, this.1, this.2]
  have hk6 : s3LapKernel (s3Ref * (s3Rot * s3Rot)) = -6 := by
    have : s3Ref * (s3Rot * s3Rot) ≠ 1 ∧ Equiv.Perm.sign (s3Ref * (s3Rot * s3Rot)) = -1 := by decide
    simp [s3LapKernel, this.1, this.2]
  have hi4 : s3Ref⁻¹ = Equiv.swap 0 1 := by decide
  have hi5 : (s3Ref * s3Rot)⁻¹ = Equiv.swap 1 2 := by decide
  have hi6 : (s3Ref * (s3Rot * s3Rot))⁻¹ = Equiv.swap 0 2 := by decide
  rw [hk1, hk2, hk3, hk4, hk5, hk6, inv_one, one_mul, hi4, hi5, hi6]
  ring

private lemma s3LapKernel_fourier :
    groupFourier s3Rho0 s3LapKernel = (0 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) ∧
    groupFourier s3Rho1 s3LapKernel = (6 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) ∧
    groupFourier s3Rho2 s3LapKernel = (3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hcard : (Fintype.card (Equiv.Perm (Fin 3)) : ℂ) = 6 := by
    norm_num [Fintype.card_perm]
  have hnodup : (1 : Equiv.Perm (Fin 3)) ∉ ({s3Rot, s3Rot * s3Rot, s3Ref, s3Ref * s3Rot, s3Ref * (s3Rot * s3Rot)} : Finset _) ∧
      s3Rot ∉ ({s3Rot * s3Rot, s3Ref, s3Ref * s3Rot, s3Ref * (s3Rot * s3Rot)} : Finset _) ∧
      s3Rot * s3Rot ∉ ({s3Ref, s3Ref * s3Rot, s3Ref * (s3Rot * s3Rot)} : Finset _) ∧
      s3Ref ∉ ({s3Ref * s3Rot, s3Ref * (s3Rot * s3Rot)} : Finset _) ∧
      s3Ref * s3Rot ∉ ({s3Ref * (s3Rot * s3Rot)} : Finset _) := by decide
  have hk1 : s3LapKernel 1 = 18 := rfl
  have hk2 : s3LapKernel s3Rot = 0 := by
    have : s3Rot ≠ 1 ∧ Equiv.Perm.sign s3Rot = 1 := by decide
    simp [s3LapKernel, this.1, this.2]
  have hk3 : s3LapKernel (s3Rot * s3Rot) = 0 := by
    have : s3Rot * s3Rot ≠ 1 ∧ Equiv.Perm.sign (s3Rot * s3Rot) = 1 := by decide
    simp [s3LapKernel, this.1, this.2]
  have hk4 : s3LapKernel s3Ref = -6 := by
    have : s3Ref ≠ 1 ∧ Equiv.Perm.sign s3Ref = -1 := by decide
    simp [s3LapKernel, this.1, this.2]
  have hk5 : s3LapKernel (s3Ref * s3Rot) = -6 := by
    have : s3Ref * s3Rot ≠ 1 ∧ Equiv.Perm.sign (s3Ref * s3Rot) = -1 := by decide
    simp [s3LapKernel, this.1, this.2]
  have hk6 : s3LapKernel (s3Ref * (s3Rot * s3Rot)) = -6 := by
    have : s3Ref * (s3Rot * s3Rot) ≠ 1 ∧ Equiv.Perm.sign (s3Ref * (s3Rot * s3Rot)) = -1 := by decide
    simp [s3LapKernel, this.1, this.2]
  have hsRef : Equiv.Perm.sign s3Ref = -1 := by decide
  have hsRefR : Equiv.Perm.sign (s3Ref * s3Rot) = -1 := by decide
  have hsRefR2 : Equiv.Perm.sign (s3Ref * (s3Rot * s3Rot)) = -1 := by decide
  refine ⟨?_, ?_, ?_⟩
  · unfold groupFourier
    rw [hcard, s3_univ_eq, Finset.sum_insert hnodup.1, Finset.sum_insert hnodup.2.1,
      Finset.sum_insert hnodup.2.2.1, Finset.sum_insert hnodup.2.2.2.1,
      Finset.sum_insert hnodup.2.2.2.2, Finset.sum_singleton,
      hk1, hk2, hk3, hk4, hk5, hk6]
    ext i j; fin_cases i; fin_cases j
    simp [s3Rho0]
    ring
  · unfold groupFourier
    rw [hcard, s3_univ_eq, Finset.sum_insert hnodup.1, Finset.sum_insert hnodup.2.1,
      Finset.sum_insert hnodup.2.2.1, Finset.sum_insert hnodup.2.2.2.1,
      Finset.sum_insert hnodup.2.2.2.2, Finset.sum_singleton,
      hk1, hk2, hk3, hk4, hk5, hk6]
    ext i j; fin_cases i; fin_cases j
    simp [s3Rho1, hsRef, hsRefR, hsRefR2]
    ring
  · unfold groupFourier
    rw [hcard, s3_univ_eq, Finset.sum_insert hnodup.1, Finset.sum_insert hnodup.2.1,
      Finset.sum_insert hnodup.2.2.1, Finset.sum_insert hnodup.2.2.2.1,
      Finset.sum_insert hnodup.2.2.2.2, Finset.sum_singleton,
      hk1, hk2, hk3, hk4, hk5, hk6]
    simp_rw [s3Rho2_apply]
    have hV := s3Rho2Fun_vals
    rw [hV.1, hV.2.2.2.1, hV.2.2.2.2.1, hV.2.2.2.2.2]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [s3MatS, s3MatR]
    · norm_num
    · have h4 : s3Omega ^ 2 * s3Omega ^ 2 = s3Omega ^ 3 * s3Omega := by ring
      rw [h4, s3Omega_cube, one_mul]
      linear_combination -6 * s3Omega_sum
    · linear_combination -6 * s3Omega_sum
    · norm_num

private lemma s3_sobolev_diag (m : ℕ) (f : Equiv.Perm (Fin 3) → ℂ) :
    (1 / 6 : ℝ) * ∑ g : Equiv.Perm (Fin 3), ‖((fun u => u + s3Laplacian u)^[m] f) g‖ ^ 2 =
      (1 + 0 : ℝ) ^ (2 * m) * hsNormSq (groupFourier s3Rho0 f) +
      (1 + 6 : ℝ) ^ (2 * m) * hsNormSq (groupFourier s3Rho1 f) +
      2 * (1 + 3 : ℝ) ^ (2 * m) * hsNormSq (groupFourier s3Rho2 f) := by
  have hstep : (fun u => u + s3Laplacian u) = (fun u => u + haarConv s3LapKernel u) := by
    ext u g; simp [haarConv_s3LapKernel]
  have hmult : ∀ {d : ℕ} (ρ : Equiv.Perm (Fin 3) →* Matrix (Fin d) (Fin d) ℂ) (lam : ℝ),
      groupFourier ρ s3LapKernel = (lam : ℂ) • 1 →
      groupFourier ρ ((fun u => u + s3Laplacian u)^[m] f) =
        (((1 + lam) ^ m : ℝ) : ℂ) • groupFourier ρ f := by
    intro d ρ lam hlam
    rw [hstep]
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', groupFourier_add, groupFourier_haarConv, hlam,
        Matrix.smul_mul, one_mul, ih, smul_smul, ← add_smul]
      congr 1
      push_cast
      ring
  have hF := s3LapKernel_fourier
  rw [s3_plancherel,
    hmult s3Rho0 0 (by simpa using hF.1),
    hmult s3Rho1 6 (by simpa using hF.2.1),
    hmult s3Rho2 3 (by simpa using hF.2.2),
    hsNormSq_smul, hsNormSq_smul, hsNormSq_smul]
  have hnormPow : ∀ x : ℝ, 0 ≤ x → ‖(((x ^ m : ℝ) : ℂ))‖ ^ 2 = x ^ (2 * m) := by
    intro x hx
    rw [Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hx m), ← pow_mul, mul_comm m 2]
  rw [hnormPow (1 + 0) (by norm_num), hnormPow (1 + 6) (by norm_num),
    hnormPow (1 + 3) (by norm_num)]
  ring

/-!
## Part 3: Exact `su(2)` Hermitian Generators, Commutation Relations, and Casimir Eigenvalue
-/

private lemma su2Jplus_conjTranspose (n : ℕ) : (su2Jplus n)ᴴ = su2Jminus n := by
  ext k l
  simp only [su2Jplus, su2Jminus, Matrix.conjTranspose_apply, Matrix.of_apply]
  split_ifs <;> simp

private lemma su2Jminus_conjTranspose (n : ℕ) : (su2Jminus n)ᴴ = su2Jplus n := by
  rw [← su2Jplus_conjTranspose, Matrix.conjTranspose_conjTranspose]

private lemma su2Jz_conjTranspose (n : ℕ) : (su2Jz n)ᴴ = su2Jz n := by
  ext k l
  simp only [su2Jz, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  by_cases h : l = k
  · subst h
    simp
  · have h' : k ≠ l := Ne.symm h
    simp [h, h']

private lemma su2Jx_conjTranspose (n : ℕ) : (su2Jx n)ᴴ = su2Jx n := by
  unfold su2Jx
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
    su2Jplus_conjTranspose, su2Jminus_conjTranspose, add_comm (su2Jminus n) (su2Jplus n)]
  simp

private lemma su2Jy_conjTranspose (n : ℕ) : (su2Jy n)ᴴ = su2Jy n := by
  unfold su2Jy
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    su2Jplus_conjTranspose, su2Jminus_conjTranspose]
  have hstar : star (-(Complex.I / 2)) = Complex.I / 2 := by
    simp
    ring
  rw [hstar, ← neg_sub, smul_neg, ← neg_smul]

private lemma su2Jplus_mul_Jminus (n : ℕ) :
    su2Jplus n * su2Jminus n =
      Matrix.diagonal fun k : Fin (n + 1) =>
        ((k.val : ℂ) * ((n : ℂ) - k.val + 1)) := by
  ext k l
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  by_cases hk0 : k.val = 0
  · have hzero : ∀ p : Fin (n + 1), su2Jplus n k p * su2Jminus n p l = 0 := by
      intro p
      simp [su2Jplus, hk0]
    rw [Finset.sum_eq_zero (fun p _ => hzero p)]
    split_ifs <;> simp [hk0]
  · have hkpos : 0 < k.val := Nat.pos_of_ne_zero hk0
    let p0 : Fin (n + 1) := ⟨k.val - 1, by omega⟩
    rw [Finset.sum_eq_single p0]
    · simp only [su2Jplus, su2Jminus, Matrix.of_apply, p0]
      have hp0 : k.val = k.val - 1 + 1 := by omega
      rw [if_pos hp0]
      by_cases hkl : k = l
      · subst hkl
        rw [if_pos hp0, if_pos rfl]
        have hnonneg : (0 : ℝ) ≤ ((k.val - 1 : ℕ) + 1 : ℝ) * ((n : ℝ) - (k.val - 1 : ℕ)) := by
          have hk_le : k.val ≤ n := Nat.lt_succ_iff.mp k.isLt
          have hsub : (0 : ℝ) ≤ (n : ℝ) - (k.val - 1 : ℕ) := by
            have : (k.val - 1 : ℕ) ≤ n := by omega
            exact sub_nonneg.mpr (Nat.cast_le.mpr this)
          positivity
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hnonneg]
        have hcast : ((k.val - 1 : ℕ) : ℂ) = (k.val : ℂ) - 1 := by
          rw [Nat.cast_sub hkpos]; simp
        push_cast
        rw [hcast]
        ring
      · have hne : l.val ≠ k.val - 1 + 1 := fun h => hkl (Fin.ext (by omega))
        rw [if_neg hne, if_neg hkl, mul_zero]
    · intro p _ hpp0
      have hne : k.val ≠ p.val + 1 := fun h => hpp0 (Fin.ext (by simp [p0]; omega))
      simp [su2Jplus, hne]
    · intro h; exact absurd (Finset.mem_univ p0) h

private lemma su2Jminus_mul_Jplus (n : ℕ) :
    su2Jminus n * su2Jplus n =
      Matrix.diagonal fun k : Fin (n + 1) =>
        (((k.val : ℂ) + 1) * ((n : ℂ) - k.val)) := by
  ext k l
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  by_cases hkn : k.val = n
  · have hzero : ∀ p : Fin (n + 1), su2Jminus n k p * su2Jplus n p l = 0 := by
      intro p
      have hne : p.val ≠ k.val + 1 := by omega
      simp [su2Jminus, hne]
    rw [Finset.sum_eq_zero (fun p _ => hzero p)]
    split_ifs <;> simp [hkn]
  · have hklt : k.val < n := by omega
    let p0 : Fin (n + 1) := ⟨k.val + 1, by omega⟩
    rw [Finset.sum_eq_single p0]
    · simp only [su2Jplus, su2Jminus, Matrix.of_apply, p0, ↓reduceIte]
      by_cases hkl : k = l
      · subst hkl
        simp only [↓reduceIte]
        have hnonneg : (0 : ℝ) ≤ ((k.val : ℝ) + 1) * ((n : ℝ) - k.val) := by
          have : (k.val : ℝ) ≤ n := Nat.cast_le.mpr hklt.le
          nlinarith
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hnonneg]
        push_cast
        ring
      · have hne : k.val + 1 ≠ l.val + 1 := fun h => hkl (Fin.ext (by omega))
        rw [if_neg hne, if_neg hkl, mul_zero]
    · intro p _ hpp0
      have hne : p.val ≠ k.val + 1 := fun h => hpp0 (Fin.ext (by simp [p0]; omega))
      simp [su2Jminus, hne]
    · intro h; exact absurd (Finset.mem_univ p0) h

private lemma su2_comm_pm (n : ℕ) :
    su2Jplus n * su2Jminus n - su2Jminus n * su2Jplus n = (2 : ℂ) • su2Jz n := by
  rw [su2Jplus_mul_Jminus, su2Jminus_mul_Jplus, su2Jz]
  ext k l
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
  split_ifs with h
  · ring
  · simp

private lemma su2_comm_zp (n : ℕ) :
    su2Jz n * su2Jplus n - su2Jplus n * su2Jz n = su2Jplus n := by
  ext k l
  simp only [Matrix.sub_apply, su2Jz, Matrix.diagonal_mul, Matrix.mul_diagonal]
  simp only [su2Jplus, Matrix.of_apply]
  split_ifs with h
  · have hcast : (k.val : ℂ) = (l.val : ℂ) + 1 := by exact_mod_cast h
    rw [hcast]; ring
  · simp

private lemma su2_comm_zm (n : ℕ) :
    su2Jz n * su2Jminus n - su2Jminus n * su2Jz n = -su2Jminus n := by
  ext k l
  simp only [Matrix.sub_apply, Matrix.neg_apply, su2Jz, Matrix.diagonal_mul, Matrix.mul_diagonal]
  simp only [su2Jminus, Matrix.of_apply]
  split_ifs with h
  · have hcast : (l.val : ℂ) = (k.val : ℂ) + 1 := by exact_mod_cast h
    rw [hcast]; ring
  · simp

private lemma su2_algebra_and_casimir (n : ℕ) :
    (su2Jx n)ᴴ = su2Jx n ∧ (su2Jy n)ᴴ = su2Jy n ∧ (su2Jz n)ᴴ = su2Jz n ∧
    su2Jx n * su2Jy n - su2Jy n * su2Jx n = Complex.I • su2Jz n ∧
    su2Jy n * su2Jz n - su2Jz n * su2Jy n = Complex.I • su2Jx n ∧
    su2Jz n * su2Jx n - su2Jx n * su2Jz n = Complex.I • su2Jy n ∧
    su2Casimir n = (su2CasimirEig n : ℂ) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := by
  have hxy : su2Jx n * su2Jy n - su2Jy n * su2Jx n = Complex.I • su2Jz n := by
    unfold su2Jx su2Jy
    have hpm := su2_comm_pm n
    have hexp :
        ((2 : ℂ)⁻¹) • (su2Jplus n + su2Jminus n) * (-(Complex.I / 2)) • (su2Jplus n - su2Jminus n) -
        (-(Complex.I / 2)) • (su2Jplus n - su2Jminus n) * ((2 : ℂ)⁻¹) • (su2Jplus n + su2Jminus n) =
        (Complex.I / 2) • (su2Jplus n * su2Jminus n - su2Jminus n * su2Jplus n) := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.add_apply, smul_eq_mul]
      ring
    rw [hexp, hpm, smul_smul]
    congr 1
    ring
  have hyz : su2Jy n * su2Jz n - su2Jz n * su2Jy n = Complex.I • su2Jx n := by
    unfold su2Jx su2Jy
    have hzp := su2_comm_zp n
    have hzm := su2_comm_zm n
    ext i j
    have hp := congr_fun (congr_fun hzp i) j
    have hm := congr_fun (congr_fun hzm i) j
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.add_apply,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.sub_mul, Matrix.mul_sub, smul_eq_mul] at hp hm ⊢
    linear_combination (Complex.I / 2) * hp - (Complex.I / 2) * hm
  have hzx : su2Jz n * su2Jx n - su2Jx n * su2Jz n = Complex.I • su2Jy n := by
    unfold su2Jx su2Jy
    have hzp := su2_comm_zp n
    have hzm := su2_comm_zm n
    ext i j
    have hp := congr_fun (congr_fun hzp i) j
    have hm := congr_fun (congr_fun hzm i) j
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.add_apply,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.add_mul, Matrix.mul_add, smul_eq_mul] at hp hm ⊢
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination (2 : ℂ)⁻¹ * hp + (2 : ℂ)⁻¹ * hm +
      ((su2Jplus n i j - su2Jminus n i j) / 2) * hI2
  have hcas : su2Casimir n = (su2CasimirEig n : ℂ) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := by
    unfold su2Casimir su2Jx su2Jy su2CasimirEig
    have hxy_sq :
        ((2 : ℂ)⁻¹) • (su2Jplus n + su2Jminus n) * ((2 : ℂ)⁻¹) • (su2Jplus n + su2Jminus n) +
        (-(Complex.I / 2)) • (su2Jplus n - su2Jminus n) * (-(Complex.I / 2)) • (su2Jplus n - su2Jminus n) =
        ((2 : ℂ)⁻¹) • (su2Jplus n * su2Jminus n + su2Jminus n * su2Jplus n) := by
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.add_mul, Matrix.mul_add,
        Matrix.sub_mul, Matrix.mul_sub, smul_eq_mul]
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination
        ((su2Jplus n * su2Jplus n) i j - (su2Jplus n * su2Jminus n) i j -
         (su2Jminus n * su2Jplus n) i j + (su2Jminus n * su2Jminus n) i j) / 4 * hI2
    rw [hxy_sq, su2Jplus_mul_Jminus, su2Jminus_mul_Jplus, su2Jz]
    ext k l
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs with h
    · push_cast; ring
    · simp
  exact ⟨su2Jx_conjTranspose n, su2Jy_conjTranspose n, su2Jz_conjTranspose n, hxy, hyz, hzx, hcas⟩

/-!
## Part 4: `SU(2)` Peter–Weyl Casimir Sobolev Space & Sharp Embedding Threshold `s > 3/2`
-/

private lemma su2_casimir_bounds (n : ℕ) :
    ((n + 1 : ℝ) ^ 2) / 4 ≤ 1 + su2CasimirEig n ∧
    1 + su2CasimirEig n ≤ (n + 1 : ℝ) ^ 2 ∧
    (1 : ℝ) ≤ 1 + su2CasimirEig n := by
  unfold su2CasimirEig
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  constructor
  · nlinarith
  constructor
  · nlinarith
  · nlinarith

private lemma summable_nat_succ_rpow_inv (p : ℝ) :
    Summable (fun n : ℕ => (((n : ℝ) + 1) ^ p)⁻¹) ↔ 1 < p := by
  have h := Real.summable_nat_rpow_inv (p := p)
  rw [← summable_nat_add_iff 1] at h
  simpa [Nat.cast_add, Nat.cast_one] using h

private lemma su2EmbedWeight_summable_iff (s : ℝ) :
    Summable (su2EmbedWeight s) ↔ (3 : ℝ) / 2 < s := by
  constructor
  · intro hsum
    by_contra hle
    push Not at hle
    by_cases hs0 : s ≤ 0
    · have hge1 : ∀ n : ℕ, (1 : ℝ) ≤ su2EmbedWeight s n := by
        intro n
        unfold su2EmbedWeight su2SobolevWeight
        have hb := su2_casimir_bounds n
        have hden_pos : 0 < (1 + su2CasimirEig n) ^ s :=
          Real.rpow_pos_of_pos (by linarith [hb.2.2]) s
        have hw_le : (1 + su2CasimirEig n) ^ s ≤ 1 := by
          calc (1 + su2CasimirEig n) ^ s
              ≤ (1 : ℝ) ^ s := Real.rpow_le_rpow_of_nonpos zero_lt_one hb.2.2 hs0
            _ = 1 := Real.one_rpow s
        rw [le_div_iff₀ hden_pos, one_mul]
        have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith
      have hzero := hsum.tendsto_atTop_zero
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hzero (1 / 2) (by norm_num)
      have h1 := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith [hge1 N])] at h1
      linarith [hge1 N]
    · push Not at hs0
      have hnonneg : ∀ n : ℕ, 0 ≤ (((n : ℝ) + 1) ^ (2 * s - 2))⁻¹ := fun n => by positivity
      have hbound : ∀ n : ℕ, (((n : ℝ) + 1) ^ (2 * s - 2))⁻¹ ≤ su2EmbedWeight s n := by
        intro n
        unfold su2EmbedWeight su2SobolevWeight
        have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hb := su2_casimir_bounds n
        have hden_pos : 0 < (1 + su2CasimirEig n) ^ s :=
          Real.rpow_pos_of_pos (by linarith [hb.2.2]) s
        have hpow_le : (1 + su2CasimirEig n) ^ s ≤ ((n : ℝ) + 1) ^ (2 * s) := by
          calc (1 + su2CasimirEig n) ^ s
              ≤ ((n + 1 : ℝ) ^ 2) ^ s := Real.rpow_le_rpow (by linarith [hb.2.2]) hb.2.1 hs0.le
            _ = ((n : ℝ) + 1) ^ (2 * s) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]; norm_num
        rw [le_div_iff₀ hden_pos]
        calc (((n : ℝ) + 1) ^ (2 * s - 2))⁻¹ * (1 + su2CasimirEig n) ^ s
            ≤ (((n : ℝ) + 1) ^ (2 * s - 2))⁻¹ * ((n : ℝ) + 1) ^ (2 * s) :=
              mul_le_mul_of_nonneg_left hpow_le (by positivity)
          _ = ((n : ℝ) + 1) ^ (-(2 * s - 2) + 2 * s) := by
              rw [← Real.rpow_neg hpos.le, ← Real.rpow_add hpos]
          _ = ((n : ℝ) + 1) ^ (2 : ℝ) := by ring_nf
          _ = (n + 1 : ℝ) ^ 2 := by norm_cast
      exact absurd ((summable_nat_succ_rpow_inv (2 * s - 2)).mp
        (hsum.of_nonneg_of_le hnonneg hbound)) (by linarith)
  · intro hs
    have hs0 : 0 < s := by linarith
    have hbase : Summable (fun n : ℕ => (4 : ℝ) ^ s * (((n : ℝ) + 1) ^ (2 * s - 2))⁻¹) :=
      ((summable_nat_succ_rpow_inv (2 * s - 2)).mpr (by linarith)).mul_left ((4 : ℝ) ^ s)
    refine hbase.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
    · unfold su2EmbedWeight su2SobolevWeight
      have h1 : 0 < 1 + su2CasimirEig n := by linarith [(su2_casimir_bounds n).2.2]
      positivity
    · unfold su2EmbedWeight su2SobolevWeight
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hb := su2_casimir_bounds n
      have hden_pos : 0 < (1 + su2CasimirEig n) ^ s := Real.rpow_pos_of_pos (by linarith [hb.2.2]) s
      have hden_ge : ((n : ℝ) + 1) ^ (2 * s) / (4 : ℝ) ^ s ≤ (1 + su2CasimirEig n) ^ s := by
        calc ((n : ℝ) + 1) ^ (2 * s) / (4 : ℝ) ^ s
            = (((n + 1 : ℝ) ^ 2) / 4) ^ s := by
                rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_natCast,
                  ← Real.rpow_mul hpos.le]
                norm_num
          _ ≤ (1 + su2CasimirEig n) ^ s :=
                Real.rpow_le_rpow (by positivity) hb.1 hs0.le
      rw [div_le_iff₀ hden_pos]
      calc (n + 1 : ℝ) ^ 2
          = ((n : ℝ) + 1) ^ (2 : ℝ) := by norm_cast
        _ = (((n : ℝ) + 1) ^ (2 * s - 2))⁻¹ * ((n : ℝ) + 1) ^ (2 * s) := by
              rw [← Real.rpow_neg hpos.le, ← Real.rpow_add hpos]
              ring_nf
        _ = (4 : ℝ) ^ s * (((n : ℝ) + 1) ^ (2 * s - 2))⁻¹ *
              (((n : ℝ) + 1) ^ (2 * s) / (4 : ℝ) ^ s) := by
              have h4 : (4 : ℝ) ^ s ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) s).ne'
              field_simp
        _ ≤ (4 : ℝ) ^ s * (((n : ℝ) + 1) ^ (2 * s - 2))⁻¹ * (1 + su2CasimirEig n) ^ s :=
              mul_le_mul_of_nonneg_left hden_ge (by positivity)

private lemma tsum_cauchy_schwarz {a b : ℕ → ℝ}
    (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n)
    (hsa : Summable fun n => a n ^ 2) (hsb : Summable fun n => b n ^ 2) :
    Summable (fun n => a n * b n) ∧
    (∑' n, a n * b n) ^ 2 ≤ (∑' n, a n ^ 2) * (∑' n, b n ^ 2) := by
  have hsab : Summable fun n => a n * b n := by
    have hdom : Summable fun n => (a n ^ 2 + b n ^ 2) / 2 := (hsa.add hsb).div_const 2
    refine hdom.of_nonneg_of_le (fun n => mul_nonneg (ha n) (hb n)) (fun n => ?_)
    nlinarith [sq_nonneg (a n - b n)]
  refine ⟨hsab, ?_⟩
  set A := ∑' n, a n ^ 2
  set B := ∑' n, b n ^ 2
  set C := ∑' n, a n * b n
  have hA_nonneg : 0 ≤ A := tsum_nonneg fun n => sq_nonneg (a n)
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * C + B := by
    intro t
    have h1 : Summable fun n => t ^ 2 * a n ^ 2 := hsa.mul_left (t ^ 2)
    have h2 : Summable fun n => 2 * t * (a n * b n) := hsab.mul_left (2 * t)
    have hsum : (∑' n, (t * a n - b n) ^ 2) = t ^ 2 * A - 2 * t * C + B := by
      have heq : (fun n => (t * a n - b n) ^ 2) =
          fun n => t ^ 2 * a n ^ 2 - 2 * t * (a n * b n) + b n ^ 2 := by
        ext n; ring
      rw [heq, (h1.sub h2).tsum_add hsb, h1.tsum_sub h2, tsum_mul_left, tsum_mul_left]
    rw [← hsum]
    exact tsum_nonneg fun n => sq_nonneg _
  by_cases hA0 : A = 0
  · have hC0 : C = 0 := by
      by_contra hCne
      have h := hquad ((B + 1) / (2 * C))
      rw [hA0, mul_zero, zero_sub] at h
      have hmul : 2 * ((B + 1) / (2 * C)) * C = B + 1 := by field_simp
      linarith
    rw [hA0, hC0]; norm_num
  · have hApos : 0 < A := lt_of_le_of_ne hA_nonneg (Ne.symm hA0)
    have h := hquad (C / A)
    have hsimp : (C / A) ^ 2 * A - 2 * (C / A) * C + B = (A * B - C ^ 2) / A := by
      field_simp
      ring
    rw [hsimp, div_nonneg_iff] at h
    rcases h with ⟨hnum, _⟩ | ⟨_, hneg⟩
    · linarith
    · linarith

private lemma trace_mul_unitary_le {d : ℕ}
    (M U : Matrix (Fin d) (Fin d) ℂ) (hU : Uᴴ * U = 1) :
    ‖(M * U).trace‖ ≤ Real.sqrt (d : ℝ) * hsNorm M := by
  have hU_hs : hsNormSq U = (d : ℝ) := by
    unfold hsNormSq
    rw [hU]
    simp [Matrix.trace, Matrix.diag_apply]
  have htr : ‖(M * U).trace‖ ≤ ∑ p : Fin d × Fin d, ‖M p.1 p.2‖ * ‖U p.2 p.1‖ := by
    simp only [Matrix.trace, Matrix.diag_apply]
    calc ‖∑ i : Fin d, (M * U) i i‖
        ≤ ∑ i : Fin d, ‖(M * U) i i‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin d, ∑ j : Fin d, ‖M i j‖ * ‖U j i‖ := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [Matrix.mul_apply]
            calc ‖∑ j : Fin d, M i j * U j i‖
                ≤ ∑ j : Fin d, ‖M i j * U j i‖ := norm_sum_le _ _
              _ = ∑ j : Fin d, ‖M i j‖ * ‖U j i‖ := by simp_rw [norm_mul]
      _ = ∑ p : Fin d × Fin d, ‖M p.1 p.2‖ * ‖U p.2 p.1‖ := by
            rw [← Finset.sum_product']
            rfl
  have hcs : (∑ p : Fin d × Fin d, ‖M p.1 p.2‖ * ‖U p.2 p.1‖) ^ 2 ≤
      (d : ℝ) * hsNormSq M := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d × Fin d))
      (fun p => ‖M p.1 p.2‖) (fun p => ‖U p.2 p.1‖)
    have hMsum : (∑ p : Fin d × Fin d, ‖M p.1 p.2‖ ^ 2) = hsNormSq M := by
      rw [hsNormSq_eq_sum, ← Finset.sum_product']
      rfl
    have hUsum : (∑ p : Fin d × Fin d, ‖U p.2 p.1‖ ^ 2) = hsNormSq U := by
      rw [hsNormSq_eq_sum]
      calc (∑ p : Fin d × Fin d, ‖U p.2 p.1‖ ^ 2)
          = ∑ i : Fin d, ∑ j : Fin d, ‖U j i‖ ^ 2 := by
              rw [← Finset.sum_product']; rfl
        _ = ∑ j : Fin d, ∑ i : Fin d, ‖U j i‖ ^ 2 := Finset.sum_comm
    rw [hMsum, hUsum, hU_hs, mul_comm] at h
    exact h
  have hsqrt : ∑ p : Fin d × Fin d, ‖M p.1 p.2‖ * ‖U p.2 p.1‖ ≤ Real.sqrt (d : ℝ) * hsNorm M := by
    unfold hsNorm
    rw [← Real.sqrt_mul (Nat.cast_nonneg d)]
    exact Real.le_sqrt_of_sq_le hcs
  exact le_trans htr hsqrt

private lemma su2_sobolev_embedding (s : ℝ) (hs : (3 : ℝ) / 2 < s)
    (c : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hc : Summable (su2SobolevTerm s c)) :
    Summable (su2WienerTerm c) ∧
    (∑' n, su2WienerTerm c n) ^ 2 ≤
      (∑' n, su2EmbedWeight s n) * (∑' n, su2SobolevTerm s c n) ∧
    ∀ U : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
      (∀ n, (U n)ᴴ * U n = 1) →
      Summable (fun n : ℕ => ((n : ℂ) + 1) * (c n * U n).trace) ∧
      ‖∑' n : ℕ, ((n : ℂ) + 1) * (c n * U n).trace‖ ≤
        Real.sqrt (∑' n, su2EmbedWeight s n) * Real.sqrt (∑' n, su2SobolevTerm s c n) := by
  let a : ℕ → ℝ := fun n => (n + 1 : ℝ) / Real.sqrt (su2SobolevWeight s n)
  let b : ℕ → ℝ := fun n => Real.sqrt (n + 1 : ℝ) * Real.sqrt (su2SobolevWeight s n) * hsNorm (c n)
  have hw_pos : ∀ n : ℕ, 0 < su2SobolevWeight s n := fun n => by
    unfold su2SobolevWeight
    exact Real.rpow_pos_of_pos (by linarith [(su2_casimir_bounds n).2.2]) s
  have ha_sq : (fun n => a n ^ 2) = su2EmbedWeight s := by
    ext n
    simp only [a, su2EmbedWeight, div_pow, Real.sq_sqrt (hw_pos n).le]
  have hb_sq : (fun n => b n ^ 2) = su2SobolevTerm s c := by
    ext n
    simp only [b, su2SobolevTerm, hsNorm, mul_pow,
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1),
      Real.sq_sqrt (hw_pos n).le,
      Real.sq_sqrt (hsNormSq_nonneg (c n))]
  have hab : (fun n => a n * b n) = su2WienerTerm c := by
    ext n
    simp only [a, b, su2WienerTerm]
    have hsq_ne : Real.sqrt (su2SobolevWeight s n) ≠ 0 := (Real.sqrt_pos.mpr (hw_pos n)).ne'
    field_simp
  have hW_sum : Summable (su2EmbedWeight s) := (su2EmbedWeight_summable_iff s).mpr hs
  have hcs := tsum_cauchy_schwarz
    (a := a) (b := b)
    (fun n => by positivity)
    (fun n => by unfold b hsNorm; positivity)
    (by rw [ha_sq]; exact hW_sum)
    (by rw [hb_sq]; exact hc)
  rw [hab, ha_sq, hb_sq] at hcs
  refine ⟨hcs.1, hcs.2, fun U hU => ?_⟩
  have hnorm_le : ∀ n : ℕ, ‖((n : ℂ) + 1) * (c n * U n).trace‖ ≤ su2WienerTerm c n := by
    intro n
    rw [norm_mul]
    have hcast : ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 := by
      have : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [hcast]
    have htr := trace_mul_unitary_le (c n) (U n) (hU n)
    have hnat : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; rfl
    rw [hnat] at htr
    unfold su2WienerTerm
    calc ((n : ℝ) + 1) * ‖(c n * U n).trace‖
        ≤ ((n : ℝ) + 1) * (Real.sqrt ((n : ℝ) + 1) * hsNorm (c n)) :=
          mul_le_mul_of_nonneg_left htr (by positivity)
      _ = (n + 1 : ℝ) * Real.sqrt (n + 1 : ℝ) * hsNorm (c n) := by ring
  have hU_sum : Summable fun n : ℕ => ((n : ℂ) + 1) * (c n * U n).trace :=
    Summable.of_norm_bounded hcs.1 hnorm_le
  refine ⟨hU_sum, ?_⟩
  have hW_nonneg : 0 ≤ ∑' n, su2EmbedWeight s n := tsum_nonneg fun n => by
    unfold su2EmbedWeight; exact div_nonneg (sq_nonneg _) (hw_pos n).le
  calc ‖∑' n : ℕ, ((n : ℂ) + 1) * (c n * U n).trace‖
      ≤ ∑' n : ℕ, ‖((n : ℂ) + 1) * (c n * U n).trace‖ := norm_tsum_le_tsum_norm hU_sum.norm
    _ ≤ ∑' n : ℕ, su2WienerTerm c n := hU_sum.norm.tsum_le_tsum hnorm_le hcs.1
    _ ≤ Real.sqrt ((∑' n, su2EmbedWeight s n) * (∑' n, su2SobolevTerm s c n)) :=
          Real.le_sqrt_of_sq_le hcs.2
    _ = Real.sqrt (∑' n, su2EmbedWeight s n) * Real.sqrt (∑' n, su2SobolevTerm s c n) :=
          Real.sqrt_mul hW_nonneg _

private lemma su2_sobolev_sharp (s : ℝ) (hs : s ≤ (3 : ℝ) / 2) :
    ∃ c : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
      Summable (su2SobolevTerm s c) ∧ ¬ Summable (su2WienerTerm c) := by
  let a : ℕ → ℝ := fun n => 1 / (((n : ℝ) + 1) ^ 3 * Real.log ((n : ℝ) + 2))
  let c : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
    fun n => (a n : ℂ) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
  have hlog_pos : ∀ n : ℕ, 0 < Real.log ((n : ℝ) + 2) := fun n =>
    Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have ha_pos : ∀ n : ℕ, 0 < a n := fun n => by
    dsimp [a]
    have := hlog_pos n
    positivity
  have h1_hs : ∀ n : ℕ, hsNormSq (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) = (n : ℝ) + 1 := by
    intro n
    unfold hsNormSq
    simp [Matrix.trace, Matrix.diag_apply]
  have hc_hsSq : ∀ n : ℕ, hsNormSq (c n) = a n ^ 2 * ((n : ℝ) + 1) := by
    intro n
    change hsNormSq ((a n : ℂ) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) = _
    rw [hsNormSq_smul, Complex.norm_real, Real.norm_of_nonneg (ha_pos n).le, h1_hs]
  have hc_hs : ∀ n : ℕ, hsNorm (c n) = a n * Real.sqrt ((n : ℝ) + 1) := by
    intro n
    unfold hsNorm
    rw [hc_hsSq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (ha_pos n).le]
  refine ⟨c, ?_, ?_⟩
  · let g : ℕ → ℝ := fun n => 1 / (((n : ℝ) + 1) * (Real.log ((n : ℝ) + 2)) ^ 2)
    have hg_nonneg : ∀ n : ℕ, 0 ≤ g n := fun n => by
      dsimp [g]; have := hlog_pos n; positivity
    have hg_anti : Antitone g := by
      intro m n hmn
      dsimp [g]
      have hm_le : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
      have hlog_m : 0 < Real.log ((m : ℝ) + 2) := hlog_pos m
      have hlog_le : Real.log ((m : ℝ) + 2) ≤ Real.log ((n : ℝ) + 2) :=
        Real.log_le_log (by positivity) (by linarith)
      refine one_div_le_one_div_of_le (by positivity) ?_
      have hsq : Real.log ((m : ℝ) + 2) ^ 2 ≤ Real.log ((n : ℝ) + 2) ^ 2 := by nlinarith
      nlinarith
    have hg_sum : Summable g := by
      rw [← summable_condensed_iff_of_nonneg hg_nonneg (fun _ _ _ h => hg_anti h)]
      rw [← summable_nat_add_iff 1]
      have hdom : Summable fun k : ℕ =>
          (1 / (Real.log 2) ^ 2) * (((k : ℝ) + 1) ^ (2 : ℝ))⁻¹ :=
        ((summable_nat_succ_rpow_inv 2).mpr (by norm_num)).mul_left _
      refine hdom.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
      dsimp [g]
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
      have hlog_ge : ((k : ℝ) + 1) * Real.log 2 ≤ Real.log ((2 : ℝ) ^ (k + 1) + 2) := by
        calc ((k : ℝ) + 1) * Real.log 2
            = Real.log ((2 : ℝ) ^ (k + 1)) := by
                rw [Real.log_pow]; push_cast; ring
          _ ≤ Real.log ((2 : ℝ) ^ (k + 1) + 2) :=
                Real.log_le_log h2k_pos (by linarith)
      have hden1 : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ (k + 1) + 1 := by linarith
      have hkl : 0 ≤ ((k : ℝ) + 1) * Real.log 2 := by positivity
      have hden2 : (((k : ℝ) + 1) * Real.log 2) ^ 2 ≤ (Real.log ((2 : ℝ) ^ (k + 1) + 2)) ^ 2 := by
        nlinarith
      have hnat2 : ((2 ^ (k + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (k + 1) := by push_cast; rfl
      rw [hnat2]
      calc (2 : ℝ) ^ (k + 1) * (1 / (((2 : ℝ) ^ (k + 1) + 1) * (Real.log ((2 : ℝ) ^ (k + 1) + 2)) ^ 2))
          ≤ (2 : ℝ) ^ (k + 1) * (1 / ((2 : ℝ) ^ (k + 1) * (((k : ℝ) + 1) * Real.log 2) ^ 2)) := by
            refine mul_le_mul_of_nonneg_left ?_ h2k_pos.le
            refine one_div_le_one_div_of_le (by positivity) ?_
            nlinarith
        _ = (1 / (Real.log 2) ^ 2) * (((k : ℝ) + 1) ^ (2 : ℝ))⁻¹ := by
            have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
            have hpow2 : ((k : ℝ) + 1) ^ (2 : ℝ) = ((k : ℝ) + 1) ^ 2 := by norm_cast
            rw [hpow2]
            field_simp
    refine hg_sum.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
    · unfold su2SobolevTerm su2SobolevWeight
      have h1 : 0 < 1 + su2CasimirEig n := by linarith [(su2_casimir_bounds n).2.2]
      have := hsNormSq_nonneg (c n)
      positivity
    · unfold su2SobolevTerm su2SobolevWeight
      rw [hc_hsSq]
      have hb := su2_casimir_bounds n
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hw_le : (1 + su2CasimirEig n) ^ s ≤ ((n : ℝ) + 1) ^ 3 := by
        calc (1 + su2CasimirEig n) ^ s
            ≤ (1 + su2CasimirEig n) ^ ((3 : ℝ) / 2) :=
              Real.rpow_le_rpow_of_exponent_le hb.2.2 hs
          _ ≤ ((n + 1 : ℝ) ^ 2) ^ ((3 : ℝ) / 2) :=
              Real.rpow_le_rpow (by linarith [hb.2.2]) hb.2.1 (by norm_num)
          _ = ((n : ℝ) + 1) ^ (3 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]; norm_num
          _ = ((n : ℝ) + 1) ^ 3 := by norm_cast
      dsimp [a, g]
      have hlog := hlog_pos n
      have hfac : 0 ≤ (1 / (((n : ℝ) + 1) ^ 3 * Real.log ((n : ℝ) + 2))) ^ 2 * ((n : ℝ) + 1) := by
        positivity
      calc (n + 1 : ℝ) * (1 + su2CasimirEig n) ^ s *
            ((1 / (((n : ℝ) + 1) ^ 3 * Real.log ((n : ℝ) + 2))) ^ 2 * ((n : ℝ) + 1))
          ≤ (n + 1 : ℝ) * ((n : ℝ) + 1) ^ 3 *
            ((1 / (((n : ℝ) + 1) ^ 3 * Real.log ((n : ℝ) + 2))) ^ 2 * ((n : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw_le hpos.le) hfac
        _ = 1 / (((n : ℝ) + 1) * (Real.log ((n : ℝ) + 2)) ^ 2) := by
            field_simp
  · intro hW
    let f : ℕ → ℝ := fun n => 1 / (((n : ℝ) + 2) * Real.log ((n : ℝ) + 2))
    have hf_nonneg : ∀ n : ℕ, 0 ≤ f n := fun n => by
      dsimp [f]; have := hlog_pos n; positivity
    have hf_anti : Antitone f := by
      intro m n hmn
      dsimp [f]
      have hm_le : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
      have hlog_m : 0 < Real.log ((m : ℝ) + 2) := hlog_pos m
      have hlog_le : Real.log ((m : ℝ) + 2) ≤ Real.log ((n : ℝ) + 2) :=
        Real.log_le_log (by positivity) (by linarith)
      refine one_div_le_one_div_of_le (by positivity) ?_
      nlinarith
    have hf_le : ∀ n : ℕ, f n ≤ su2WienerTerm c n := by
      intro n
      unfold su2WienerTerm
      rw [hc_hs]
      have hsq : Real.sqrt (n + 1 : ℝ) * (a n * Real.sqrt (n + 1 : ℝ)) =
          a n * ((n : ℝ) + 1) := by
        calc Real.sqrt (n + 1 : ℝ) * (a n * Real.sqrt (n + 1 : ℝ))
            = a n * (Real.sqrt (n + 1 : ℝ) * Real.sqrt (n + 1 : ℝ)) := by ring
          _ = a n * ((n : ℝ) + 1) := by rw [Real.mul_self_sqrt (by positivity)]
      rw [mul_assoc, hsq]
      dsimp [a, f]
      have hlog := hlog_pos n
      have hsimp : ((n : ℝ) + 1) * (1 / (((n : ℝ) + 1) ^ 3 * Real.log ((n : ℝ) + 2)) * ((n : ℝ) + 1)) =
          1 / (((n : ℝ) + 1) * Real.log ((n : ℝ) + 2)) := by
        field_simp
      rw [hsimp]
      refine one_div_le_one_div_of_le (by positivity) ?_
      nlinarith
    have hf_sum : Summable f := hW.of_nonneg_of_le hf_nonneg hf_le
    rw [← summable_condensed_iff_of_nonneg hf_nonneg (fun _ _ _ h => hf_anti h)] at hf_sum
    have hshift : Summable fun k : ℕ => (2 : ℝ) ^ (k + 1) * f (2 ^ (k + 1)) :=
      (summable_nat_add_iff 1).mpr hf_sum
    have hharm : Summable fun k : ℕ => (1 / (4 * Real.log 2)) * (((k : ℝ) + 1) ^ (1 : ℝ))⁻¹ := by
      refine hshift.of_nonneg_of_le (fun k => by have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity) (fun k => ?_)
      dsimp [f]
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have h2k_ge : (2 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
        have : (2 : ℝ) ^ (1 : ℕ) ≤ (2 : ℝ) ^ (k + 1) :=
          pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ (Nat.zero_le k))
        simpa using this
      have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by linarith
      have hsum_le : (2 : ℝ) ^ (k + 1) + 2 ≤ (2 : ℝ) ^ (k + 2) := by
        rw [pow_succ (2 : ℝ) (k + 1)]; linarith
      have hlog_le : Real.log ((2 : ℝ) ^ (k + 1) + 2) ≤ ((k : ℝ) + 2) * Real.log 2 := by
        calc Real.log ((2 : ℝ) ^ (k + 1) + 2)
            ≤ Real.log ((2 : ℝ) ^ (k + 2)) := Real.log_le_log (by positivity) hsum_le
          _ = ((k : ℝ) + 2) * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
      have hlog_k : 0 < Real.log ((2 : ℝ) ^ (k + 1) + 2) := Real.log_pos (by linarith)
      have hden_le : (((2 : ℝ) ^ (k + 1) + 2) * Real.log ((2 : ℝ) ^ (k + 1) + 2)) ≤
          (2 * (2 : ℝ) ^ (k + 1)) * (2 * ((k : ℝ) + 1) * Real.log 2) := by
        have h1 : (2 : ℝ) ^ (k + 1) + 2 ≤ 2 * (2 : ℝ) ^ (k + 1) := by linarith
        have h2 : Real.log ((2 : ℝ) ^ (k + 1) + 2) ≤ 2 * ((k : ℝ) + 1) * Real.log 2 := by
          have hk : (k : ℝ) + 2 ≤ 2 * ((k : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) k]
          nlinarith
        nlinarith
      have hnat2 : ((2 ^ (k + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (k + 1) := by push_cast; rfl
      rw [hnat2]
      have hEq : (1 / (4 * Real.log 2)) * (((k : ℝ) + 1) ^ (1 : ℝ))⁻¹ =
          (2 : ℝ) ^ (k + 1) * (1 / ((2 * (2 : ℝ) ^ (k + 1)) * (2 * ((k : ℝ) + 1) * Real.log 2))) := by
        rw [Real.rpow_one]
        field_simp
        ring
      rw [hEq]
      refine mul_le_mul_of_nonneg_left ?_ h2k_pos.le
      exact one_div_le_one_div_of_le (by positivity) hden_le
    have hharm' : Summable fun k : ℕ => (((k : ℝ) + 1) ^ (1 : ℝ))⁻¹ := by
      have hne : (1 / (4 * Real.log 2)) ≠ 0 := by
        have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
      exact (summable_mul_left_iff hne).mp hharm
    exact absurd ((summable_nat_succ_rpow_inv 1).mp hharm') (by norm_num)

theorem OMA.solution : type_of% @OMA.S_mo_294546.main :=
  ⟨⟨circle_deriv_fourier, circle_parseval_deriv, circle_sobolev_equiv⟩,
   ⟨finite_group_schur_multiplier,
    ⟨s3Rho0, s3Rho1, s3Rho2,
     s3Rho0_unitary_irrep.1, s3Rho0_unitary_irrep.2,
     s3Rho1_unitary_irrep.1, s3Rho1_unitary_irrep.2,
     s3Rho2_unitary_irrep.1, s3Rho2_unitary_irrep.2,
     s3_peter_weyl_inversion, s3_plancherel, s3_sobolev_diag⟩⟩,
   su2_algebra_and_casimir,
   ⟨su2EmbedWeight_summable_iff, su2_sobolev_embedding, su2_sobolev_sharp⟩⟩
