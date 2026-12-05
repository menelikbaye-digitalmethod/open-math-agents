import OMAReductions.R_Transcendental_transcendental_gamma_one_div_six_R2

/-!
# Proof of Transcendental.transcendental_gamma_one_div_six.R2.H2

We construct the triangular `PeriodPair` with `ω₁ = ρ` and `ω₂ = 1`, prove that `℘(u)` and `℘'(u)`
are real on `ℝ`, establish positivity of `e₁ = ℘(1/2)` from the `q`-expansion of `E₆(ρ)` and
`g₂ = 0`, deduce `℘(u) > e₁` and `℘'(u) = -2 √(℘(u)³ - e₁³)` on `(0, 1/2)`, and evaluate the
improper elliptic integral via the substitution `x = ℘(u) / e₁`.
-/

section OMATranscendentalGammaSixH2

open UpperHalfPlane ModularGroup ModularForm EisensteinSeries Real Set MeasureTheory Filter
open scoped MatrixGroups ModularForm Topology

private noncomputable def triPeriod : PeriodPair where
  ω₁ := (ρ : ℂ)
  ω₂ := 1
  indep := by
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have him := congrArg Complex.im hab
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, Complex.one_im, mul_zero, Complex.zero_im] at him
    have ha : a = 0 := (mul_eq_zero.mp him).resolve_right ρ.im_pos.ne'
    subst ha
    simpa using hab

private lemma real_notMem_triLattice {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    (u : ℂ) ∉ triPeriod.lattice := by
  intro hm
  obtain ⟨m, n, heq⟩ := PeriodPair.mem_lattice.mp hm
  change (m : ℂ) * (ρ : ℂ) + (n : ℂ) * 1 = (u : ℂ) at heq
  have him := congrArg Complex.im heq
  simp only [mul_one, Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
    zero_mul, add_zero, Complex.ofReal_im] at him
  have hm0 : (m : ℝ) = 0 := (mul_eq_zero.mp him).resolve_right ρ.im_pos.ne'
  have hmz : m = 0 := Int.cast_eq_zero.mp hm0
  subst hmz
  have hre := congrArg Complex.re heq
  simp only [Int.cast_zero, zero_mul, zero_add, mul_one, Complex.intCast_re,
    Complex.ofReal_re] at hre
  have h0n : (0 : ℤ) < n := by exact_mod_cast (hre ▸ hu0 : (0 : ℝ) < (n : ℝ))
  have hn1 : n < 1 := by exact_mod_cast (hre ▸ hu1 : (n : ℝ) < (1 : ℝ))
  omega

private lemma star_rho : star (ρ : ℂ) = -(ρ : ℂ) - 1 := by
  apply Complex.ext <;> norm_num [ρ]

private lemma star_mem_triLattice {z : ℂ} (hz : z ∈ triPeriod.lattice) :
    star z ∈ triPeriod.lattice := by
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hz
  refine PeriodPair.mem_lattice.mpr ⟨-m, n - m, ?_⟩
  change ((-m : ℤ) : ℂ) * (ρ : ℂ) + ((n - m : ℤ) : ℂ) * 1 =
    star ((m : ℂ) * (ρ : ℂ) + (n : ℂ) * 1)
  simp only [star_add, star_mul, star_intCast, star_one, star_rho, Int.cast_neg, Int.cast_sub]
  ring

private noncomputable def conjLatticeEquiv : triPeriod.lattice ≃ triPeriod.lattice where
  toFun l := ⟨star l.1, star_mem_triLattice l.2⟩
  invFun l := ⟨star l.1, star_mem_triLattice l.2⟩
  left_inv l := Subtype.ext (star_star l.1)
  right_inv l := Subtype.ext (star_star l.1)

private lemma weierstrassP_ofReal_im (u : ℝ) :
    (triPeriod.weierstrassP (u : ℂ)).im = 0 := by
  rw [← Complex.conj_eq_iff_im]
  change Complex.conjCLE (triPeriod.weierstrassP (u : ℂ)) = triPeriod.weierstrassP (u : ℂ)
  unfold PeriodPair.weierstrassP
  rw [Complex.conjCLE.map_tsum, ← conjLatticeEquiv.tsum_eq]
  refine tsum_congr fun l ↦ ?_
  simp [conjLatticeEquiv, Complex.conj_ofReal]

private lemma derivWeierstrassP_ofReal_im (u : ℝ) :
    (triPeriod.derivWeierstrassP (u : ℂ)).im = 0 := by
  rw [← Complex.conj_eq_iff_im]
  change Complex.conjCLE (triPeriod.derivWeierstrassP (u : ℂ)) =
    triPeriod.derivWeierstrassP (u : ℂ)
  unfold PeriodPair.derivWeierstrassP
  rw [map_neg, Complex.conjCLE.map_tsum, ← conjLatticeEquiv.tsum_eq]
  congr 1
  refine tsum_congr fun l ↦ ?_
  simp [conjLatticeEquiv, Complex.conj_ofReal, map_ofNat]

private lemma weierstrassP_ofReal_eq (u : ℝ) :
    triPeriod.weierstrassP (u : ℂ) = (((triPeriod.weierstrassP (u : ℂ)).re : ℝ) : ℂ) := by
  apply Complex.ext
  · simp
  · simp [weierstrassP_ofReal_im]

private lemma derivWeierstrassP_ofReal_eq (u : ℝ) :
    triPeriod.derivWeierstrassP (u : ℂ) =
      (((triPeriod.derivWeierstrassP (u : ℂ)).re : ℝ) : ℂ) := by
  apply Complex.ext
  · simp
  · simp [derivWeierstrassP_ofReal_im]

private lemma pow_six_bound (m : ℕ) : ((m + 2 : ℝ) ^ 6) ≤ 64 * (12 : ℝ) ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hlin : (0 : ℝ) ≤ m + 2 := by positivity
    have hstep : (2 * ((m : ℝ) + 3)) ^ 6 ≤ (3 * ((m : ℝ) + 2)) ^ 6 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 6
    have hstep2 : ((m : ℝ) + 3) ^ 6 ≤ 12 * ((m : ℝ) + 2) ^ 6 := by
      have h64 : 64 * ((m : ℝ) + 3) ^ 6 ≤ 729 * ((m : ℝ) + 2) ^ 6 := by
        calc 64 * ((m : ℝ) + 3) ^ 6 = (2 * ((m : ℝ) + 3)) ^ 6 := by ring
          _ ≤ (3 * ((m : ℝ) + 2)) ^ 6 := hstep
          _ = 729 * ((m : ℝ) + 2) ^ 6 := by ring
      linarith [pow_nonneg hlin 6]
    calc (((m + 1 : ℕ) : ℝ) + 2) ^ 6 = ((m : ℝ) + 3) ^ 6 := by push_cast; ring
      _ ≤ 12 * ((m : ℝ) + 2) ^ 6 := hstep2
      _ ≤ 12 * (64 * (12 : ℝ) ^ m) := by linarith [ih]
      _ = 64 * (12 : ℝ) ^ (m + 1) := by ring

private lemma exp_neg_pi_sqrt3_le : Real.exp (-π * Real.sqrt 3) ≤ 1 / 200 := by
  have hs3 : (1.73 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hpi : (3.14 : ℝ) < π := Real.pi_gt_d2
  have hprod : (5.4 : ℝ) < π * Real.sqrt 3 := by nlinarith
  have hexp54 : (200 : ℝ) < Real.exp 5.4 := by
    have hsum := Real.sum_le_exp_of_nonneg (x := 5.4) (by norm_num) 10
    have hnum : (200 : ℝ) < ∑ i ∈ Finset.range 10, (5.4 : ℝ) ^ i / (i.factorial : ℝ) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith
  have hexp : (200 : ℝ) < Real.exp (π * Real.sqrt 3) :=
    hexp54.trans (Real.exp_lt_exp.mpr hprod)
  rw [show -π * Real.sqrt 3 = -(π * Real.sqrt 3) by ring, Real.exp_neg, one_div]
  exact inv_anti₀ (by norm_num) hexp.le

set_option maxRecDepth 4000 in
private lemma E6_rho_re_pos : 0 < (E₆ ρ).re := by
  have hber : bernoulli 6 = 1 / 42 := by decide +kernel
  have hqexp := EisensteinSeries.q_expansion_bernoulli (k := 6) (by decide) (by decide) ρ
  change E₆ ρ = _ at hqexp
  simp_rw [zpow_natCast] at hqexp
  rw [hber] at hqexp
  have hcoeff : (2 * ((6 : ℕ) : ℂ) / ((1 / 42 : ℚ) : ℂ)) = 504 := by norm_num
  rw [hcoeff] at hqexp
  obtain ⟨hnome, hr_pos, _⟩ := OMA.R_Transcendental_transcendental_gamma_one_div_six_R2.hexagonal_nome
  set r : ℝ := Real.exp (-π * Real.sqrt 3)
  have hr_le : r ≤ 1 / 200 := exp_neg_pi_sqrt3_le
  let term : ℕ → ℂ := fun n ↦
    (ArithmeticFunction.sigma 5 n : ℂ) * Complex.exp (2 * π * Complex.I * ρ) ^ n
  have hsum0 : Summable term :=
    EisensteinSeries.summable_sigma_mul_cexp_pow (k := 6) (by decide) ρ
  have hsum1 : Summable (fun m : ℕ ↦ term (m + 1)) := (summable_nat_add_iff 1).mpr hsum0
  have hsum2 : Summable (fun m : ℕ ↦ term (m + 2)) := (summable_nat_add_iff 1).mpr hsum1
  have htsum_split : (∑' n : ℕ+, term n) = term 1 + ∑' m : ℕ, term (m + 2) := by
    rw [tsum_pnat_eq_tsum_succ (f := term), hsum1.tsum_eq_zero_add]
  have ht1 : term 1 = -(r : ℂ) := by
    dsimp [term]
    rw [pow_one, hnome]
    have hs1 : ArithmeticFunction.sigma 5 1 = 1 := by decide
    simp [hs1, r]
  let maj : ℕ → ℝ := fun m ↦ (64 * r ^ 2) * (12 * r) ^ m
  have h12r0 : 0 ≤ 12 * r := by positivity
  have h12r1 : 12 * r < 1 := by linarith
  have hmaj_sum : Summable maj := (summable_geometric_of_lt_one h12r0 h12r1).mul_left _
  have hterm_le : ∀ m : ℕ, ‖term (m + 2)‖ ≤ maj m := by
    intro m
    dsimp [term, maj]
    rw [hnome, norm_mul, Complex.norm_natCast, norm_pow, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg hr_pos.le]
    have hsig : (ArithmeticFunction.sigma 5 (m + 2) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) ^ 6 := by
      exact_mod_cast ArithmeticFunction.sigma_le_pow_succ 5 (m + 2)
    have hpow6 : ((m + 2 : ℕ) : ℝ) ^ 6 ≤ 64 * (12 : ℝ) ^ m := by
      simpa [Nat.cast_add, Nat.cast_ofNat] using pow_six_bound m
    have hrpow : r ^ (m + 2) = r ^ 2 * r ^ m := by ring
    calc (ArithmeticFunction.sigma 5 (m + 2) : ℝ) * r ^ (m + 2)
        ≤ (64 * (12 : ℝ) ^ m) * (r ^ 2 * r ^ m) := by
            rw [hrpow]
            exact mul_le_mul_of_nonneg_right (hsig.trans hpow6) (by positivity)
      _ = (64 * r ^ 2) * (12 * r) ^ m := by rw [mul_pow]; ring
  have htail_norm : ‖∑' m : ℕ, term (m + 2)‖ ≤ ∑' m : ℕ, maj m :=
    norm_tsum_le_tsum_norm hsum2.norm |>.trans (hsum2.norm.tsum_le_tsum hterm_le hmaj_sum)
  have hmaj_val : ∑' m : ℕ, maj m = (64 * r ^ 2) * (1 - 12 * r)⁻¹ := by
    dsimp [maj]
    rw [tsum_mul_left, tsum_geometric_of_lt_one h12r0 h12r1]
  have hmaj_small : 504 * (∑' m : ℕ, maj m) < 1 := by
    have hden : (0 : ℝ) < 1 - 12 * r := by linarith
    rw [hmaj_val, ← mul_assoc, ← div_eq_mul_inv, div_lt_one hden]
    nlinarith [sq_nonneg r, hr_pos, hr_le]
  have h504_tail : ‖(504 : ℂ) * ∑' m : ℕ, term (m + 2)‖ < 1 := by
    rw [norm_mul, Complex.norm_ofNat]
    exact (mul_le_mul_of_nonneg_left htail_norm (by norm_num)).trans_lt hmaj_small
  have hre_ub : ((504 : ℂ) * ∑' m : ℕ, term (m + 2)).re < 1 := by
    have habs : |((504 : ℂ) * ∑' m : ℕ, term (m + 2)).re| ≤
        ‖(504 : ℂ) * ∑' m : ℕ, term (m + 2)‖ := Complex.abs_re_le_norm _
    linarith [abs_lt.mp (habs.trans_lt h504_tail)]
  change E₆ ρ = 1 - 504 * ∑' n : ℕ+, term n at hqexp
  rw [htsum_split, ht1, mul_add] at hqexp
  have h504r : ((504 : ℂ) * -(r : ℂ)).re = -504 * r := by
    rw [show (504 : ℂ) * -(r : ℂ) = ((-504 * r : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
  have hre_eq := congrArg Complex.re hqexp
  rw [Complex.sub_re, Complex.one_re, Complex.add_re, h504r] at hre_eq
  linarith

private noncomputable def pReal (u : ℝ) : ℝ := (triPeriod.weierstrassP (u : ℂ)).re
private noncomputable def dpReal (u : ℝ) : ℝ := (triPeriod.derivWeierstrassP (u : ℂ)).re
private noncomputable def e1Val : ℝ := pReal (1 / 2)

private lemma tri_g2_zero : triPeriod.g₂ = 0 := by
  rw [PeriodPair.g₂, OMA.R_Transcendental_transcendental_gamma_one_div_six_R2.lattice_sum
    triPeriod ρ rfl rfl (show 3 ≤ 4 by decide)]
  change 60 * (2 * riemannZeta 4 * E₄ ρ) = 0
  rw [OMA.R_Transcendental_transcendental_gamma_one_div_six_R2.fourth_zero]
  ring

private lemma tri_g3_eq : triPeriod.g₃ = (8 / 27 : ℂ) * (π : ℂ) ^ 6 * E₆ ρ := by
  rw [PeriodPair.g₃, OMA.R_Transcendental_transcendental_gamma_one_div_six_R2.lattice_sum
    triPeriod ρ rfl rfl (show 3 ≤ 6 by decide)]
  change 140 * (2 * riemannZeta 6 * E₆ ρ) = _
  rw [OMA.R_Transcendental_transcendental_gamma_one_div_six_R2.zeta_six]
  ring

private lemma tri_g3_eq_four_e1_cube : triPeriod.g₃ = ((4 * e1Val ^ 3 : ℝ) : ℂ) := by
  have hhalf_notMem : (1 / 2 : ℂ) ∉ triPeriod.lattice := by
    simpa [show triPeriod.ω₂ = 1 from rfl] using triPeriod.ω₂_div_two_notMem_lattice
  have heq := triPeriod.derivWeierstrassP_sq (1 / 2) hhalf_notMem
  have hd0 : triPeriod.derivWeierstrassP (1 / 2) = 0 := by
    simpa [show triPeriod.ω₂ = 1 from rfl] using
      OMA.R_Transcendental_transcendental_gamma_one_div_six_R2.half_derivative triPeriod
  have hp_half : triPeriod.weierstrassP (1 / 2) = (e1Val : ℂ) := by
    simpa [e1Val, pReal] using weierstrassP_ofReal_eq (1 / 2)
  rw [hd0, tri_g2_zero, hp_half] at heq
  push_cast at heq ⊢
  linear_combination heq

private lemma e1Val_pos : 0 < e1Val := by
  have hg3 := tri_g3_eq.symm.trans tri_g3_eq_four_e1_cube
  have hre := congrArg Complex.re hg3
  have hc : ((8 / 27 : ℂ) * (π : ℂ) ^ 6 * E₆ ρ).re = (8 / 27 : ℝ) * π ^ 6 * (E₆ ρ).re := by
    rw [show (8 / 27 : ℂ) * (π : ℂ) ^ 6 = (((8 / 27 : ℝ) * π ^ 6 : ℝ) : ℂ) by push_cast; ring,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hc, Complex.ofReal_re] at hre
  have hcube_pos : 0 < e1Val ^ 3 := by
    have hpos_lhs : 0 < (8 / 27 : ℝ) * π ^ 6 * (E₆ ρ).re :=
      mul_pos (mul_pos (by norm_num) (pow_pos Real.pi_pos 6)) E6_rho_re_pos
    linarith
  by_contra! hle
  have hnonpos : e1Val ^ 3 ≤ 0 := Odd.pow_nonpos (by decide) hle
  linarith

private lemma hasDerivAt_pReal {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    HasDerivAt pReal (dpReal u) u := by
  have hnot : (u : ℂ) ∉ triPeriod.lattice := real_notMem_triLattice hu0 hu1
  have hdiff : DifferentiableAt ℂ triPeriod.weierstrassP (u : ℂ) :=
    triPeriod.differentiableOn_weierstrassP.differentiableAt
      (triPeriod.isClosed_lattice.isOpen_compl.mem_nhds hnot)
  have hdC : HasDerivAt triPeriod.weierstrassP (triPeriod.derivWeierstrassP (u : ℂ)) (u : ℂ) := by
    simpa [triPeriod.deriv_weierstrassP] using hdiff.hasDerivAt
  change HasDerivAt (fun x : ℝ ↦ (triPeriod.weierstrassP (x : ℂ)).re)
    (triPeriod.derivWeierstrassP (u : ℂ)).re u
  rw [hasDerivAt_iff_tendsto_slope_zero] at hdC ⊢
  have h1 : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    have h0 : ContinuousAt (fun t : ℝ ↦ (t : ℂ)) 0 := Complex.continuous_ofReal.continuousAt
    refine ⟨by simpa using h0.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    exact Complex.ofReal_ne_zero.mpr ht
  have h2 := Complex.continuous_re.continuousAt.tendsto.comp (hdC.comp h1)
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t _
  simp [Function.comp_def, smul_eq_mul, Complex.mul_re, Complex.inv_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.normSq_ofReal]

private lemma continuousOn_dpReal : ContinuousOn dpReal (Ioo 0 1) := by
  intro u hu
  have hnot : (u : ℂ) ∉ triPeriod.lattice := real_notMem_triLattice hu.1 hu.2
  have hcontC : ContinuousAt triPeriod.derivWeierstrassP (u : ℂ) :=
    (triPeriod.differentiableOn_derivWeierstrassP.differentiableAt
      (triPeriod.isClosed_lattice.isOpen_compl.mem_nhds hnot)).continuousAt
  exact (Complex.continuous_re.continuousAt.comp
    (hcontC.comp Complex.continuous_ofReal.continuousAt)).continuousWithinAt

private lemma dpReal_sq_eq {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    dpReal u ^ 2 = 4 * (pReal u ^ 3 - e1Val ^ 3) := by
  have hnot : (u : ℂ) ∉ triPeriod.lattice := real_notMem_triLattice hu0 hu1
  have heq := triPeriod.derivWeierstrassP_sq (u : ℂ) hnot
  rw [tri_g2_zero, tri_g3_eq_four_e1_cube, weierstrassP_ofReal_eq, derivWeierstrassP_ofReal_eq] at heq
  change (dpReal u : ℂ) ^ 2 =
      4 * (pReal u : ℂ) ^ 3 - 0 * (pReal u : ℂ) - ((4 * e1Val ^ 3 : ℝ) : ℂ) at heq
  have hcast : (((dpReal u ^ 2 : ℝ) : ℂ)) = (((4 * (pReal u ^ 3 - e1Val ^ 3) : ℝ) : ℂ)) := by
    push_cast at heq ⊢
    linear_combination heq
  have hre := congrArg Complex.re hcast
  simpa only [Complex.ofReal_re] using hre

private lemma e1Val_le_pReal {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    e1Val ≤ pReal u := by
  have hsq : 0 ≤ 4 * (pReal u ^ 3 - e1Val ^ 3) := by
    rw [← dpReal_sq_eq hu0 hu1]
    exact sq_nonneg _
  have hcube : e1Val ^ 3 ≤ pReal u ^ 3 := by linarith
  exact (Odd.strictMono_pow (by decide : Odd 3)).le_iff_le.mp hcube

private lemma tendsto_pReal_zero_right : Tendsto pReal (𝓝[>] 0) atTop := by
  have hcontC : ContinuousAt (triPeriod.weierstrassPExcept 0) (((0 : ℝ) : ℂ)) := by
    simpa using (triPeriod.analyticAt_weierstrassPExcept 0).continuousAt
  have hcont0 : ContinuousAt (fun u : ℝ ↦ (triPeriod.weierstrassPExcept 0 (u : ℂ)).re) 0 :=
    Complex.continuous_re.continuousAt.comp
      (hcontC.comp Complex.continuous_ofReal.continuousAt)
  have hlim0 : Tendsto (fun u : ℝ ↦ (triPeriod.weierstrassPExcept 0 (u : ℂ)).re) (𝓝[>] 0) (𝓝 0) := by
    simpa [PeriodPair.weierstrassPExcept_zero] using hcont0.mono_left nhdsWithin_le_nhds
  have hinv : Tendsto (fun u : ℝ ↦ (u ^ 2)⁻¹) (𝓝[>] 0) atTop := by
    refine tendsto_inv_nhdsGT_zero.comp ?_
    rw [tendsto_nhdsWithin_iff]
    have hsq0 : ContinuousAt (fun u : ℝ ↦ u ^ 2) 0 := (continuous_pow 2).continuousAt
    refine ⟨by simpa using hsq0.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
    exact pow_pos hu 2
  have hadd := hlim0.add_atTop hinv
  refine hadd.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
  have hdec := triPeriod.weierstrassPExcept_add ⟨0, zero_mem _⟩ (u : ℂ)
  simp only [sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, div_zero] at hdec
  have hre := congrArg Complex.re hdec
  have hure : (1 / (u : ℂ) ^ 2).re = (u ^ 2)⁻¹ := by
    rw [one_div, ← Complex.ofReal_pow, ← Complex.ofReal_inv, Complex.ofReal_re]
  rw [Complex.add_re, hure] at hre
  exact hre

private lemma e1Val_lt_pReal {u : ℝ} (hu0 : 0 < u) (hu_half : u < 1 / 2) :
    e1Val < pReal u := by
  have hu1 : u < 1 := by linarith
  rcases lt_or_eq_of_le (e1Val_le_pReal hu0 hu1) with hlt | heq
  · exact hlt
  · exfalso
    have hp_cont : ContinuousOn pReal (Ioo 0 1) :=
      fun x hx ↦ (hasDerivAt_pReal hx.1 hx.2).continuousAt.continuousWithinAt
    have hconst_seg : ∀ v ∈ Ioo u (1 / 2), pReal v = e1Val := by
      intro v hv
      have hv0 : 0 < v := hu0.trans hv.1
      have hv1 : v < 1 := by linarith [hv.2]
      have hge : e1Val ≤ pReal v := e1Val_le_pReal hv0 hv1
      by_contra hne
      have hgt : e1Val < pReal v := lt_of_le_of_ne hge (Ne.symm hne)
      obtain ⟨v₀, hv₀_mem, hv₀_max⟩ := isCompact_Icc.exists_isMaxOn
        ⟨u, left_mem_Icc.mpr (hv.1.le.trans hv.2.le)⟩
        (hp_cont.mono (fun x hx ↦ ⟨hu0.trans_le hx.1, by linarith [hx.2]⟩))
      have hv₀_ge_v : pReal v ≤ pReal v₀ := hv₀_max ⟨hv.1.le, hv.2.le⟩
      have hv₀_gt : e1Val < pReal v₀ := hgt.trans_le hv₀_ge_v
      have hv₀_ne_u : v₀ ≠ u := fun h ↦ by rw [h, ← heq] at hv₀_gt; exact lt_irrefl _ hv₀_gt
      have hv₀_ne_h : v₀ ≠ 1 / 2 := fun h ↦ by rw [h] at hv₀_gt; exact lt_irrefl _ hv₀_gt
      have hv₀_in : v₀ ∈ Ioo u (1 / 2) :=
        ⟨lt_of_le_of_ne hv₀_mem.1 (Ne.symm hv₀_ne_u), lt_of_le_of_ne hv₀_mem.2 hv₀_ne_h⟩
      have hloc : IsLocalMax pReal v₀ :=
        hv₀_max.isLocalMax (Icc_mem_nhds hv₀_in.1 hv₀_in.2)
      have hderiv0 : dpReal v₀ = 0 :=
        hloc.hasDerivAt_eq_zero (hasDerivAt_pReal (hu0.trans hv₀_in.1) (by linarith [hv₀_in.2]))
      have hsq := dpReal_sq_eq (hu0.trans hv₀_in.1) (by linarith [hv₀_in.2])
      rw [hderiv0] at hsq
      have hc3 : pReal v₀ ^ 3 = e1Val ^ 3 := by linarith
      have heq_v0 : pReal v₀ = e1Val := (Odd.strictMono_pow (by decide : Odd 3)).injective hc3
      linarith
    let f : ℂ → ℂ := fun z ↦ triPeriod.weierstrassP z - (e1Val : ℂ)
    have hf_an : AnalyticOnNhd ℂ f triPeriod.latticeᶜ :=
      triPeriod.analyticOnNhd_weierstrassP.sub analyticOnNhd_const
    have hconn : IsPreconnected (triPeriod.lattice : Set ℂ)ᶜ :=
      (Set.Countable.isConnected_compl_of_one_lt_rank (by simp)
        (countable_of_Lindelof_of_discrete (X := triPeriod.lattice))).isPreconnected
    set m : ℝ := (u + 1 / 2) / 2
    have hm_in : m ∈ Ioo u (1 / 2) := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
    have hm_not : (m : ℂ) ∉ triPeriod.lattice :=
      real_notMem_triLattice (hu0.trans hm_in.1) (by linarith [hm_in.2])
    have hfreq : ∃ᶠ z in 𝓝[≠] (m : ℂ), f z = 0 := by
      rw [Filter.frequently_iff]
      intro U hU
      rw [mem_nhdsWithin] at hU
      obtain ⟨V, hV_open, hmV, hVU⟩ := hU
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV_open (m : ℂ) hmV
      set δ : ℝ := min (ε / 2) ((1 / 2 - m) / 2)
      have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith [hm_in.2])
      set w : ℝ := m + δ
      have hw_in : w ∈ Ioo u (1 / 2) := ⟨by dsimp [w]; linarith [hm_in.1], by
        dsimp [w, δ]; linarith [min_le_right (ε / 2) ((1 / 2 - m) / 2)]⟩
      refine ⟨(w : ℂ), hVU ⟨hball ?_, ?_⟩, ?_⟩
      · rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs, show w - m = δ by dsimp [w]; ring, abs_of_pos hδ_pos]
        exact (min_le_left _ _).trans_lt (by linarith)
      · simp only [mem_compl_iff, mem_singleton_iff]
        intro hwm
        have hre := congrArg Complex.re hwm
        simp only [Complex.ofReal_re, w] at hre
        linarith
      · dsimp [f]
        rw [weierstrassP_ofReal_eq]
        change (pReal w : ℂ) - (e1Val : ℂ) = 0
        rw [hconst_seg w hw_in, sub_self]
    have hzero_all := hf_an.eqOn_zero_of_preconnected_of_frequently_eq_zero hconn hm_not hfreq
    have hbig : ∀ᶠ x : ℝ in 𝓝[>] 0, e1Val + 1 ≤ pReal x :=
      tendsto_pReal_zero_right.eventually_ge_atTop (e1Val + 1)
    have hmem_gt : Ioo (0 : ℝ) (1 / 2) ∈ 𝓝[>] (0 : ℝ) :=
      Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)
    obtain ⟨x₀, hx₀_big, hx₀_in⟩ := (hbig.and hmem_gt).exists
    have hx₀_not : (x₀ : ℂ) ∈ (triPeriod.lattice : Set ℂ)ᶜ :=
      real_notMem_triLattice hx₀_in.1 (by linarith [hx₀_in.2])
    have hfx₀ : f (x₀ : ℂ) = 0 := hzero_all hx₀_not
    have hpx₀ : pReal x₀ = e1Val := by
      dsimp [f] at hfx₀
      have hre := congrArg Complex.re (sub_eq_zero.mp hfx₀)
      simpa [pReal] using hre
    linarith

private lemma mvt_slope {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Icc a b)) (hder : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) :
    ∃ c ∈ Ioo a b, f' c = (f b - f a) / (b - a) := by
  set s := (f b - f a) / (b - a)
  let g : ℝ → ℝ := fun x ↦ f x - s * (x - a)
  have hg_cont : ContinuousOn g (Icc a b) :=
    hcont.sub (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
  have hg_eq : g a = g b := by
    dsimp [g, s]
    have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
    field_simp [hne]
    ring
  have hg_der : ∀ x ∈ Ioo a b, HasDerivAt g (f' x - s) x := by
    intro x hx
    have hlin : HasDerivAt (fun y : ℝ ↦ s * (y - a)) (s * (1 - 0)) x :=
      ((hasDerivAt_id x).sub (hasDerivAt_const x a)).const_mul s
    rw [sub_zero, mul_one] at hlin
    exact HasDerivAt.sub (hder x hx) hlin
  obtain ⟨c, hc_mem, hc0⟩ := exists_hasDerivAt_eq_zero hab hg_cont hg_eq hg_der
  exact ⟨c, hc_mem, sub_eq_zero.mp hc0⟩

private lemma dpReal_neg {u : ℝ} (hu0 : 0 < u) (hu_half : u < 1 / 2) :
    dpReal u < 0 := by
  have hne : ∀ v ∈ Ioo (0 : ℝ) (1 / 2), dpReal v ≠ 0 := by
    intro v hv hd0
    have hsq := dpReal_sq_eq hv.1 (by linarith [hv.2])
    rw [hd0] at hsq
    have hc3 : pReal v ^ 3 = e1Val ^ 3 := by linarith
    have heqv : pReal v = e1Val := (Odd.strictMono_pow (by decide : Odd 3)).injective hc3
    exact (e1Val_lt_pReal hv.1 hv.2).ne' heqv
  have hp_cont_q : ContinuousOn pReal (Icc (1 / 4) (1 / 2)) :=
    fun x hx ↦ (hasDerivAt_pReal (by linarith [hx.1]) (by linarith [hx.2])).continuousAt.continuousWithinAt
  obtain ⟨c₀, hc₀_mem, hc₀_eq⟩ := mvt_slope (by norm_num : (1 / 4 : ℝ) < 1 / 2) hp_cont_q
    (fun x hx ↦ hasDerivAt_pReal (by linarith [hx.1]) (by linarith [hx.2]))
  have hc₀_in : c₀ ∈ Ioo (0 : ℝ) (1 / 2) := ⟨by linarith [hc₀_mem.1], hc₀_mem.2⟩
  have hc₀_neg : dpReal c₀ < 0 := by
    rw [hc₀_eq]
    have hq_gt : e1Val < pReal (1 / 4) := e1Val_lt_pReal (by norm_num) (by norm_num)
    exact div_neg_of_neg_of_pos (by change pReal (1 / 2) - pReal (1 / 4) < 0; linarith [show pReal (1 / 2) = e1Val from rfl]) (by norm_num)
  by_contra! hnonneg
  have hpos : 0 < dpReal u := lt_of_le_of_ne hnonneg (hne u ⟨hu0, hu_half⟩).symm
  have huIcc_sub : uIcc u c₀ ⊆ Ioo (0 : ℝ) (1 / 2) := by
    intro x hx
    rw [mem_uIcc] at hx
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith [hc₀_in.1], by linarith [hc₀_in.2]⟩
  have hcont_u : ContinuousOn dpReal (uIcc u c₀) :=
    continuousOn_dpReal.mono (fun x hx ↦ ⟨(huIcc_sub hx).1, by linarith [(huIcc_sub hx).2]⟩)
  have h0_mem : (0 : ℝ) ∈ uIcc (dpReal u) (dpReal c₀) :=
    ⟨min_le_of_right_le hc₀_neg.le, le_max_of_le_left hpos.le⟩
  obtain ⟨w, hw_mem, hw0⟩ := intermediate_value_uIcc hcont_u h0_mem
  exact hne w (huIcc_sub hw_mem) hw0

private lemma dpReal_eq_neg_two_sqrt {u : ℝ} (hu0 : 0 < u) (hu_half : u < 1 / 2) :
    dpReal u = -2 * Real.sqrt (pReal u ^ 3 - e1Val ^ 3) := by
  have hneg : dpReal u < 0 := dpReal_neg hu0 hu_half
  have hsq := dpReal_sq_eq hu0 (by linarith)
  have hsub_pos : 0 ≤ pReal u ^ 3 - e1Val ^ 3 := by
    have hlt := e1Val_lt_pReal hu0 hu_half
    have hc : e1Val ^ 3 < pReal u ^ 3 := (Odd.strictMono_pow (by decide : Odd 3)) hlt
    linarith
  have hroot := congrArg Real.sqrt hsq
  rw [Real.sqrt_sq_eq_abs, abs_of_neg hneg, show (4 : ℝ) = 2 ^ 2 by norm_num,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)] at hroot
  linarith

end OMATranscendentalGammaSixH2

open Set MeasureTheory Filter in
open scoped Topology in
theorem OMA.solution : OMA.R_Transcendental_transcendental_gamma_one_div_six_R2.H2 := by
  refine ⟨triPeriod, rfl, rfl, ?_⟩
  have he1_pos : 0 < e1Val := e1Val_pos
  let φ : ℝ → ℝ := fun u ↦ pReal u / e1Val
  have hφ_der : ∀ u ∈ Ioo (0 : ℝ) (1 / 2),
      HasDerivWithinAt φ (dpReal u / e1Val) (Ioo 0 (1 / 2)) u := by
    intro u hu
    exact ((hasDerivAt_pReal hu.1 (by linarith [hu.2])).div_const e1Val).hasDerivWithinAt
  have hφ_lt_ne : ∀ {u v : ℝ}, u ∈ Ioo (0 : ℝ) (1 / 2) → v ∈ Ioo (0 : ℝ) (1 / 2) →
      u < v → φ u ≠ φ v := by
    intro u v hu hv hlt huv
    have hcont : ContinuousOn φ (Icc u v) := fun x hx ↦
      (((hasDerivAt_pReal (hu.1.trans_le hx.1) (by linarith [hx.2, hv.2])).div_const e1Val).continuousAt).continuousWithinAt
    obtain ⟨c, hc_mem, hc0⟩ := exists_hasDerivAt_eq_zero hlt hcont huv
      (fun x hx ↦ (hasDerivAt_pReal (hu.1.trans hx.1) (by linarith [hx.2, hv.2])).div_const e1Val)
    have hneg := div_neg_of_neg_of_pos (dpReal_neg (hu.1.trans hc_mem.1) (hc_mem.2.trans hv.2)) he1_pos
    linarith
  have hφ_inj : InjOn φ (Ioo (0 : ℝ) (1 / 2)) := by
    intro u hu v hv huv
    rcases lt_trichotomy u v with hlt | heq | hgt
    · exact absurd huv (hφ_lt_ne hu hv hlt)
    · exact heq
    · exact absurd huv.symm (hφ_lt_ne hv hu hgt)
  have hφ_img : φ '' Ioo (0 : ℝ) (1 / 2) = Ioi (1 : ℝ) := by
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact (one_lt_div he1_pos).mpr (e1Val_lt_pReal hu.1 hu.2)
    · intro (hy : 1 < y)
      have hlim : Tendsto φ (𝓝[>] 0) atTop :=
        tendsto_pReal_zero_right.atTop_mul_const (inv_pos.mpr he1_pos)
      have hev : ∀ᶠ x : ℝ in 𝓝[>] 0, y + 1 ≤ φ x := hlim.eventually_ge_atTop (y + 1)
      obtain ⟨δ, hδ_big, hδ_in⟩ := (hev.and (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))).exists
      have hφ_half : φ (1 / 2) = 1 := div_self he1_pos.ne'
      have hcont_δ : ContinuousOn φ (Icc δ (1 / 2)) := fun x hx ↦
        (((hasDerivAt_pReal (hδ_in.1.trans_le hx.1) (by linarith [hx.2])).div_const e1Val).continuousAt).continuousWithinAt
      have hy_mem : y ∈ Icc (φ (1 / 2)) (φ δ) := ⟨by rw [hφ_half]; exact hy.le, by linarith⟩
      obtain ⟨u, hu_cc, huy⟩ := intermediate_value_Icc' hδ_in.2.le hcont_δ hy_mem
      have hu_ne_δ : u ≠ δ := fun h ↦ by subst h; linarith
      have hu_ne_half : u ≠ 1 / 2 := fun h ↦ by subst h; rw [hφ_half] at huy; linarith
      exact ⟨u, ⟨hδ_in.1.trans_le hu_cc.1, lt_of_le_of_ne hu_cc.2 hu_ne_half⟩, huy⟩
  have hsubst := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioo hφ_der hφ_inj (fun x : ℝ ↦ 1 / Real.sqrt (x ^ 3 - 1))
  rw [hφ_img] at hsubst
  have hintegrand : ∀ u ∈ Ioo (0 : ℝ) (1 / 2),
      |dpReal u / e1Val| • (1 / Real.sqrt ((φ u) ^ 3 - 1)) = 2 * Real.sqrt e1Val := by
    intro u hu
    have hlt : e1Val < pReal u := e1Val_lt_pReal hu.1 hu.2
    have hφ1 : 1 < φ u := (one_lt_div he1_pos).mpr hlt
    have hφ3 : 0 < (φ u) ^ 3 - 1 := by
      have : (1 : ℝ) ^ 3 < (φ u) ^ 3 := (Odd.strictMono_pow (by decide : Odd 3)) hφ1
      linarith
    have hd_neg : dpReal u / e1Val < 0 := div_neg_of_neg_of_pos (dpReal_neg hu.1 hu.2) he1_pos
    rw [abs_of_neg hd_neg, dpReal_eq_neg_two_sqrt hu.1 hu.2, smul_eq_mul]
    have hcube_rel : pReal u ^ 3 - e1Val ^ 3 = e1Val ^ 2 * (e1Val * ((φ u) ^ 3 - 1)) := by
      dsimp [φ]
      field_simp [he1_pos.ne']
    rw [hcube_rel, Real.sqrt_mul (sq_nonneg e1Val), Real.sqrt_sq he1_pos.le,
      Real.sqrt_mul he1_pos.le]
    have hsq_ne : Real.sqrt ((φ u) ^ 3 - 1) ≠ 0 := (Real.sqrt_pos.mpr hφ3).ne'
    field_simp [he1_pos.ne', hsq_ne]
  have hint_eq : (∫ x in Ioi (1 : ℝ), 1 / Real.sqrt (x ^ 3 - 1)) = Real.sqrt e1Val := by
    rw [hsubst, MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hintegrand,
      MeasureTheory.setIntegral_const, Real.volume_real_Ioo,
      show (1 / 2 : ℝ) - 0 = 1 / 2 by norm_num, max_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 2),
      smul_eq_mul]
    ring
  have hp_half : triPeriod.weierstrassP (1 / 2) = (e1Val : ℂ) := by
    simpa [e1Val, pReal] using weierstrassP_ofReal_eq (1 / 2)
  rw [hp_half, hint_eq, ← Complex.ofReal_pow, Real.sq_sqrt he1_pos.le]
