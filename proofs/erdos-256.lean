import OMAStatements.S_erdos_256

namespace Erdos256Disproof

open Filter Finset BigOperators Real

/-! ### Part 0: Elementary trig, harmonic sum, and complex exponential orthogonality -/

private lemma abs_sin_sub_sin_le (a b : ℝ) : |Real.sin a - Real.sin b| ≤ |a - b| := by
  rw [Real.sin_sub_sin, abs_mul, abs_mul]
  have h1 : |Real.sin ((a - b) / 2)| ≤ |(a - b) / 2| := Real.abs_sin_le_abs
  have h2 : |Real.cos ((a + b) / 2)| ≤ 1 := Real.abs_cos_le_one _
  have h3 : (2 : ℝ) * |Real.sin ((a - b) / 2)| * |Real.cos ((a + b) / 2)| ≤
      2 * |(a - b) / 2| * 1 := by
    gcongr
  have h4 : (2 : ℝ) * |(a - b) / 2| * 1 = |a - b| := by
    rw [mul_one, abs_div, abs_two, mul_div_cancel₀ _ two_ne_zero]
  simpa [abs_two] using h3.trans_eq h4

private lemma harmonic_sum_le (J : ℕ) (hJ : 1 ≤ J) :
    ∑ j ∈ Finset.range J, (1 : ℝ) / ((j : ℝ) + 1) ≤ 1 + Real.log (J : ℝ) := by
  induction J with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
    · simp
    · have hk1 : 1 ≤ k := hk
      have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
      have hk1pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
      rw [Finset.sum_range_succ]
      have hstep : (1 : ℝ) / ((k : ℝ) + 1) ≤ Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) := by
        have hexp : (k : ℝ) / ((k : ℝ) + 1) ≤ Real.exp (-(1 / ((k : ℝ) + 1))) := by
          have h := Real.add_one_le_exp (-(1 / ((k : ℝ) + 1)))
          have heq : -(1 / ((k : ℝ) + 1)) + 1 = (k : ℝ) / ((k : ℝ) + 1) := by
            field_simp; ring
          linarith
        have hlog := Real.log_le_log (div_pos hkpos hk1pos) hexp
        rw [Real.log_div hkpos.ne' hk1pos.ne', Real.log_exp] at hlog
        linarith
      have hih := ih hk1
      push_cast
      linarith

private lemma dirichlet_cos_sum (N : ℕ) (x : ℝ) :
    2 * Real.sin (x / 2) * ∑ k ∈ Finset.Icc 1 N, Real.cos ((k : ℝ) * x) =
      Real.sin (((N : ℝ) + 1 / 2) * x) - Real.sin (x / 2) := by
  induction N with
  | zero => simp [div_eq_inv_mul]
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : n + 1 ∉ Finset.Icc 1 n := by simp
    rw [hIcc, Finset.sum_insert hnot, mul_add, ih]
    have htrig : 2 * Real.sin (x / 2) * Real.cos (((n + 1 : ℕ) : ℝ) * x) =
        Real.sin ((((n + 1 : ℕ) : ℝ) + 1 / 2) * x) - Real.sin (((n : ℝ) + 1 / 2) * x) := by
      rw [Real.sin_sub_sin]
      have h1 : ((((n + 1 : ℕ) : ℝ) + 1 / 2) * x - ((n : ℝ) + 1 / 2) * x) / 2 = x / 2 := by
        push_cast; ring
      have h2 : ((((n + 1 : ℕ) : ℝ) + 1 / 2) * x + ((n : ℝ) + 1 / 2) * x) / 2 =
          ((n + 1 : ℕ) : ℝ) * x := by
        push_cast; ring
      rw [h1, h2]
    linarith

private lemma integral_cexp_int_mul (n : ℤ) :
    (∫ t in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (n : ℂ) * (t : ℂ))) =
      if n = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  split_ifs with hn
  · subst hn
    simp
  · have hIn : Complex.I * (n : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hn)
    let F : ℝ → ℂ := fun t => Complex.exp (Complex.I * (n : ℂ) * (t : ℂ)) / (Complex.I * (n : ℂ))
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt F (Complex.exp (Complex.I * (n : ℂ) * (t : ℂ))) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ => Complex.I * (n : ℂ) * (s : ℂ))
          (Complex.I * (n : ℂ) * 1) t :=
        (Complex.ofRealCLM.hasDerivAt).const_mul (Complex.I * (n : ℂ))
      have h2 : HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * (n : ℂ) * (s : ℂ)))
          (Complex.exp (Complex.I * (n : ℂ) * (t : ℂ)) * (Complex.I * (n : ℂ) * 1)) t :=
        h1.cexp
      have h3 := h2.div_const (Complex.I * (n : ℂ))
      rwa [mul_one, mul_div_cancel_right₀ _ hIn] at h3
    have hcont : ContinuousOn (fun t : ℝ => Complex.exp (Complex.I * (n : ℂ) * (t : ℂ)))
        (Set.uIcc 0 (2 * Real.pi)) := by
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)]
    dsimp [F]
    have h2pi : Complex.exp (Complex.I * (n : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      have heq : Complex.I * (n : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
          (n : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [heq]
      exact Complex.exp_int_mul_two_pi_mul_I n
    rw [h2pi]
    simp

private lemma integral_cos_mul_cos (k m : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    (∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos ((k : ℝ) * t) * Real.cos ((m : ℝ) * t)) =
      if k = m then Real.pi else 0 := by
  have hident : ∀ t : ℝ, Real.cos ((k : ℝ) * t) * Real.cos ((m : ℝ) * t) =
      (1 / 2 : ℝ) * (Complex.exp (Complex.I * ((k : ℤ) + (m : ℤ) : ℤ) * (t : ℂ))).re +
      (1 / 2 : ℝ) * (Complex.exp (Complex.I * ((k : ℤ) - (m : ℤ) : ℤ) * (t : ℂ))).re := by
    intro t
    have hre : ∀ z : ℤ,
        (Complex.exp (Complex.I * (z : ℂ) * (t : ℂ))).re = Real.cos ((z : ℝ) * t) := by
      intro z
      have h1 : Complex.I * (z : ℂ) * (t : ℂ) = (((z : ℝ) * t : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [h1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    rw [hre ((k : ℤ) + (m : ℤ)), hre ((k : ℤ) - (m : ℤ))]
    push_cast
    rw [add_mul, sub_mul, Real.cos_add, Real.cos_sub]
    ring
  simp_rw [hident]
  have hint : ∀ z : ℤ, IntervalIntegrable
      (fun t : ℝ => (Complex.exp (Complex.I * (z : ℂ) * (t : ℂ))).re)
      MeasureTheory.volume 0 (2 * Real.pi) := by
    intro z; exact (by fun_prop : Continuous _).intervalIntegrable _ _
  have hintC : ∀ z : ℤ, IntervalIntegrable
      (fun t : ℝ => Complex.exp (Complex.I * (z : ℂ) * (t : ℂ)))
      MeasureTheory.volume 0 (2 * Real.pi) := by
    intro z; exact (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [intervalIntegral.integral_add ((hint _).const_mul _) ((hint _).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hre_int : ∀ z : ℤ,
      (∫ t in (0 : ℝ)..(2 * Real.pi), (Complex.exp (Complex.I * (z : ℂ) * (t : ℂ))).re) =
        (∫ t in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (z : ℂ) * (t : ℂ))).re := by
    intro z
    exact Complex.reCLM.intervalIntegral_comp_comm (hintC z)
  rw [hre_int, hre_int, integral_cexp_int_mul, integral_cexp_int_mul]
  have hne : ((k : ℤ) + (m : ℤ)) ≠ 0 := by omega
  rw [if_neg hne]
  simp only [Complex.zero_re, mul_zero, zero_add]
  by_cases hkm : k = m
  · subst hkm
    simp [sub_self]
  · have hsub : ((k : ℤ) - (m : ℤ)) ≠ 0 := by omega
    rw [if_neg hsub, if_neg hkm]
    simp

private lemma integral_sin_mul_cos (k m : ℕ) :
    (∫ t in (0 : ℝ)..(2 * Real.pi), Real.sin ((k : ℝ) * t) * Real.cos ((m : ℝ) * t)) = 0 := by
  have hident : ∀ t : ℝ, Real.sin ((k : ℝ) * t) * Real.cos ((m : ℝ) * t) =
      (1 / 2 : ℝ) * (Complex.exp (Complex.I * ((k : ℤ) + (m : ℤ) : ℤ) * (t : ℂ))).im +
      (1 / 2 : ℝ) * (Complex.exp (Complex.I * ((k : ℤ) - (m : ℤ) : ℤ) * (t : ℂ))).im := by
    intro t
    have him : ∀ z : ℤ,
        (Complex.exp (Complex.I * (z : ℂ) * (t : ℂ))).im = Real.sin ((z : ℝ) * t) := by
      intro z
      have h1 : Complex.I * (z : ℂ) * (t : ℂ) = (((z : ℝ) * t : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [h1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    rw [him ((k : ℤ) + (m : ℤ)), him ((k : ℤ) - (m : ℤ))]
    push_cast
    rw [add_mul, sub_mul, Real.sin_add, Real.sin_sub]
    ring
  simp_rw [hident]
  have hint : ∀ z : ℤ, IntervalIntegrable
      (fun t : ℝ => (Complex.exp (Complex.I * (z : ℂ) * (t : ℂ))).im)
      MeasureTheory.volume 0 (2 * Real.pi) := by
    intro z; exact (by fun_prop : Continuous _).intervalIntegrable _ _
  have hintC : ∀ z : ℤ, IntervalIntegrable
      (fun t : ℝ => Complex.exp (Complex.I * (z : ℂ) * (t : ℂ)))
      MeasureTheory.volume 0 (2 * Real.pi) := by
    intro z; exact (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [intervalIntegral.integral_add ((hint _).const_mul _) ((hint _).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have him_int : ∀ z : ℤ,
      (∫ t in (0 : ℝ)..(2 * Real.pi), (Complex.exp (Complex.I * (z : ℂ) * (t : ℂ))).im) =
        (∫ t in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (z : ℂ) * (t : ℂ))).im := by
    intro z
    exact Complex.imCLM.intervalIntegral_comp_comm (hintC z)
  rw [him_int, him_int, integral_cexp_int_mul, integral_cexp_int_mul]
  split_ifs <;> simp

private lemma integral_cos_nat (k : ℕ) (hk : 1 ≤ k) :
    (∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos ((k : ℝ) * t)) = 0 := by
  have hident : ∀ t : ℝ, Real.cos ((k : ℝ) * t) =
      (Complex.exp (Complex.I * ((k : ℤ) : ℂ) * (t : ℂ))).re := by
    intro t
    have h1 : Complex.I * ((k : ℤ) : ℂ) * (t : ℂ) = (((k : ℝ) * t : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  simp_rw [hident]
  have hintC : IntervalIntegrable
      (fun t : ℝ => Complex.exp (Complex.I * ((k : ℤ) : ℂ) * (t : ℂ)))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hre_int :
      (∫ t in (0 : ℝ)..(2 * Real.pi), (Complex.exp (Complex.I * ((k : ℤ) : ℂ) * (t : ℂ))).re) =
        (∫ t in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * ((k : ℤ) : ℂ) * (t : ℂ))).re :=
    Complex.reCLM.intervalIntegral_comp_comm hintC
  rw [hre_int, integral_cexp_int_mul]
  have hne : (k : ℤ) ≠ 0 := by omega
  rw [if_neg hne]
  simp

private lemma integral_sin_nat (k : ℕ) :
    (∫ t in (0 : ℝ)..(2 * Real.pi), Real.sin ((k : ℝ) * t)) = 0 := by
  have := integral_sin_mul_cos k 0
  simpa using this

/-! ### Part 1: Admissibility of {m^q : m ≥ A} (Belov-Konyagin Theorem 0.1(3)) -/

private lemma summable_inv_shift_pow (q A : ℕ) (hq : 2 ≤ q) (hA : 1 ≤ A) :
    Summable (fun j : ℕ => ((j + A : ℕ) : ℝ)⁻¹ ^ q) := by
  have hbase : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) :=
    (Real.summable_nat_pow_inv (p := 2)).mpr Nat.one_lt_two
  have hshift : Summable (fun j : ℕ => (((j + A : ℕ) : ℝ) ^ 2)⁻¹) :=
    hbase.comp_injective (fun a b h => by omega)
  refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_) hshift
  rw [inv_pow]
  have hge1 : (1 : ℝ) ≤ ((j + A : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j + A)
  have hpow : ((j + A : ℕ) : ℝ) ^ 2 ≤ ((j + A : ℕ) : ℝ) ^ q :=
    pow_le_pow_right₀ hge1 hq
  exact inv_anti₀ (by positivity) hpow

private lemma summable_sin_div_pow (q A : ℕ) (hq : 2 ≤ q) (hA : 1 ≤ A) (x : ℝ) :
    Summable (fun j : ℕ => Real.sin (x / ((j + A : ℕ) : ℝ) ^ q)) := by
  refine Summable.of_norm_bounded ((summable_inv_shift_pow q A hq hA).mul_left |x|) ?_
  intro j
  rw [Real.norm_eq_abs]
  calc
    |Real.sin (x / ((j + A : ℕ) : ℝ) ^ q)| ≤ |x / ((j + A : ℕ) : ℝ) ^ q| :=
      Real.abs_sin_le_abs
    _ = |x| * ((j + A : ℕ) : ℝ)⁻¹ ^ q := by
      rw [abs_div, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℝ) (j + A)) q),
          div_eq_mul_inv, inv_pow]

private lemma alt_sum_even_lower {I : ℕ → ℝ} (hanti : ∀ k ≥ 1, I (k + 1) ≤ I k) (m : ℕ) :
    -I 1 + I (2 * m + 1) ≤ ∑ k ∈ Finset.Ico 1 (2 * m + 1), (-1 : ℝ) ^ k * I k := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : Finset.Ico 1 (2 * (m + 1) + 1) =
        insert (2 * m + 2) (insert (2 * m + 1) (Finset.Ico 1 (2 * m + 1))) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnot1 : 2 * m + 1 ∉ Finset.Ico 1 (2 * m + 1) := by simp
    have hnot2 : 2 * m + 2 ∉ insert (2 * m + 1) (Finset.Ico 1 (2 * m + 1)) := by
      simp only [Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_insert hnot2, Finset.sum_insert hnot1]
    have hp1 : (-1 : ℝ) ^ (2 * m + 1) = -1 := by
      rw [pow_succ, pow_mul]; norm_num
    have hp2 : (-1 : ℝ) ^ (2 * m + 2) = 1 := by
      have : 2 * m + 2 = 2 * (m + 1) := by ring
      rw [this, pow_mul]; norm_num
    rw [hp1, hp2]
    have hstep := hanti (2 * m + 2) (by omega)
    have h2 : 2 * (m + 1) + 1 = 2 * m + 3 := by ring
    rw [h2]
    linarith

private lemma alt_sum_with_rem_lower {I : ℕ → ℝ} (hanti : ∀ k ≥ 1, I (k + 1) ≤ I k)
    (K : ℕ) (hK : 1 ≤ K) (R : ℝ) (hR0 : 0 ≤ R) (hRK : R ≤ I K) :
    -I 1 ≤ (∑ k ∈ Finset.Ico 1 K, (-1 : ℝ) ^ k * I k) + (-1 : ℝ) ^ K * R := by
  rcases Nat.even_or_odd K with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hm1 : 1 ≤ m := by omega
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm1
    have hKeq : K = 2 * r + 2 := by omega
    rw [hKeq]
    have hsplit : Finset.Ico 1 (2 * r + 2) = insert (2 * r + 1) (Finset.Ico 1 (2 * r + 1)) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnot : 2 * r + 1 ∉ Finset.Ico 1 (2 * r + 1) := by simp
    rw [hsplit, Finset.sum_insert hnot]
    have hp1 : (-1 : ℝ) ^ (2 * r + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    have hp2 : (-1 : ℝ) ^ (2 * r + 2) = 1 := by
      have : 2 * r + 2 = 2 * (r + 1) := by ring
      rw [this, pow_mul]; norm_num
    rw [hp1, hp2]
    have hih := alt_sum_even_lower hanti r
    linarith
  · rw [hm]
    have hp1 : (-1 : ℝ) ^ (2 * m + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    rw [hp1]
    have hih := alt_sum_even_lower hanti m
    rw [hm] at hRK
    linarith

private lemma integral_rpow_sin_lower (q : ℕ) (hq : 2 ≤ q) (a M : ℝ)
    (ha0 : 0 < a) (ha : a ≤ Real.pi / 4) (hM : Real.pi < M) :
    (1 / 40 : ℝ) ≤ ∫ u in a..M, u ^ (-(1 : ℝ) - 1 / (q : ℝ)) * Real.sin u := by
  let p : ℝ := -(1 : ℝ) - 1 / (q : ℝ)
  let h : ℝ → ℝ := fun u => u ^ p
  have hp_neg : p < 0 := by
    dsimp [p]
    have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
    linarith [div_pos one_pos hqpos]
  have hh_pos : ∀ u : ℝ, 0 < u → 0 < h u := fun u hu => Real.rpow_pos_of_pos hu p
  have hh_anti : ∀ u v : ℝ, 0 < u → u ≤ v → h v ≤ h u := fun u v hu huv =>
    Real.rpow_le_rpow_of_nonpos hu huv hp_neg.le
  have hh_cont : ∀ u v : ℝ, 0 < u → u ≤ v →
      ContinuousOn (fun t => h t * Real.sin t) (Set.uIcc u v) := by
    intro u v hu huv
    rw [Set.uIcc_of_le huv]
    refine ContinuousOn.mul ?_ Real.continuous_sin.continuousOn
    refine ContinuousOn.rpow_const continuousOn_id fun t ht => Or.inl (lt_of_lt_of_le hu ht.1).ne'
  have hint : ∀ u v : ℝ, 0 < u → u ≤ v →
      IntervalIntegrable (fun t => h t * Real.sin t) MeasureTheory.volume u v :=
    fun u v hu huv => (hh_cont u v hu huv).intervalIntegrable
  -- Split [a, M] into [a, pi], [k*pi, (k+1)*pi] for 1 <= k < K, and [K*pi, M]
  let K : ℕ := Nat.floor (M / Real.pi)
  have hK1 : 1 ≤ K := by
    rw [Nat.one_le_floor_iff]
    exact (one_lt_div Real.pi_pos).mpr hM |>.le
  have hKpi_le : (K : ℝ) * Real.pi ≤ M := by
    have := Nat.floor_le (div_nonneg (lt_trans Real.pi_pos hM).le Real.pi_pos.le)
    exact (le_div_iff₀ Real.pi_pos).mp this
  have hM_lt : M < ((K + 1 : ℕ) : ℝ) * Real.pi := by
    have := Nat.lt_floor_add_one (M / Real.pi)
    push_cast
    exact (div_lt_iff₀ Real.pi_pos).mp this
  have ha_le_pi : a ≤ Real.pi := le_trans ha (by linarith [Real.pi_pos])
  have hsplit1 : (∫ u in a..M, h u * Real.sin u) =
      (∫ u in a..Real.pi, h u * Real.sin u) +
      (∫ u in Real.pi..((K : ℝ) * Real.pi), h u * Real.sin u) +
      (∫ u in ((K : ℝ) * Real.pi)..M, h u * Real.sin u) := by
    have hKpi_pos : 0 < (K : ℝ) * Real.pi := by positivity
    have hpi_le_Kpi : Real.pi ≤ (K : ℝ) * Real.pi := by
      have : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
      nlinarith [Real.pi_pos]
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hint a Real.pi ha0 ha_le_pi) (hint Real.pi ((K : ℝ) * Real.pi) Real.pi_pos hpi_le_Kpi)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hint a ((K : ℝ) * Real.pi) ha0 (ha_le_pi.trans hpi_le_Kpi))
      (hint ((K : ℝ) * Real.pi) M hKpi_pos hKpi_le)
    linarith
  have hmid : (∫ u in Real.pi..((K : ℝ) * Real.pi), h u * Real.sin u) =
      ∑ k ∈ Finset.Ico 1 K, ∫ u in ((k : ℝ) * Real.pi)..(((k + 1 : ℕ) : ℝ) * Real.pi),
        h u * Real.sin u := by
    have hsum := intervalIntegral.sum_integral_adjacent_intervals_Ico (m := 1) (n := K)
      (f := fun u => h u * Real.sin u) (μ := MeasureTheory.volume)
      (a := fun k : ℕ => (k : ℝ) * Real.pi) hK1 (fun k hk => by
        have hk1 : 1 ≤ k := (Set.mem_Ico.mp hk).1
        have hkpos : 0 < (k : ℝ) * Real.pi := by positivity
        have hle : (k : ℝ) * Real.pi ≤ ((k + 1 : ℕ) : ℝ) * Real.pi := by
          push_cast; nlinarith [Real.pi_pos]
        exact hint _ _ hkpos hle)
    simpa using hsum.symm
  -- Rewrite each arch k >= 1 as (-1)^k * I k
  let I : ℕ → ℝ := fun k => ∫ t in (0 : ℝ)..Real.pi, h (t + (k : ℝ) * Real.pi) * Real.sin t
  have harch : ∀ k : ℕ, 1 ≤ k →
      (∫ u in ((k : ℝ) * Real.pi)..(((k + 1 : ℕ) : ℝ) * Real.pi), h u * Real.sin u) =
        (-1 : ℝ) ^ k * I k := by
    intro k _
    have hcomp := intervalIntegral.integral_comp_add_right
      (f := fun u => h u * Real.sin u) (a := (0 : ℝ)) (b := Real.pi) ((k : ℝ) * Real.pi)
    have h0 : (0 : ℝ) + (k : ℝ) * Real.pi = (k : ℝ) * Real.pi := zero_add _
    have h1 : Real.pi + (k : ℝ) * Real.pi = ((k + 1 : ℕ) : ℝ) * Real.pi := by push_cast; ring
    rw [h0, h1] at hcomp
    rw [← hcomp]
    have hsin : ∀ t : ℝ, h (t + (k : ℝ) * Real.pi) * Real.sin (t + (k : ℝ) * Real.pi) =
        (-1 : ℝ) ^ k * (h (t + (k : ℝ) * Real.pi) * Real.sin t) := by
      intro t
      rw [Real.sin_add_nat_mul_pi]
      ring
    simp_rw [hsin]
    rw [intervalIntegral.integral_const_mul]
  let R : ℝ := ∫ t in (0 : ℝ)..(M - (K : ℝ) * Real.pi), h (t + (K : ℝ) * Real.pi) * Real.sin t
  have hrem : (∫ u in ((K : ℝ) * Real.pi)..M, h u * Real.sin u) = (-1 : ℝ) ^ K * R := by
    have hcomp := intervalIntegral.integral_comp_add_right
      (f := fun u => h u * Real.sin u) (a := (0 : ℝ)) (b := M - (K : ℝ) * Real.pi)
      ((K : ℝ) * Real.pi)
    have h0 : (0 : ℝ) + (K : ℝ) * Real.pi = (K : ℝ) * Real.pi := zero_add _
    have h1 : M - (K : ℝ) * Real.pi + (K : ℝ) * Real.pi = M := sub_add_cancel _ _
    rw [h0, h1] at hcomp
    rw [← hcomp]
    have hsin : ∀ t : ℝ, h (t + (K : ℝ) * Real.pi) * Real.sin (t + (K : ℝ) * Real.pi) =
        (-1 : ℝ) ^ K * (h (t + (K : ℝ) * Real.pi) * Real.sin t) := by
      intro t
      rw [Real.sin_add_nat_mul_pi]
      ring
    simp_rw [hsin]
    rw [intervalIntegral.integral_const_mul]
  have hI_int : ∀ k : ℕ, 1 ≤ k → ∀ c d : ℝ, 0 ≤ c → c ≤ d → d ≤ Real.pi →
      IntervalIntegrable (fun t => h (t + (k : ℝ) * Real.pi) * Real.sin t)
        MeasureTheory.volume c d := by
    intro k hk c d hc hcd _
    have hcont : ContinuousOn (fun t => h (t + (k : ℝ) * Real.pi) * Real.sin t) (Set.uIcc c d) := by
      rw [Set.uIcc_of_le hcd]
      refine ContinuousOn.mul ?_ Real.continuous_sin.continuousOn
      refine ContinuousOn.rpow_const (continuousOn_id.add continuousOn_const) fun t ht => ?_
      left
      have hkpos : 0 < (k : ℝ) * Real.pi := by positivity
      linarith [ht.1]
    exact hcont.intervalIntegrable
  have hanti : ∀ k : ℕ, 1 ≤ k → I (k + 1) ≤ I k := by
    intro k hk
    apply intervalIntegral.integral_mono_on Real.pi_pos.le
      (hI_int (k + 1) (by omega) 0 Real.pi le_rfl Real.pi_pos.le le_rfl)
      (hI_int k hk 0 Real.pi le_rfl Real.pi_pos.le le_rfl)
    intro t ht
    have hsin_nn : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2
    have hpos : 0 < t + (k : ℝ) * Real.pi := by
      have : 0 < (k : ℝ) * Real.pi := by positivity
      linarith [ht.1]
    have hle : t + (k : ℝ) * Real.pi ≤ t + ((k + 1 : ℕ) : ℝ) * Real.pi := by
      push_cast; nlinarith [Real.pi_pos]
    exact mul_le_mul_of_nonneg_right (hh_anti _ _ hpos hle) hsin_nn
  have hR0 : 0 ≤ R := by
    apply intervalIntegral.integral_nonneg (sub_nonneg.mpr hKpi_le)
    intro t ht
    have ht_le_pi : t ≤ Real.pi := by
      have : M - (K : ℝ) * Real.pi ≤ Real.pi := by push_cast at hM_lt; linarith
      exact ht.2.trans this
    have hpos : 0 < t + (K : ℝ) * Real.pi := by
      have : 0 < (K : ℝ) * Real.pi := by positivity
      linarith [ht.1]
    exact mul_nonneg (hh_pos _ hpos).le (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 ht_le_pi)
  have hRK : R ≤ I K := by
    have hMsub_nn : 0 ≤ M - (K : ℝ) * Real.pi := sub_nonneg.mpr hKpi_le
    have hMsub_le : M - (K : ℝ) * Real.pi ≤ Real.pi := by push_cast at hM_lt; linarith
    have hsplitR := intervalIntegral.integral_add_adjacent_intervals
      (hI_int K hK1 0 (M - (K : ℝ) * Real.pi) le_rfl hMsub_nn hMsub_le)
      (hI_int K hK1 (M - (K : ℝ) * Real.pi) Real.pi hMsub_nn hMsub_le le_rfl)
    have htail_nn : 0 ≤ ∫ t in (M - (K : ℝ) * Real.pi)..Real.pi,
        h (t + (K : ℝ) * Real.pi) * Real.sin t := by
      apply intervalIntegral.integral_nonneg hMsub_le
      intro t ht
      have ht0 : 0 ≤ t := hMsub_nn.trans ht.1
      have hpos : 0 < t + (K : ℝ) * Real.pi := by
        have : 0 < (K : ℝ) * Real.pi := by positivity
        linarith
      exact mul_nonneg (hh_pos _ hpos).le (Real.sin_nonneg_of_nonneg_of_le_pi ht0 ht.2)
    dsimp [R, I] at hsplitR ⊢
    linarith
  have htail_bound : -I 1 ≤
      (∫ u in Real.pi..((K : ℝ) * Real.pi), h u * Real.sin u) +
      (∫ u in ((K : ℝ) * Real.pi)..M, h u * Real.sin u) := by
    rw [hmid, Finset.sum_congr rfl (fun k hk => harch k (Finset.mem_Ico.mp hk).1), hrem]
    exact alt_sum_with_rem_lower hanti K hK1 R hR0 hRK
  -- Now prove (∫ u in a..pi, h u * sin u) - I 1 >= 1/40
  have hhead : (1 / 40 : ℝ) ≤ (∫ u in a..Real.pi, h u * Real.sin u) - I 1 := by
    have hpi4_pos : (0 : ℝ) < Real.pi / 4 := by positivity
    have hpi4_le : Real.pi / 4 ≤ Real.pi := by linarith [Real.pi_pos]
    have hI0_ge : (∫ u in (Real.pi / 4)..Real.pi, h u * Real.sin u) ≤
        ∫ u in a..Real.pi, h u * Real.sin u := by
      have hsp := intervalIntegral.integral_add_adjacent_intervals
        (hint a (Real.pi / 4) ha0 ha) (hint (Real.pi / 4) Real.pi hpi4_pos hpi4_le)
      have hnn : 0 ≤ ∫ u in a..(Real.pi / 4), h u * Real.sin u := by
        apply intervalIntegral.integral_nonneg ha
        intro u hu
        have hu_pos : 0 < u := lt_of_lt_of_le ha0 hu.1
        have hu_le : u ≤ Real.pi := hu.2.trans hpi4_le
        exact mul_nonneg (hh_pos u hu_pos).le
          (Real.sin_nonneg_of_nonneg_of_le_pi hu_pos.le hu_le)
      linarith
    have hI1_sp : I 1 =
        (∫ t in (0 : ℝ)..(Real.pi / 4), h (t + Real.pi) * Real.sin t) +
        (∫ t in (Real.pi / 4)..Real.pi, h (t + Real.pi) * Real.sin t) := by
      have := intervalIntegral.integral_add_adjacent_intervals
        (hI_int 1 le_rfl 0 (Real.pi / 4) le_rfl hpi4_pos.le hpi4_le)
        (hI_int 1 le_rfl (Real.pi / 4) Real.pi hpi4_pos.le hpi4_le le_rfl)
      simpa [I] using this.symm
    have hcos_pi4 : (1 / 2 : ℝ) ≤ Real.cos (Real.pi / 4) := by
      rw [Real.cos_pi_div_four]
      have : (1 : ℝ) ≤ Real.sqrt 2 := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by norm_num)
      linarith
    -- Upper bound on first piece of I 1: <= (1/2) * h pi
    have hI1a : (∫ t in (0 : ℝ)..(Real.pi / 4), h (t + Real.pi) * Real.sin t) ≤
        (1 / 2 : ℝ) * h Real.pi := by
      have h1 : (∫ t in (0 : ℝ)..(Real.pi / 4), h (t + Real.pi) * Real.sin t) ≤
          ∫ t in (0 : ℝ)..(Real.pi / 4), h Real.pi * Real.sin t := by
        apply intervalIntegral.integral_mono_on hpi4_pos.le
          (by simpa using hI_int 1 le_rfl 0 (Real.pi / 4) le_rfl hpi4_pos.le hpi4_le)
          ((Real.continuous_sin.const_mul (h Real.pi)).intervalIntegrable _ _)
        intro t ht
        have hsin_nn : 0 ≤ Real.sin t :=
          Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (ht.2.trans hpi4_le)
        exact mul_le_mul_of_nonneg_right (hh_anti Real.pi (t + Real.pi) Real.pi_pos (by linarith [ht.1])) hsin_nn
      rw [intervalIntegral.integral_const_mul, integral_sin, Real.cos_zero] at h1
      have hpos : 0 ≤ h Real.pi := (hh_pos Real.pi Real.pi_pos).le
      nlinarith
    -- Lower bound on difference on [pi/4, pi]: >= (3/4) * h pi
    have hdiff_ge : (3 / 4 : ℝ) * h Real.pi ≤
        (∫ t in (Real.pi / 4)..Real.pi, h t * Real.sin t) -
        (∫ t in (Real.pi / 4)..Real.pi, h (t + Real.pi) * Real.sin t) := by
      rw [← intervalIntegral.integral_sub (hint (Real.pi / 4) Real.pi hpi4_pos hpi4_le)
        (by simpa using hI_int 1 le_rfl (Real.pi / 4) Real.pi hpi4_pos.le hpi4_le le_rfl)]
      have h1 : (∫ t in (Real.pi / 4)..Real.pi, ((1 / 2 : ℝ) * h Real.pi) * Real.sin t) ≤
          ∫ t in (Real.pi / 4)..Real.pi, (h t * Real.sin t - h (t + Real.pi) * Real.sin t) := by
        apply intervalIntegral.integral_mono_on hpi4_le
          ((Real.continuous_sin.const_mul _).intervalIntegrable _ _)
          ((hint (Real.pi / 4) Real.pi hpi4_pos hpi4_le).sub
            (by simpa using hI_int 1 le_rfl (Real.pi / 4) Real.pi hpi4_pos.le hpi4_le le_rfl))
        intro t ht
        have ht_pos : 0 < t := lt_of_lt_of_le hpi4_pos ht.1
        have hsin_nn : 0 ≤ Real.sin t :=
          Real.sin_nonneg_of_nonneg_of_le_pi ht_pos.le ht.2
        have h2t : 2 * t ≤ t + Real.pi := by linarith [ht.2]
        have hhalf : h (t + Real.pi) ≤ (1 / 2 : ℝ) * h t := by
          have hstep1 : h (t + Real.pi) ≤ h (2 * t) := hh_anti (2 * t) (t + Real.pi) (by linarith) h2t
          have hstep2 : h (2 * t) = (2 : ℝ) ^ p * h t := by
            dsimp [h]
            exact Real.mul_rpow (by norm_num) ht_pos.le
          have h2p : (2 : ℝ) ^ p ≤ (1 / 2 : ℝ) := by
            have hple : p ≤ -1 := by
              dsimp [p]
              have : (0 : ℝ) < 1 / (q : ℝ) := by positivity
              linarith
            calc
              (2 : ℝ) ^ p ≤ (2 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hple
              _ = 1 / 2 := by norm_num
          have hht_nn : 0 ≤ h t := (hh_pos t ht_pos).le
          nlinarith
        have hge_pi : h Real.pi ≤ h t := hh_anti t Real.pi ht_pos ht.2
        have hcoeff : (1 / 2 : ℝ) * h Real.pi ≤ h t - h (t + Real.pi) := by linarith
        have := mul_le_mul_of_nonneg_right hcoeff hsin_nn
        linarith
      rw [intervalIntegral.integral_const_mul, integral_sin, Real.cos_pi] at h1
      have hpos : 0 ≤ h Real.pi := (hh_pos Real.pi Real.pi_pos).le
      nlinarith
    -- Finally h pi >= 1 / 10
    have hhpi_ge : (1 / 10 : ℝ) ≤ h Real.pi := by
      dsimp [h, p]
      have hpi1 : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
      have hple : (-2 : ℝ) ≤ -(1 : ℝ) - 1 / (q : ℝ) := by
        have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
        have : (1 : ℝ) / (q : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hq2
        linarith
      have h1 : Real.pi ^ (-2 : ℝ) ≤ Real.pi ^ (-(1 : ℝ) - 1 / (q : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hpi1 hple
      have h2 : (1 / 10 : ℝ) ≤ Real.pi ^ (-2 : ℝ) := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg Real.pi_pos.le,
            Real.rpow_natCast]
        have hpi_lt : Real.pi < 3.15 := by linarith [Real.pi_lt_d2]
        have hsq : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_pos]
        rw [one_div]
        exact inv_anti₀ (by positivity) hsq.le
      linarith
    linarith
  linarith

private lemma integral_sin_div_pow_lower (q A B : ℕ) (hq : 2 ≤ q) (hA : 1 ≤ A) (x : ℝ)
    (hx : Real.pi * (A : ℝ) ^ q < x) (hB : x / (B : ℝ) ^ q ≤ Real.pi / 4) (hAB : A < B) :
    x ^ ((1 : ℝ) / (q : ℝ)) / (40 * (q : ℝ)) ≤
      ∫ t in (A : ℝ)..(B : ℝ), Real.sin (x / t ^ q) := by
  have hApos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr hA
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (by omega)
  have hxpos : 0 < x := lt_trans (by positivity) hx
  have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
  let a : ℝ := x / (B : ℝ) ^ q
  let M : ℝ := x / (A : ℝ) ^ q
  have ha0 : 0 < a := by positivity
  have hM : Real.pi < M := (lt_div_iff₀ (by positivity)).mpr hx
  have ha_le_M : a ≤ M := le_trans hB (by linarith [Real.pi_pos])
  -- Substitution t = phi u = x^(1/q) * u^(-1/q)
  let φ : ℝ → ℝ := fun u => x ^ ((1 : ℝ) / (q : ℝ)) * u ^ (-(1 : ℝ) / (q : ℝ))
  let φ' : ℝ → ℝ := fun u =>
    -(x ^ ((1 : ℝ) / (q : ℝ)) / (q : ℝ)) * u ^ (-(1 : ℝ) - 1 / (q : ℝ))
  have hφ_deriv : ∀ u ∈ Set.uIcc a M, HasDerivAt φ (φ' u) u := by
    intro u hu
    rw [Set.uIcc_of_le ha_le_M] at hu
    have hu_pos : 0 < u := lt_of_lt_of_le ha0 hu.1
    have h1 := (Real.hasDerivAt_rpow_const (x := u) (p := -(1 : ℝ) / (q : ℝ)) (Or.inl hu_pos.ne')).const_mul
      (x ^ ((1 : ℝ) / (q : ℝ)))
    have hder : x ^ ((1 : ℝ) / (q : ℝ)) * (-(1 : ℝ) / (q : ℝ) * u ^ (-(1 : ℝ) / (q : ℝ) - 1)) =
        φ' u := by
      dsimp [φ']
      have hexp : -(1 : ℝ) / (q : ℝ) - 1 = -(1 : ℝ) - 1 / (q : ℝ) := by ring
      rw [hexp]
      ring
    rwa [hder] at h1
  have hφ'_cont : ContinuousOn φ' (Set.uIcc a M) := by
    rw [Set.uIcc_of_le ha_le_M]
    refine ContinuousOn.mul continuousOn_const ?_
    refine ContinuousOn.rpow_const continuousOn_id fun u hu => Or.inl (lt_of_lt_of_le ha0 hu.1).ne'
  have hφ_pos : ∀ u ∈ Set.uIcc a M, 0 < φ u := by
    intro u hu
    rw [Set.uIcc_of_le ha_le_M] at hu
    have hu_pos : 0 < u := lt_of_lt_of_le ha0 hu.1
    exact mul_pos (Real.rpow_pos_of_pos hxpos _) (Real.rpow_pos_of_pos hu_pos _)
  have hg_cont : ContinuousOn (fun t : ℝ => Real.sin (x / t ^ q)) (φ '' Set.uIcc a M) := by
    refine Real.continuous_sin.comp_continuousOn
      (ContinuousOn.div continuousOn_const (continuousOn_id.pow q) ?_)
    rintro t ⟨u, hu, rfl⟩
    exact (pow_pos (hφ_pos u hu) q).ne'
  have hsub := intervalIntegral.integral_comp_mul_deriv' hφ_deriv hφ'_cont hg_cont
  have hφa : φ a = (B : ℝ) := by
    dsimp [φ, a]
    rw [Real.div_rpow hxpos.le (by positivity), mul_div_assoc',
        ← Real.rpow_add hxpos, show (1 : ℝ) / (q : ℝ) + -(1 : ℝ) / (q : ℝ) = 0 by ring,
        Real.rpow_zero, one_div, ← Real.rpow_neg (by positivity),
        show -(-(1 : ℝ) / (q : ℝ)) = (1 : ℝ) / (q : ℝ) by ring,
        ← Real.rpow_natCast, ← Real.rpow_mul hBpos.le,
        mul_one_div_cancel hqpos.ne', Real.rpow_one]
  have hφM : φ M = (A : ℝ) := by
    dsimp [φ, M]
    rw [Real.div_rpow hxpos.le (by positivity), mul_div_assoc',
        ← Real.rpow_add hxpos, show (1 : ℝ) / (q : ℝ) + -(1 : ℝ) / (q : ℝ) = 0 by ring,
        Real.rpow_zero, one_div, ← Real.rpow_neg (by positivity),
        show -(-(1 : ℝ) / (q : ℝ)) = (1 : ℝ) / (q : ℝ) by ring,
        ← Real.rpow_natCast, ← Real.rpow_mul hApos.le,
        mul_one_div_cancel hqpos.ne', Real.rpow_one]
  rw [hφa, hφM, intervalIntegral.integral_symm (a := (A : ℝ)) (b := (B : ℝ))] at hsub
  have hcomp_eq : ∀ u ∈ Set.uIcc a M,
      ((fun t : ℝ => Real.sin (x / t ^ q)) ∘ φ) u * φ' u =
        -(x ^ ((1 : ℝ) / (q : ℝ)) / (q : ℝ)) * (u ^ (-(1 : ℝ) - 1 / (q : ℝ)) * Real.sin u) := by
    intro u hu
    rw [Set.uIcc_of_le ha_le_M] at hu
    have hu_pos : 0 < u := lt_of_lt_of_le ha0 hu.1
    simp only [Function.comp_apply]
    have hpow : (φ u) ^ q = x / u := by
      dsimp [φ]
      rw [mul_pow, ← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hxpos.le,
          one_div_mul_cancel hqpos.ne', Real.rpow_one,
          ← Real.rpow_natCast (u ^ _), ← Real.rpow_mul hu_pos.le,
          show -(1 : ℝ) / (q : ℝ) * (q : ℝ) = -1 by field_simp,
          Real.rpow_neg_one, div_eq_mul_inv]
    rw [hpow, div_div_cancel₀ hxpos.ne']
    dsimp [φ']
    ring
  rw [intervalIntegral.integral_congr hcomp_eq, intervalIntegral.integral_const_mul] at hsub
  have heq : (∫ t in (A : ℝ)..(B : ℝ), Real.sin (x / t ^ q)) =
      (x ^ ((1 : ℝ) / (q : ℝ)) / (q : ℝ)) *
        ∫ u in a..M, u ^ (-(1 : ℝ) - 1 / (q : ℝ)) * Real.sin u := by
    linarith
  rw [heq]
  have hlow := integral_rpow_sin_lower q hq a M ha0 hB hM
  have hfac : 0 ≤ x ^ ((1 : ℝ) / (q : ℝ)) / (q : ℝ) := by positivity
  calc
    x ^ ((1 : ℝ) / (q : ℝ)) / (40 * (q : ℝ)) =
        (x ^ ((1 : ℝ) / (q : ℝ)) / (q : ℝ)) * (1 / 40) := by ring
    _ ≤ (x ^ ((1 : ℝ) / (q : ℝ)) / (q : ℝ)) *
        ∫ u in a..M, u ^ (-(1 : ℝ) - 1 / (q : ℝ)) * Real.sin u :=
      mul_le_mul_of_nonneg_left hlow hfac

private lemma sum_sub_integral_sin_div_pow_le (q A B : ℕ) (_hq : 2 ≤ q) (hA : 1 ≤ A) (x : ℝ)
    (hx : 1 ≤ x) (hJ : max A (Nat.ceil (x ^ ((1 : ℝ) / ((q : ℝ) + 1)))) ≤ B) :
    |∑ m ∈ Finset.Ico A B, Real.sin (x / (m : ℝ) ^ q) -
      ∫ t in (A : ℝ)..(B : ℝ), Real.sin (x / t ^ q)| ≤
      7 * x ^ ((1 : ℝ) / ((q : ℝ) + 1)) := by
  let g : ℝ → ℝ := fun t => Real.sin (x / t ^ q)
  have hAB : A ≤ B := le_trans (le_max_left _ _) hJ
  have hg_int : ∀ m : ℕ, 1 ≤ m →
      IntervalIntegrable g MeasureTheory.volume (m : ℝ) ((m + 1 : ℕ) : ℝ) := by
    intro m hm
    have hcont : ContinuousOn g (Set.uIcc (m : ℝ) ((m + 1 : ℕ) : ℝ)) := by
      rw [Set.uIcc_of_le (by push_cast; linarith)]
      refine Real.continuous_sin.comp_continuousOn
        (ContinuousOn.div continuousOn_const (continuousOn_id.pow q) ?_)
      intro t ht
      have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      exact (pow_pos (lt_of_lt_of_le hmpos ht.1) q).ne'
    exact hcont.intervalIntegrable
  have hint_sum : (∫ t in (A : ℝ)..(B : ℝ), g t) =
      ∑ m ∈ Finset.Ico A B, ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), g t := by
    have := intervalIntegral.sum_integral_adjacent_intervals_Ico (m := A) (n := B)
      (f := g) (μ := MeasureTheory.volume) (a := fun m : ℕ => (m : ℝ)) hAB
      (fun m hm => hg_int m (le_trans hA (Set.mem_Ico.mp hm).1))
    exact this.symm
  have hgm_int : ∀ m : ℕ, g (m : ℝ) =
      ∫ _ in (m : ℝ)..((m + 1 : ℕ) : ℝ), g (m : ℝ) := by
    intro m
    rw [intervalIntegral.integral_const]
    push_cast
    simp
  rw [hint_sum]
  have hdiff_eq : (∑ m ∈ Finset.Ico A B, g (m : ℝ)) -
      ∑ m ∈ Finset.Ico A B, ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), g t =
      ∑ m ∈ Finset.Ico A B, ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), (g (m : ℝ) - g t) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm1 : 1 ≤ m := le_trans hA (Finset.mem_Ico.mp hm).1
    conv_lhs => rw [hgm_int m]
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hg_int m hm1)]
  rw [hdiff_eq]
  have htri : |∑ m ∈ Finset.Ico A B, ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), (g (m : ℝ) - g t)| ≤
      ∑ m ∈ Finset.Ico A B, |∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), (g (m : ℝ) - g t)| :=
    Finset.abs_sum_le_sum_abs _ _
  let J : ℕ := max A (Nat.ceil (x ^ ((1 : ℝ) / ((q : ℝ) + 1))))
  have hAJ : A ≤ J := le_max_left _ _
  have hJB : J ≤ B := hJ
  have hsplit : ∑ m ∈ Finset.Ico A B, |∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), (g (m : ℝ) - g t)| =
      (∑ m ∈ Finset.Ico A J, |∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), (g (m : ℝ) - g t)|) +
      (∑ m ∈ Finset.Ico J B, |∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), (g (m : ℝ) - g t)|) :=
    (Finset.sum_Ico_consecutive _ hAJ hJB).symm
  -- Head bound: <= 2 * (J - A) <= 6 * x^(1/(q+1))
  have hhead : ∑ m ∈ Finset.Ico A J, |∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), (g (m : ℝ) - g t)| ≤
      6 * x ^ ((1 : ℝ) / ((q : ℝ) + 1)) := by
    have h1 : ∑ m ∈ Finset.Ico A J, |∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), (g (m : ℝ) - g t)| ≤
        ∑ _ ∈ Finset.Ico A J, (2 : ℝ) := by
      refine Finset.sum_le_sum fun m hm => ?_
      have hm1 : 1 ≤ m := le_trans hA (Finset.mem_Ico.mp hm).1
      have hle : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
      calc
        |∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), (g (m : ℝ) - g t)|
            ≤ ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), |g (m : ℝ) - g t| :=
          intervalIntegral.abs_integral_le_integral_abs hle
        _ ≤ ∫ _ in (m : ℝ)..((m + 1 : ℕ) : ℝ), (2 : ℝ) := by
          apply intervalIntegral.integral_mono_on hle
            ((intervalIntegrable_const.sub (hg_int m hm1)).abs) intervalIntegrable_const
          intro t _
          have hgm : |g (m : ℝ)| ≤ 1 := Real.abs_sin_le_one _
          have hgt : |g t| ≤ 1 := Real.abs_sin_le_one _
          have := abs_sub (g (m : ℝ)) (g t)
          linarith
        _ = 2 := by rw [intervalIntegral.integral_const]; push_cast; simp
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at h1
    have hxpow_ge1 : (1 : ℝ) ≤ x ^ ((1 : ℝ) / ((q : ℝ) + 1)) :=
      Real.one_le_rpow hx (by positivity)
    have hJA : ((J - A : ℕ) : ℝ) ≤ 3 * x ^ ((1 : ℝ) / ((q : ℝ) + 1)) := by
      by_cases hcmp : A ≤ Nat.ceil (x ^ ((1 : ℝ) / ((q : ℝ) + 1)))
      · have hJeq : J = Nat.ceil (x ^ ((1 : ℝ) / ((q : ℝ) + 1))) := max_eq_right hcmp
        rw [hJeq]
        have hceil : (Nat.ceil (x ^ ((1 : ℝ) / ((q : ℝ) + 1))) : ℝ) <
            x ^ ((1 : ℝ) / ((q : ℝ) + 1)) + 1 := Nat.ceil_lt_add_one (by positivity)
        have hsub : ((Nat.ceil (x ^ ((1 : ℝ) / ((q : ℝ) + 1))) - A : ℕ) : ℝ) ≤
            (Nat.ceil (x ^ ((1 : ℝ) / ((q : ℝ) + 1))) : ℝ) := by
          exact_mod_cast Nat.sub_le _ _
        linarith
      · have hJeq : J = A := max_eq_left (le_of_not_ge hcmp)
        rw [hJeq, Nat.sub_self, Nat.cast_zero]
        linarith
    linarith
  -- Tail bound: telescoping x / m^q - x / (m+1)^q <= x / J^q <= x^(1/(q+1))
  have htail : ∑ m ∈ Finset.Ico J B, |∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), (g (m : ℝ) - g t)| ≤
      x ^ ((1 : ℝ) / ((q : ℝ) + 1)) := by
    have h1 : ∑ m ∈ Finset.Ico J B, |∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), (g (m : ℝ) - g t)| ≤
        ∑ m ∈ Finset.Ico J B, (x / (m : ℝ) ^ q - x / ((m + 1 : ℕ) : ℝ) ^ q) := by
      refine Finset.sum_le_sum fun m hm => ?_
      have hm1 : 1 ≤ m := le_trans (le_trans hA hAJ) (Finset.mem_Ico.mp hm).1
      have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
      have hle : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
      calc
        |∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), (g (m : ℝ) - g t)|
            ≤ ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), |g (m : ℝ) - g t| :=
          intervalIntegral.abs_integral_le_integral_abs hle
        _ ≤ ∫ _ in (m : ℝ)..((m + 1 : ℕ) : ℝ), (x / (m : ℝ) ^ q - x / ((m + 1 : ℕ) : ℝ) ^ q) := by
          apply intervalIntegral.integral_mono_on hle
            ((intervalIntegrable_const.sub (hg_int m hm1)).abs) intervalIntegrable_const
          intro t ht
          have ht_pos : 0 < t := lt_of_lt_of_le hmpos ht.1
          have hpow1 : (m : ℝ) ^ q ≤ t ^ q := pow_le_pow_left₀ hmpos.le ht.1 q
          have hpow2 : t ^ q ≤ ((m + 1 : ℕ) : ℝ) ^ q := pow_le_pow_left₀ ht_pos.le ht.2 q
          have hdiv1 : x / t ^ q ≤ x / (m : ℝ) ^ q :=
            div_le_div_of_nonneg_left (by linarith) (pow_pos hmpos q) hpow1
          have hdiv2 : x / ((m + 1 : ℕ) : ℝ) ^ q ≤ x / t ^ q :=
            div_le_div_of_nonneg_left (by linarith) (pow_pos ht_pos q) hpow2
          calc
            |g (m : ℝ) - g t| ≤ |x / (m : ℝ) ^ q - x / t ^ q| := abs_sin_sub_sin_le _ _
            _ = x / (m : ℝ) ^ q - x / t ^ q := abs_of_nonneg (sub_nonneg.mpr hdiv1)
            _ ≤ x / (m : ℝ) ^ q - x / ((m + 1 : ℕ) : ℝ) ^ q := by linarith
        _ = x / (m : ℝ) ^ q - x / ((m + 1 : ℕ) : ℝ) ^ q := by
          rw [intervalIntegral.integral_const]; push_cast; simp
    have htele : ∑ m ∈ Finset.Ico J B, (x / (m : ℝ) ^ q - x / ((m + 1 : ℕ) : ℝ) ^ q) =
        x / (J : ℝ) ^ q - x / (B : ℝ) ^ q := by
      have hneg := Finset.sum_Ico_sub (f := fun m : ℕ => x / (m : ℝ) ^ q) hJB
      have hrev : ∑ m ∈ Finset.Ico J B, (x / (m : ℝ) ^ q - x / ((m + 1 : ℕ) : ℝ) ^ q) =
          -(∑ m ∈ Finset.Ico J B, (x / ((m + 1 : ℕ) : ℝ) ^ q - x / (m : ℝ) ^ q)) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun m _ => by ring
      rw [hrev, hneg]; ring
    have hJge : x ^ ((1 : ℝ) / ((q : ℝ) + 1)) ≤ (J : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_right A _))
    have hJpow : x ^ ((q : ℝ) / ((q : ℝ) + 1)) ≤ (J : ℝ) ^ q := by
      have h1 : (x ^ ((1 : ℝ) / ((q : ℝ) + 1))) ^ q ≤ (J : ℝ) ^ q :=
        pow_le_pow_left₀ (by positivity) hJge q
      rw [← Real.rpow_natCast (x ^ _), ← Real.rpow_mul (by linarith)] at h1
      have hexp : (1 : ℝ) / ((q : ℝ) + 1) * (q : ℝ) = (q : ℝ) / ((q : ℝ) + 1) := by ring
      rwa [hexp] at h1
    have hxdiv : x / (J : ℝ) ^ q ≤ x ^ ((1 : ℝ) / ((q : ℝ) + 1)) := by
      have hdiv_le : x / (J : ℝ) ^ q ≤ x / x ^ ((q : ℝ) / ((q : ℝ) + 1)) :=
        div_le_div_of_nonneg_left (by linarith) (Real.rpow_pos_of_pos (by linarith) _) hJpow
      have heq : x / x ^ ((q : ℝ) / ((q : ℝ) + 1)) = x ^ ((1 : ℝ) / ((q : ℝ) + 1)) := by
        conv_lhs => arg 1; rw [← Real.rpow_one x]
        rw [← Real.rpow_sub (by linarith : (0 : ℝ) < x)]
        congr 1
        have hqp1 : (q : ℝ) + 1 ≠ 0 := by positivity
        field_simp
        ring
      linarith
    have hBnn : 0 ≤ x / (B : ℝ) ^ q := by positivity
    linarith
  linarith

private lemma sin_pow_tsum_nonneg (q : ℕ) (hq : 2 ≤ q) (x : ℝ) (hx : 0 < x) :
    0 ≤ ∑' j : ℕ, Real.sin (x / ((j + (280 * q) ^ (q + 1) : ℕ) : ℝ) ^ q) := by
  let A : ℕ := (280 * q) ^ (q + 1)
  have hA1 : 1 ≤ A := Nat.one_le_pow _ _ (by omega)
  by_cases hxle : x ≤ Real.pi * (A : ℝ) ^ q
  · apply tsum_nonneg
    intro j
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · positivity
    · have hAj : (A : ℝ) ^ q ≤ ((j + A : ℕ) : ℝ) ^ q :=
        pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.le_add_left A j) q
      calc
        x / ((j + A : ℕ) : ℝ) ^ q ≤ x / (A : ℝ) ^ q :=
          div_le_div_of_nonneg_left hx.le (by positivity) hAj
        _ ≤ Real.pi := (div_le_iff₀ (by positivity)).mpr hxle
  · have hxle : Real.pi * (A : ℝ) ^ q < x := lt_of_not_ge hxle
    have hsum := summable_sin_div_pow q A hq hA1 x
    apply ge_of_tendsto hsum.hasSum.tendsto_sum_nat
    -- Need N large enough that B = A + N satisfies x / B^q <= pi / 4 and J < B
    let J : ℕ := max A (Nat.ceil (x ^ ((1 : ℝ) / ((q : ℝ) + 1))))
    let N₀ : ℕ := J + Nat.ceil (4 * x / Real.pi) + 2
    filter_upwards [Filter.eventually_ge_atTop N₀] with N hN
    let B : ℕ := A + N
    have hAB : A < B := by omega
    have hJB : J ≤ B := by omega
    have hB_ge : 4 * x / Real.pi ≤ (B : ℝ) := by
      have h1 : Nat.ceil (4 * x / Real.pi) ≤ B := by omega
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
    have hB_pow : x / (B : ℝ) ^ q ≤ Real.pi / 4 := by
      have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast (by omega : 1 ≤ B)
      have hBq : (B : ℝ) ≤ (B : ℝ) ^ q := by
        simpa using pow_le_pow_right₀ hB1 (by omega : 1 ≤ q)
      have hBpos : (0 : ℝ) < (B : ℝ) := by linarith
      rw [div_le_iff₀ (pow_pos hBpos q)]
      have hmul : 4 * x ≤ (B : ℝ) * Real.pi := (div_le_iff₀ Real.pi_pos).mp hB_ge
      nlinarith [Real.pi_pos]
    have hsum_eq : ∑ j ∈ Finset.range N, Real.sin (x / ((j + A : ℕ) : ℝ) ^ q) =
        ∑ m ∈ Finset.Ico A B, Real.sin (x / (m : ℝ) ^ q) := by
      have hbij : Finset.Ico A B = (Finset.range N).image (fun j => j + A) := by
        ext m
        simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
        constructor
        · intro ⟨h1, h2⟩; exact ⟨m - A, by omega, by omega⟩
        · rintro ⟨j, hj, rfl⟩; omega
      rw [hbij, Finset.sum_image (fun a _ b _ h => by omega)]
    rw [hsum_eq]
    have hx1 : (1 : ℝ) ≤ x := by
      have hAq : (1 : ℝ) ≤ (A : ℝ) ^ q := by exact_mod_cast Nat.one_le_pow q A hA1
      nlinarith [Real.pi_gt_three]
    have hlow := integral_sin_div_pow_lower q A B hq hA1 x hxle hB_pow hAB
    have herr := sum_sub_integral_sin_div_pow_le q A B hq hA1 x hx1 hJB
    have hmain : 7 * x ^ ((1 : ℝ) / ((q : ℝ) + 1)) ≤ x ^ ((1 : ℝ) / (q : ℝ)) / (40 * (q : ℝ)) := by
      have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
      have hqp1 : (0 : ℝ) < (q : ℝ) + 1 := by positivity
      rw [le_div_iff₀ (by positivity)]
      have hA_val : (A : ℝ) = (280 * (q : ℝ)) ^ (q + 1) := by
        dsimp [A]; push_cast; rfl
      have hAq_lt : ((280 * (q : ℝ)) ^ (q + 1)) ^ q < x := by
        have h1 : (A : ℝ) ^ q ≤ Real.pi * (A : ℝ) ^ q := by
          have : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
          nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) A) q]
        rw [← hA_val]; linarith
      have hx_lb : (280 * (q : ℝ)) ^ ((q : ℝ) * ((q : ℝ) + 1)) ≤ x := by
        have heq : ((280 * (q : ℝ)) ^ (q + 1)) ^ q =
            (280 * (q : ℝ)) ^ ((q : ℝ) * ((q : ℝ) + 1)) := by
          rw [← pow_mul, ← Real.rpow_natCast]
          congr 1; push_cast; ring
        linarith
      have hgap : (280 * (q : ℝ)) ≤ x ^ ((1 : ℝ) / ((q : ℝ) * ((q : ℝ) + 1))) := by
        have h1 := Real.rpow_le_rpow (by positivity) hx_lb (by positivity : (0 : ℝ) ≤ 1 / ((q : ℝ) * ((q : ℝ) + 1)))
        rw [← Real.rpow_mul (by positivity),
            mul_one_div_cancel (by positivity : (q : ℝ) * ((q : ℝ) + 1) ≠ 0),
            Real.rpow_one] at h1
        exact h1
      have hexp : (1 : ℝ) / ((q : ℝ) + 1) + 1 / ((q : ℝ) * ((q : ℝ) + 1)) = 1 / (q : ℝ) := by
        field_simp
      calc
        7 * x ^ ((1 : ℝ) / ((q : ℝ) + 1)) * (40 * (q : ℝ))
            = (280 * (q : ℝ)) * x ^ ((1 : ℝ) / ((q : ℝ) + 1)) := by ring
        _ ≤ x ^ ((1 : ℝ) / ((q : ℝ) * ((q : ℝ) + 1))) * x ^ ((1 : ℝ) / ((q : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right hgap (by positivity)
        _ = x ^ ((1 : ℝ) / (q : ℝ)) := by
          rw [mul_comm, ← Real.rpow_add hx, hexp]
    have habs := (abs_le.mp herr).1
    linarith

/-! ### Part 2: Non-negative integer cosine polynomial (Belov-Konyagin Theorem 2.2) -/

private def bkWeight (q A M k : ℕ) : ℕ :=
  ((Finset.Icc A (A * M)).filter (fun m => k * m ^ q ≤ M * A ^ q)).card

private lemma bkWeight_pos (q A M k : ℕ) (_hq : 2 ≤ q) (_hA : 1 ≤ A) (hM : 1 ≤ M)
    (_hk1 : 1 ≤ k) (hkM : k ≤ M) : 1 ≤ bkWeight q A M k := by
  unfold bkWeight
  refine Finset.card_pos.mpr ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, ?_⟩, ?_⟩⟩
  · exact Nat.le_mul_of_pos_right A hM
  · exact Nat.mul_le_mul_right (A ^ q) hkM

private lemma tsum_inv_pow_tail_le (q m₀ : ℕ) (hq : 2 ≤ q) (hm₀ : 2 ≤ m₀) :
    ∑' r : ℕ, (1 : ℝ) / ((r + m₀ : ℕ) : ℝ) ^ q ≤ (1 : ℝ) / ((m₀ - 1 : ℕ) : ℝ) ^ (q - 1) := by
  have hsum : Summable (fun r : ℕ => (1 : ℝ) / ((r + m₀ : ℕ) : ℝ) ^ q) := by
    simpa [one_div, inv_pow] using summable_inv_shift_pow q m₀ hq (by omega)
  apply le_of_tendsto hsum.hasSum.tendsto_sum_nat
  filter_upwards with N
  have hstep : ∀ r : ℕ, (1 : ℝ) / ((r + m₀ : ℕ) : ℝ) ^ q ≤
      (1 : ℝ) / ((r + (m₀ - 1) : ℕ) : ℝ) ^ (q - 1) - (1 : ℝ) / ((r + m₀ : ℕ) : ℝ) ^ (q - 1) := by
    intro r
    have hrm1 : 1 ≤ r + (m₀ - 1) := by omega
    have hrm_eq : r + m₀ = (r + (m₀ - 1)) + 1 := by omega
    set a : ℝ := ((r + (m₀ - 1) : ℕ) : ℝ)
    have ha1 : (1 : ℝ) ≤ a := by dsimp [a]; exact_mod_cast hrm1
    have hapos : 0 < a := by linarith
    have hb_eq : ((r + m₀ : ℕ) : ℝ) = a + 1 := by
      dsimp [a]; rw [hrm_eq]; push_cast; ring
    rw [hb_eq]
    have hdiff_ge : a ^ (q - 2) ≤ (a + 1) ^ (q - 1) - a ^ (q - 1) := by
      have hq1 : q - 1 = (q - 2) + 1 := by omega
      rw [hq1]
      have hgeom : (a + 1) ^ ((q - 2) + 1) - a ^ ((q - 2) + 1) =
          ∑ i ∈ Finset.range ((q - 2) + 1), (a + 1) ^ i * a ^ ((q - 2) - i) := by
        have := geom_sum₂_mul (a + 1) a ((q - 2) + 1)
        have hsub : a + 1 - a = 1 := by ring
        rw [hsub, mul_one] at this
        have hidx : ∀ i ∈ Finset.range ((q - 2) + 1),
            (a + 1) ^ i * a ^ ((q - 2) + 1 - 1 - i) = (a + 1) ^ i * a ^ ((q - 2) - i) := by
          intro i _; rfl
        rw [← this]
        exact Finset.sum_congr rfl hidx
      rw [hgeom]
      have h0mem : 0 ∈ Finset.range ((q - 2) + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
      have hge := Finset.single_le_sum (f := fun i => (a + 1) ^ i * a ^ ((q - 2) - i))
        (fun i _ => by positivity) h0mem
      simpa using hge
    have hmul : (1 : ℝ) / (a + 1) ^ q ≤ (1 : ℝ) / (a * (a + 1) ^ (q - 1)) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      have hqeq : q = (q - 1) + 1 := by omega
      conv_rhs => rw [hqeq, pow_succ]
      have : a * (a + 1) ^ (q - 1) ≤ (a + 1) ^ (q - 1) * (a + 1) := by
        nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ a + 1) (q - 1)]
      exact this
    have hdiff2 : (1 : ℝ) / (a * (a + 1) ^ (q - 1)) ≤ 1 / a ^ (q - 1) - 1 / (a + 1) ^ (q - 1) := by
      have ha_pow : 0 < a ^ (q - 1) := pow_pos hapos _
      have hb_pow : 0 < (a + 1) ^ (q - 1) := pow_pos (by linarith) _
      rw [div_sub_div _ _ ha_pow.ne' hb_pow.ne', one_mul, mul_one,
          div_le_div_iff₀ (by positivity) (by positivity)]
      have hqeq : q - 1 = (q - 2) + 1 := by omega
      have hkey : a ^ (q - 1) = a * a ^ (q - 2) := by
        conv_lhs => rw [hqeq, pow_succ, mul_comm]
      calc
        (1 : ℝ) * (a ^ (q - 1) * (a + 1) ^ (q - 1))
            = (a * a ^ (q - 2)) * (a + 1) ^ (q - 1) := by rw [one_mul, hkey]
        _ ≤ (a * ((a + 1) ^ (q - 1) - a ^ (q - 1))) * (a + 1) ^ (q - 1) := by
            gcongr
        _ = ((a + 1) ^ (q - 1) - a ^ (q - 1)) * (a * (a + 1) ^ (q - 1)) := by ring
    linarith
  have hsum_le : ∑ r ∈ Finset.range N, (1 : ℝ) / ((r + m₀ : ℕ) : ℝ) ^ q ≤
      ∑ r ∈ Finset.range N,
        ((1 : ℝ) / ((r + (m₀ - 1) : ℕ) : ℝ) ^ (q - 1) - (1 : ℝ) / ((r + m₀ : ℕ) : ℝ) ^ (q - 1)) :=
    Finset.sum_le_sum fun r _ => hstep r
  have htele : ∑ r ∈ Finset.range N,
      ((1 : ℝ) / ((r + (m₀ - 1) : ℕ) : ℝ) ^ (q - 1) - (1 : ℝ) / ((r + m₀ : ℕ) : ℝ) ^ (q - 1)) =
      (1 : ℝ) / ((m₀ - 1 : ℕ) : ℝ) ^ (q - 1) - (1 : ℝ) / ((N + (m₀ - 1) : ℕ) : ℝ) ^ (q - 1) := by
    have hsub := Finset.sum_range_sub' (f := fun r : ℕ => (1 : ℝ) / ((r + (m₀ - 1) : ℕ) : ℝ) ^ (q - 1)) N
    have heq : ∀ r : ℕ, r + 1 + (m₀ - 1) = r + m₀ := fun r => by omega
    simp_rw [heq] at hsub
    simpa using hsub
  have hnn : (0 : ℝ) ≤ (1 : ℝ) / ((N + (m₀ - 1) : ℕ) : ℝ) ^ (q - 1) := by positivity
  linarith

private lemma cosine_poly_nonneg (q M : ℕ) (hq : 2 ≤ q) (hM : 1 ≤ M) (θ : ℝ) :
    let A := (280 * q) ^ (q + 1)
    0 ≤ 5 * (A : ℝ) * (M : ℝ) ^ ((1 : ℝ) / (q : ℝ)) +
      ∑ k ∈ Finset.Icc 1 M, (bkWeight q A M k : ℝ) * Real.cos ((k : ℝ) * θ) := by
  intro A
  have hA1 : 1 ≤ A := Nat.one_le_pow _ _ (by omega)
  have hA2 : 2 ≤ A := by
    have hbase : 2 ≤ 280 * q := by omega
    exact le_trans hbase (Nat.le_self_pow (by omega) _)
  -- Reduce θ to [0, pi] by 2*pi periodicity and evenness of cos
  have hreduce : ∃ φ : ℝ, 0 ≤ φ ∧ φ ≤ Real.pi ∧ ∀ k : ℕ, Real.cos ((k : ℝ) * θ) = Real.cos ((k : ℝ) * φ) := by
    let t : ℝ := θ - (Int.floor (θ / (2 * Real.pi)) : ℤ) * (2 * Real.pi)
    have ht0 : 0 ≤ t := by
      have := Int.floor_le (θ / (2 * Real.pi))
      have hmul := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mp this
      dsimp [t]; linarith
    have ht2pi : t < 2 * Real.pi := by
      have := Int.lt_floor_add_one (θ / (2 * Real.pi))
      have hmul := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mp this
      dsimp [t]; linarith
    have hcos_t : ∀ k : ℕ, Real.cos ((k : ℝ) * θ) = Real.cos ((k : ℝ) * t) := by
      intro k
      have heq : (k : ℝ) * θ = (k : ℝ) * t + ((k : ℤ) * Int.floor (θ / (2 * Real.pi)) : ℤ) * (2 * Real.pi) := by
        dsimp [t]; push_cast; ring
      rw [heq, Real.cos_add_int_mul_two_pi]
    by_cases hle : t ≤ Real.pi
    · exact ⟨t, ht0, hle, hcos_t⟩
    · refine ⟨2 * Real.pi - t, by linarith, by linarith, fun k => ?_⟩
      rw [hcos_t k]
      have heq : (k : ℝ) * (2 * Real.pi - t) = -((k : ℝ) * t) + (k : ℤ) * (2 * Real.pi) := by
        push_cast; ring
      rw [heq, Real.cos_add_int_mul_two_pi, Real.cos_neg]
  obtain ⟨φ, hφ0, hφpi, hφeq⟩ := hreduce
  simp_rw [hφeq]
  rcases eq_or_lt_of_le hφ0 with rfl | hφpos
  · simp only [mul_zero, Real.cos_zero, mul_one]
    positivity
  -- φ ∈ (0, pi]
  have hsin_pos : 0 < Real.sin (φ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hjordan : (2 / Real.pi) * (φ / 2) ≤ Real.sin (φ / 2) :=
    Real.mul_le_sin (by linarith) (by linarith)
  have hφ_le_sin : φ / 2 ≤ 2 * Real.sin (φ / 2) := by
    have hpi_lt4 : Real.pi < 4 := by linarith [Real.pi_lt_four]
    have h1 : φ / 2 ≤ (Real.pi / 2) * Real.sin (φ / 2) := by
      have hmul : (φ / 2) * (2 / Real.pi) ≤ Real.sin (φ / 2) := by linarith [hjordan]
      have hdiv := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 / Real.pi)).mpr hmul
      have heq : Real.sin (φ / 2) / (2 / Real.pi) = (Real.pi / 2) * Real.sin (φ / 2) := by
        rw [div_div_eq_mul_div]; ring
      linarith
    nlinarith
  -- Double sum swap: ∑ k ∈ Icc 1 M, w_k cos(k φ) = ∑ m ∈ Icc A K_M, ∑ k ∈ Icc 1 (M * A^q / m^q), cos(k φ)
  let K_M : ℕ := Nat.floor ((A : ℝ) * (M : ℝ) ^ ((1 : ℝ) / (q : ℝ)))
  have hAK_M : A ≤ K_M := by
    rw [Nat.le_floor_iff (by positivity)]
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hMr : (1 : ℝ) ≤ (M : ℝ) ^ ((1 : ℝ) / (q : ℝ)) := Real.one_le_rpow hM1 (by positivity)
    nlinarith [Nat.cast_nonneg (α := ℝ) A]
  have hKM_le_AM : K_M ≤ A * M := by
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hq1 : ((1 : ℝ) / (q : ℝ)) ≤ 1 := by
      have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
      exact (div_le_one (by positivity)).mpr this
    have hMr : (M : ℝ) ^ ((1 : ℝ) / (q : ℝ)) ≤ (M : ℝ) := by
      calc
        (M : ℝ) ^ ((1 : ℝ) / (q : ℝ)) ≤ (M : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM1 hq1
        _ = (M : ℝ) := Real.rpow_one _
    have h1 : (K_M : ℝ) ≤ (A : ℝ) * (M : ℝ) :=
      le_trans (Nat.floor_le (by positivity)) (mul_le_mul_of_nonneg_left hMr (Nat.cast_nonneg A))
    exact_mod_cast h1
  have hmq_iff : ∀ m : ℕ, A ≤ m → (m ^ q ≤ M * A ^ q ↔ m ≤ K_M) := by
    intro m hm
    have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hApos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr hA1
    constructor
    · intro hle
      rw [Nat.le_floor_iff (by positivity)]
      have hreal : (m : ℝ) ^ q ≤ (M : ℝ) * (A : ℝ) ^ q := by exact_mod_cast hle
      have hrpow := Real.rpow_le_rpow (by positivity) hreal (by positivity : (0 : ℝ) ≤ 1 / (q : ℝ))
      rw [← Real.rpow_natCast (m : ℝ), ← Real.rpow_mul (Nat.cast_nonneg m),
          mul_one_div_cancel hqpos.ne', Real.rpow_one,
          Real.mul_rpow hMpos.le (by positivity),
          ← Real.rpow_natCast (A : ℝ), ← Real.rpow_mul hApos.le,
          mul_one_div_cancel hqpos.ne', Real.rpow_one, mul_comm] at hrpow
      exact hrpow
    · intro hle
      have hreal : (m : ℝ) ≤ (A : ℝ) * (M : ℝ) ^ ((1 : ℝ) / (q : ℝ)) :=
        le_trans (by exact_mod_cast hle) (Nat.floor_le (by positivity))
      have hpow : (m : ℝ) ^ q ≤ ((A : ℝ) * (M : ℝ) ^ ((1 : ℝ) / (q : ℝ))) ^ q :=
        pow_le_pow_left₀ (Nat.cast_nonneg m) hreal q
      rw [mul_pow, ← Real.rpow_natCast ((M : ℝ) ^ _), ← Real.rpow_mul hMpos.le,
          one_div_mul_cancel hqpos.ne', Real.rpow_one, mul_comm] at hpow
      exact_mod_cast hpow
  have hswap : ∑ k ∈ Finset.Icc 1 M, (bkWeight q A M k : ℝ) * Real.cos ((k : ℝ) * φ) =
      ∑ m ∈ Finset.Icc A K_M, ∑ k ∈ Finset.Icc 1 (M * A ^ q / m ^ q), Real.cos ((k : ℝ) * φ) := by
    have h1 : ∀ k ∈ Finset.Icc 1 M,
        (bkWeight q A M k : ℝ) * Real.cos ((k : ℝ) * φ) =
          ∑ m ∈ Finset.Icc A K_M, if k * m ^ q ≤ M * A ^ q then Real.cos ((k : ℝ) * φ) else 0 := by
      intro k hk
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      congr 2
      unfold bkWeight
      congr 1
      ext m
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hAm, _⟩, hkm⟩
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hmq : m ^ q ≤ M * A ^ q := le_trans (Nat.le_mul_of_pos_left _ hk1) hkm
        exact ⟨⟨hAm, (hmq_iff m hAm).mp hmq⟩, hkm⟩
      · rintro ⟨⟨hAm, hmK⟩, hkm⟩
        exact ⟨⟨hAm, hmK.trans hKM_le_AM⟩, hkm⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hAm : A ≤ m := (Finset.mem_Icc.mp hm).1
    have hmq_pos : 0 < m ^ q := pow_pos (lt_of_lt_of_le hA1 hAm) q
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hk1, _⟩, hkm⟩
      exact ⟨hk1, (Nat.le_div_iff_mul_le hmq_pos).mpr hkm⟩
    · rintro ⟨hk1, hkdiv⟩
      have hkm : k * m ^ q ≤ M * A ^ q := (Nat.le_div_iff_mul_le hmq_pos).mp hkdiv
      have hAqm : A ^ q ≤ m ^ q := Nat.pow_le_pow_left hAm q
      have hkM : k ≤ M := by
        have h1 : k * A ^ q ≤ M * A ^ q := le_trans (Nat.mul_le_mul_left k hAqm) hkm
        exact Nat.le_of_mul_le_mul_right h1 (pow_pos hA1 q)
      exact ⟨⟨hk1, hkM⟩, hkm⟩
  -- Multiply by 2 * sin(φ / 2) > 0 and compare with admissible tsum
  suffices hmul : 0 ≤ 2 * Real.sin (φ / 2) *
      (5 * (A : ℝ) * (M : ℝ) ^ ((1 : ℝ) / (q : ℝ)) +
        ∑ k ∈ Finset.Icc 1 M, (bkWeight q A M k : ℝ) * Real.cos ((k : ℝ) * φ)) by
    exact nonneg_of_mul_nonneg_right hmul (by positivity)
  rw [hswap, mul_add, Finset.mul_sum]
  simp_rw [dirichlet_cos_sum]
  -- Invoke Part 1 at x = M * A^q * φ > 0
  let x : ℝ := (M : ℝ) * (A : ℝ) ^ q * φ
  have hxpos : 0 < x := by positivity
  have hadm := sin_pow_tsum_nonneg q hq x hxpos
  have hsum := summable_sin_div_pow q A hq hA1 x
  let L : ℕ := K_M - A + 1
  rw [← hsum.sum_add_tsum_nat_add L] at hadm
  -- Head comparison: sum over j ∈ range L corresponds to m ∈ Icc A K_M
  have hhead_eq : ∑ j ∈ Finset.range L, Real.sin (x / ((j + A : ℕ) : ℝ) ^ q) =
      ∑ m ∈ Finset.Icc A K_M, Real.sin (x / (m : ℝ) ^ q) := by
    have hbij : Finset.Icc A K_M = (Finset.range L).image (fun j => j + A) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨m - A, by omega, by omega⟩
      · rintro ⟨j, hj, rfl⟩; omega
    rw [hbij, Finset.sum_image (fun a _ b _ h => by omega)]
  rw [hhead_eq] at hadm
  have hhead_err : ∑ m ∈ Finset.Icc A K_M,
      (Real.sin (x / (m : ℝ) ^ q) -
        (Real.sin (((M * A ^ q / m ^ q : ℕ) + (1 / 2 : ℝ)) * φ) - Real.sin (φ / 2))) ≤
      3 * (A : ℝ) * (M : ℝ) ^ ((1 : ℝ) / (q : ℝ)) * Real.sin (φ / 2) := by
    have hterm : ∀ m ∈ Finset.Icc A K_M,
        Real.sin (x / (m : ℝ) ^ q) -
          (Real.sin (((M * A ^ q / m ^ q : ℕ) + (1 / 2 : ℝ)) * φ) - Real.sin (φ / 2)) ≤
          3 * Real.sin (φ / 2) := by
      intro m hm
      have hAm : A ≤ m := (Finset.mem_Icc.mp hm).1
      have hmq_pos : 0 < m ^ q := pow_pos (lt_of_lt_of_le hA1 hAm) q
      have hmq_rpos : (0 : ℝ) < (m : ℝ) ^ q := by exact_mod_cast hmq_pos
      have hdiv_le : ((M * A ^ q / m ^ q : ℕ) : ℝ) ≤ (M : ℝ) * (A : ℝ) ^ q / (m : ℝ) ^ q := by
        rw [le_div_iff₀ hmq_rpos]
        exact_mod_cast Nat.div_mul_le_self (M * A ^ q) (m ^ q)
      have hdiv_lt : (M : ℝ) * (A : ℝ) ^ q / (m : ℝ) ^ q < ((M * A ^ q / m ^ q : ℕ) : ℝ) + 1 := by
        rw [div_lt_iff₀ hmq_rpos]
        have hlt : M * A ^ q < (M * A ^ q / m ^ q + 1) * m ^ q := by
          have := Nat.div_add_mod (M * A ^ q) (m ^ q)
          have := Nat.mod_lt (M * A ^ q) hmq_pos
          nlinarith
        exact_mod_cast hlt
      have hdiff_abs : |x / (m : ℝ) ^ q - (((M * A ^ q / m ^ q : ℕ) : ℝ) + 1 / 2) * φ| ≤ φ / 2 := by
        have heq : x / (m : ℝ) ^ q - (((M * A ^ q / m ^ q : ℕ) : ℝ) + 1 / 2) * φ =
            ((M : ℝ) * (A : ℝ) ^ q / (m : ℝ) ^ q - ((M * A ^ q / m ^ q : ℕ) : ℝ) - 1 / 2) * φ := by
          dsimp [x]; ring
        rw [heq, abs_mul, abs_of_pos hφpos]
        have habs : |(M : ℝ) * (A : ℝ) ^ q / (m : ℝ) ^ q - ((M * A ^ q / m ^ q : ℕ) : ℝ) - 1 / 2| ≤ 1 / 2 := by
          rw [abs_le]; constructor <;> linarith
        nlinarith
      have hsin_diff : |Real.sin (x / (m : ℝ) ^ q) -
          Real.sin ((((M * A ^ q / m ^ q : ℕ) : ℝ) + 1 / 2) * φ)| ≤ φ / 2 :=
        le_trans (abs_sin_sub_sin_le _ _) hdiff_abs
      have hsin_le := (abs_le.mp hsin_diff).2
      linarith
    have h1 := Finset.sum_le_sum hterm
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at h1
    have hcard : ((K_M + 1 - A : ℕ) : ℝ) ≤ (A : ℝ) * (M : ℝ) ^ ((1 : ℝ) / (q : ℝ)) := by
      have hK_le : (K_M : ℝ) ≤ (A : ℝ) * (M : ℝ) ^ ((1 : ℝ) / (q : ℝ)) :=
        Nat.floor_le (by positivity)
      have hsub_le : ((K_M + 1 - A : ℕ) : ℝ) ≤ (K_M : ℝ) := by
        exact_mod_cast (by omega : K_M + 1 - A ≤ K_M)
      linarith
    have h2 : ((K_M + 1 - A : ℕ) : ℝ) * (3 * Real.sin (φ / 2)) ≤
        3 * (A : ℝ) * (M : ℝ) ^ ((1 : ℝ) / (q : ℝ)) * Real.sin (φ / 2) := by
      nlinarith
    linarith
  -- Tail upper bound: <= 6 * A * M^(1/q) * sin(φ / 2)
  have htail_le : ∑' r : ℕ, Real.sin (x / ((r + L + A : ℕ) : ℝ) ^ q) ≤
      6 * (A : ℝ) * (M : ℝ) ^ ((1 : ℝ) / (q : ℝ)) * Real.sin (φ / 2) := by
    let m₀ : ℕ := L + A
    have hm₀_eq : m₀ = K_M + 1 := by dsimp [m₀, L]; omega
    have hsum_tail : Summable (fun r : ℕ => Real.sin (x / ((r + L + A : ℕ) : ℝ) ^ q)) :=
      hsum.comp_injective (fun a b h => by omega)
    rw [hsum_tail.tsum_eq_zero_add]
    -- r = 0 term: m = K_M + 1 > A * M^(1/q), so m^q > M * A^q, hence sin(x/m^q) <= φ <= 4 sin(φ/2) <= 2 A M^(1/q) sin(φ/2)
    have hM1_r : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hMr_ge1 : (1 : ℝ) ≤ (M : ℝ) ^ ((1 : ℝ) / (q : ℝ)) := Real.one_le_rpow hM1_r (by positivity)
    have hm₀_gt : (A : ℝ) * (M : ℝ) ^ ((1 : ℝ) / (q : ℝ)) < (m₀ : ℝ) := by
      rw [hm₀_eq]; push_cast; exact Nat.lt_floor_add_one _
    have hm₀_pow : (M : ℝ) * (A : ℝ) ^ q ≤ (m₀ : ℝ) ^ q := by
      have h1 := pow_le_pow_left₀ (by positivity) hm₀_gt.le q
      have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
      have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
      rw [mul_pow, ← Real.rpow_natCast ((M : ℝ) ^ _), ← Real.rpow_mul hMpos.le,
          one_div_mul_cancel hqpos.ne', Real.rpow_one, mul_comm] at h1
      exact h1
    have hr0_le : Real.sin (x / ((0 + L + A : ℕ) : ℝ) ^ q) ≤
        2 * (A : ℝ) * (M : ℝ) ^ ((1 : ℝ) / (q : ℝ)) * Real.sin (φ / 2) := by
      have h0eq : (0 + L + A : ℕ) = m₀ := by dsimp [m₀]; omega
      rw [h0eq]
      have h1 : Real.sin (x / (m₀ : ℝ) ^ q) ≤ x / (m₀ : ℝ) ^ q :=
        (le_abs_self _).trans (Real.abs_sin_le_abs.trans_eq (abs_of_nonneg (by positivity)))
      have h2 : x / (m₀ : ℝ) ^ q ≤ φ := by
        dsimp [x]
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      have hA_r : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA2
      have h3 : φ ≤ 2 * (A : ℝ) * (M : ℝ) ^ ((1 : ℝ) / (q : ℝ)) * Real.sin (φ / 2) := by
        have h4 : 4 * Real.sin (φ / 2) ≤ 2 * (A : ℝ) * (M : ℝ) ^ ((1 : ℝ) / (q : ℝ)) * Real.sin (φ / 2) := by
          have : (4 : ℝ) ≤ 2 * (A : ℝ) * (M : ℝ) ^ ((1 : ℝ) / (q : ℝ)) := by nlinarith
          nlinarith
        linarith
      linarith
    -- r >= 1 tail: starts at m₁ = m₀ + 1 = K_M + 2, so m₁ - 1 = m₀ > A * M^(1/q)
    let m₁ : ℕ := m₀ + 1
    have hm₁_ge2 : 2 ≤ m₁ := by omega
    have hsum_tail1 : Summable (fun r : ℕ => Real.sin (x / ((r + 1 + L + A : ℕ) : ℝ) ^ q)) :=
      hsum_tail.comp_injective (fun a b h => by omega)
    have hsum_inv1 : Summable (fun r : ℕ => x * ((1 : ℝ) / ((r + m₁ : ℕ) : ℝ) ^ q)) := by
      have := (summable_inv_shift_pow q m₁ hq (by omega)).mul_left x
      simpa [one_div, inv_pow] using this
    have htail1 : ∑' r : ℕ, Real.sin (x / ((r + 1 + L + A : ℕ) : ℝ) ^ q) ≤
        4 * (A : ℝ) * (M : ℝ) ^ ((1 : ℝ) / (q : ℝ)) * Real.sin (φ / 2) := by
      have hle1 : ∑' r : ℕ, Real.sin (x / ((r + 1 + L + A : ℕ) : ℝ) ^ q) ≤
          ∑' r : ℕ, x * ((1 : ℝ) / ((r + m₁ : ℕ) : ℝ) ^ q) := by
        refine Summable.tsum_le_tsum (fun r => ?_) hsum_tail1 hsum_inv1
        have hreq : r + 1 + L + A = r + m₁ := by dsimp [m₁, m₀]; omega
        rw [hreq]
        calc
          Real.sin (x / ((r + m₁ : ℕ) : ℝ) ^ q) ≤ |Real.sin (x / ((r + m₁ : ℕ) : ℝ) ^ q)| :=
            le_abs_self _
          _ ≤ |x / ((r + m₁ : ℕ) : ℝ) ^ q| := Real.abs_sin_le_abs
          _ = x * (1 / ((r + m₁ : ℕ) : ℝ) ^ q) := by
            rw [abs_of_nonneg (by positivity)]; ring
      rw [tsum_mul_left] at hle1
      have hinv := tsum_inv_pow_tail_le q m₁ hq hm₁_ge2
      have hm1_sub : m₁ - 1 = m₀ := rfl
      rw [hm1_sub] at hinv
      have hpow_m0 : ((A : ℝ) * (M : ℝ) ^ ((1 : ℝ) / (q : ℝ))) ^ (q - 1) ≤ (m₀ : ℝ) ^ (q - 1) :=
        pow_le_pow_left₀ (by positivity) hm₀_gt.le (q - 1)
      have hdiv_le : (1 : ℝ) / (m₀ : ℝ) ^ (q - 1) ≤
          1 / ((A : ℝ) * (M : ℝ) ^ ((1 : ℝ) / (q : ℝ))) ^ (q - 1) :=
        one_div_le_one_div_of_le (by positivity) hpow_m0
      have hratio : x * (1 / ((A : ℝ) * (M : ℝ) ^ ((1 : ℝ) / (q : ℝ))) ^ (q - 1)) =
          (A : ℝ) * (M : ℝ) ^ ((1 : ℝ) / (q : ℝ)) * φ := by
        have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
        have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
        have hApos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr hA1
        have hqeq : (q : ℕ) = (q - 1) + 1 := by omega
        have hbase : ((A : ℝ) * (M : ℝ) ^ ((1 : ℝ) / (q : ℝ))) ^ (q - 1) *
            ((A : ℝ) * (M : ℝ) ^ ((1 : ℝ) / (q : ℝ))) = (M : ℝ) * (A : ℝ) ^ q := by
          rw [← pow_succ, ← hqeq, mul_pow, ← Real.rpow_natCast ((M : ℝ) ^ _),
              ← Real.rpow_mul hMpos.le, one_div_mul_cancel hqpos.ne', Real.rpow_one, mul_comm]
        have hne : ((A : ℝ) * (M : ℝ) ^ ((1 : ℝ) / (q : ℝ))) ^ (q - 1) ≠ 0 := by positivity
        dsimp [x]
        rw [← hbase]
        field_simp
      have hstep1 : x * ∑' r : ℕ, (1 : ℝ) / ((r + m₁ : ℕ) : ℝ) ^ q ≤
          (A : ℝ) * (M : ℝ) ^ ((1 : ℝ) / (q : ℝ)) * φ := by
        calc
          x * ∑' r : ℕ, (1 : ℝ) / ((r + m₁ : ℕ) : ℝ) ^ q
              ≤ x * (1 / (m₀ : ℝ) ^ (q - 1)) := mul_le_mul_of_nonneg_left hinv hxpos.le
          _ ≤ x * (1 / ((A : ℝ) * (M : ℝ) ^ ((1 : ℝ) / (q : ℝ))) ^ (q - 1)) :=
            mul_le_mul_of_nonneg_left hdiv_le hxpos.le
          _ = (A : ℝ) * (M : ℝ) ^ ((1 : ℝ) / (q : ℝ)) * φ := hratio
      have hstep2 : (A : ℝ) * (M : ℝ) ^ ((1 : ℝ) / (q : ℝ)) * φ ≤
          4 * (A : ℝ) * (M : ℝ) ^ ((1 : ℝ) / (q : ℝ)) * Real.sin (φ / 2) := by
        have hpos : 0 ≤ (A : ℝ) * (M : ℝ) ^ ((1 : ℝ) / (q : ℝ)) := by positivity
        nlinarith
      linarith
    linarith
  rw [Finset.sum_sub_distrib] at hhead_err
  have h10 : 2 * Real.sin (φ / 2) * (5 * (A : ℝ) * (M : ℝ) ^ ((1 : ℝ) / (q : ℝ))) =
      10 * (A : ℝ) * (M : ℝ) ^ ((1 : ℝ) / (q : ℝ)) * Real.sin (φ / 2) := by ring
  have hnn_am : 0 ≤ (A : ℝ) * (M : ℝ) ^ ((1 : ℝ) / (q : ℝ)) * Real.sin (φ / 2) := by positivity
  linarith

/-! ### Part 3: Master reduction from non-negative cosine polynomial to supNorm -/

private lemma poisson_smoothing (M : ℕ) (w : ℕ → ℕ) (c₀ : ℝ)
    (hnonneg : ∀ θ : ℝ, 0 ≤ c₀ + ∑ k ∈ Finset.Icc 1 M, (w k : ℝ) * Real.cos ((k : ℝ) * θ))
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (φ : ℝ) :
    0 ≤ c₀ + ∑ k ∈ Finset.Icc 1 M, (w k : ℝ) * ρ ^ k * Real.cos ((k : ℝ) * φ) := by
  let T : ℝ → ℝ := fun θ => c₀ + ∑ k ∈ Finset.Icc 1 M, (w k : ℝ) * Real.cos ((k : ℝ) * θ)
  let P : ℝ → ℝ := fun t => (1 - ρ ^ 2) / ((1 - ρ * Real.cos t) ^ 2 + (ρ * Real.sin t) ^ 2)
  have hden_pos : ∀ t : ℝ, 0 < (1 - ρ * Real.cos t) ^ 2 + (ρ * Real.sin t) ^ 2 := by
    intro t
    have hcos : ρ * Real.cos t ≤ ρ := by
      have := Real.cos_le_one t; nlinarith
    have h1 : 0 < 1 - ρ * Real.cos t := by linarith
    positivity
  have hP_pos : ∀ t : ℝ, 0 ≤ P t := by
    intro t
    exact div_nonneg (by nlinarith) (hden_pos t).le
  have hP_repr : ∀ K : ℕ, ∀ t : ℝ,
      P t = 1 + 2 * ∑ m ∈ Finset.Icc 1 K, ρ ^ m * Real.cos ((m : ℝ) * t) +
        (2 * ((ρ : ℂ) * Complex.exp (Complex.I * (t : ℂ))) ^ (K + 1) /
          (1 - (ρ : ℂ) * Complex.exp (Complex.I * (t : ℂ)))).re := by
    intro K t
    set z : ℂ := (ρ : ℂ) * Complex.exp (Complex.I * (t : ℂ))
    have hz_norm : ‖z‖ = ρ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ0,
          show Complex.I * (t : ℂ) = (t : ℂ) * Complex.I by ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
    have h1z_ne : (1 : ℂ) - z ≠ 0 := by
      intro h0
      have : ‖z‖ = 1 := by
        have hz1 : z = 1 := sub_eq_zero.mp h0 |>.symm
        rw [hz1]; simp
      linarith
    have hgeom : (1 + z) / (1 - z) =
        1 + 2 * ∑ m ∈ Finset.Icc 1 K, z ^ m + 2 * z ^ (K + 1) / (1 - z) := by
      have hgs : (∑ m ∈ Finset.range (K + 1), z ^ m) * (1 - z) = 1 - z ^ (K + 1) := by
        have := geom_sum_mul z (K + 1)
        linear_combination -this
      have hsplit : ∑ m ∈ Finset.range (K + 1), z ^ m = 1 + ∑ m ∈ Finset.Icc 1 K, z ^ m := by
        rw [Finset.sum_range_succ']
        simp only [pow_zero]
        have hbij : Finset.Icc 1 K = (Finset.range K).image (fun m => m + 1) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
          constructor
          · intro ⟨h1, h2⟩; exact ⟨m - 1, by omega, by omega⟩
          · rintro ⟨m, hm, rfl⟩; omega
        rw [hbij, Finset.sum_image (fun a _ b _ h => by omega), add_comm]
      rw [hsplit] at hgs
      field_simp [h1z_ne]
      linear_combination -2 * hgs
    have hLHS : ((1 + z) / (1 - z)).re = P t := by
      have hre_z : z.re = ρ * Real.cos t := by
        dsimp [z]
        rw [show Complex.I * (t : ℂ) = (t : ℂ) * Complex.I by ring, Complex.exp_mul_I,
            ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        ring
      have him_z : z.im = ρ * Real.sin t := by
        dsimp [z]
        rw [show Complex.I * (t : ℂ) = (t : ℂ) * Complex.I by ring, Complex.exp_mul_I,
            ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        ring
      rw [Complex.div_re]
      have hns : Complex.normSq (1 - z) = (1 - ρ * Real.cos t) ^ 2 + (ρ * Real.sin t) ^ 2 := by
        rw [Complex.normSq_apply]
        simp [hre_z, him_z]
        ring
      have hnum : (1 + z).re * (1 - z).re + (1 + z).im * (1 - z).im = 1 - ρ ^ 2 := by
        simp [hre_z, him_z]
        have hsc := Real.sin_sq_add_cos_sq t
        nlinarith
      rw [← add_div, hnum, hns]
    have hpow_re : ∀ m : ℕ, (z ^ m).re = ρ ^ m * Real.cos ((m : ℝ) * t) := by
      intro m
      dsimp [z]
      rw [mul_pow, ← Complex.exp_nat_mul]
      have harg : (m : ℂ) * (Complex.I * (t : ℂ)) = (((m : ℝ) * t : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_pow]
      simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [← hLHS, hgeom]
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, sub_zero, Complex.re_sum, hpow_re]
  -- Integrate T(φ - t) * P(t) >= 0 over [0, 2*pi] and let K -> ∞
  have hT_cont : Continuous (fun t : ℝ => T (φ - t)) := by
    dsimp [T]; fun_prop
  have hP_cont : Continuous P := by
    dsimp [P]
    exact continuous_const.div (by fun_prop) (fun t => (hden_pos t).ne')
  have hInt_nn : 0 ≤ (1 / (2 * Real.pi)) * ∫ t in (0 : ℝ)..(2 * Real.pi), T (φ - t) * P t := by
    apply mul_nonneg (by positivity)
    exact intervalIntegral.integral_nonneg (by positivity) fun t _ =>
      mul_nonneg (hnonneg (φ - t)) (hP_pos t)
  -- For any K >= M, compute the exact main integral + remainder bound
  let B : ℝ := |c₀| + ∑ k ∈ Finset.Icc 1 M, (w k : ℝ)
  have hT_bound : ∀ t : ℝ, |T (φ - t)| ≤ B := by
    intro t
    dsimp [T, B]
    calc
      |c₀ + ∑ k ∈ Finset.Icc 1 M, (w k : ℝ) * Real.cos ((k : ℝ) * (φ - t))|
          ≤ |c₀| + |∑ k ∈ Finset.Icc 1 M, (w k : ℝ) * Real.cos ((k : ℝ) * (φ - t))| :=
        abs_add_le _ _
      _ ≤ |c₀| + ∑ k ∈ Finset.Icc 1 M, |(w k : ℝ) * Real.cos ((k : ℝ) * (φ - t))| := by
        gcongr; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ |c₀| + ∑ k ∈ Finset.Icc 1 M, (w k : ℝ) := by
        gcongr with k _
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_of_le_one_right (Nat.cast_nonneg _) (Real.abs_cos_le_one _)
  have happrox : ∀ K ≥ M,
      |(1 / (2 * Real.pi)) * (∫ t in (0 : ℝ)..(2 * Real.pi), T (φ - t) * P t) -
        (c₀ + ∑ k ∈ Finset.Icc 1 M, (w k : ℝ) * ρ ^ k * Real.cos ((k : ℝ) * φ))| ≤
        B * (2 * ρ ^ (K + 1) / (1 - ρ)) := by
    intro K hKM
    let R : ℝ → ℝ := fun t =>
      (2 * ((ρ : ℂ) * Complex.exp (Complex.I * (t : ℂ))) ^ (K + 1) /
        (1 - (ρ : ℂ) * Complex.exp (Complex.I * (t : ℂ)))).re
    let Q : ℝ → ℝ := fun t => 1 + 2 * ∑ m ∈ Finset.Icc 1 K, ρ ^ m * Real.cos ((m : ℝ) * t)
    have hPQ : ∀ t : ℝ, P t = Q t + R t := hP_repr K
    have hQ_cont : Continuous Q := by dsimp [Q]; fun_prop
    have hR_cont : Continuous R := by
      have hEq : R = fun t => P t - Q t := by ext t; linarith [hPQ t]
      rw [hEq]; exact hP_cont.sub hQ_cont
    have hmain_int : (1 / (2 * Real.pi)) * (∫ t in (0 : ℝ)..(2 * Real.pi), T (φ - t) * Q t) =
        c₀ + ∑ k ∈ Finset.Icc 1 M, (w k : ℝ) * ρ ^ k * Real.cos ((k : ℝ) * φ) := by
      -- Expand T(φ - t) * Q(t)
      have h1 : ∀ t : ℝ, T (φ - t) * Q t =
          c₀ * Q t + ∑ k ∈ Finset.Icc 1 M, (w k : ℝ) * (Real.cos ((k : ℝ) * (φ - t)) * Q t) := by
        intro t; dsimp [T]; rw [add_mul, Finset.sum_mul]
        congr 1; exact Finset.sum_congr rfl fun k _ => by ring
      simp_rw [h1]
      rw [intervalIntegral.integral_add ((hQ_cont.const_mul c₀).intervalIntegrable _ _)
        ((continuous_finsetSum _ fun k _ => by fun_prop).intervalIntegrable _ _)]
      rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_finsetSum fun k _ => (by fun_prop : Continuous _).intervalIntegrable _ _]
      -- ∫ Q = 2 * pi
      have hQ_int : (∫ t in (0 : ℝ)..(2 * Real.pi), Q t) = 2 * Real.pi := by
        dsimp [Q]
        rw [intervalIntegral.integral_add intervalIntegrable_const
          (((continuous_finsetSum _ fun m _ => by fun_prop).const_mul 2).intervalIntegrable _ _),
          intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_finsetSum fun m _ => (by fun_prop : Continuous _).intervalIntegrable _ _]
        have hzero : ∑ m ∈ Finset.Icc 1 K,
            ∫ t in (0 : ℝ)..(2 * Real.pi), ρ ^ m * Real.cos ((m : ℝ) * t) = 0 := by
          refine Finset.sum_eq_zero fun m hm => ?_
          rw [intervalIntegral.integral_const_mul, integral_cos_nat m (Finset.mem_Icc.mp hm).1, mul_zero]
        rw [hzero]; simp
      -- For each k ∈ Icc 1 M, ∫ cos(k(φ - t)) * Q(t) = 2 * pi * ρ^k * cos(k φ)
      have hterm_int : ∀ k ∈ Finset.Icc 1 M,
          (∫ t in (0 : ℝ)..(2 * Real.pi), (w k : ℝ) * (Real.cos ((k : ℝ) * (φ - t)) * Q t)) =
            (w k : ℝ) * (2 * Real.pi * ρ ^ k * Real.cos ((k : ℝ) * φ)) := by
        intro k hk
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hkK : k ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨hk1, (Finset.mem_Icc.mp hk).2.trans hKM⟩
        rw [intervalIntegral.integral_const_mul]
        congr 1
        have hexp : ∀ t : ℝ, Real.cos ((k : ℝ) * (φ - t)) * Q t =
            Real.cos ((k : ℝ) * φ) * Real.cos ((k : ℝ) * t) +
            Real.sin ((k : ℝ) * φ) * Real.sin ((k : ℝ) * t) +
            ∑ m ∈ Finset.Icc 1 K,
              (2 * ρ ^ m * Real.cos ((k : ℝ) * φ) * (Real.cos ((k : ℝ) * t) * Real.cos ((m : ℝ) * t)) +
               2 * ρ ^ m * Real.sin ((k : ℝ) * φ) * (Real.sin ((k : ℝ) * t) * Real.cos ((m : ℝ) * t))) := by
          intro t
          dsimp [Q]
          rw [mul_sub, Real.cos_sub, mul_add, mul_one, Finset.mul_sum, Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun m _ => by ring
        simp_rw [hexp]
        rw [intervalIntegral.integral_add
          (((by fun_prop : Continuous _).intervalIntegrable _ _).add
            ((by fun_prop : Continuous _).intervalIntegrable _ _))
          ((continuous_finsetSum _ fun m _ => by fun_prop).intervalIntegrable _ _),
          intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
            ((by fun_prop : Continuous _).intervalIntegrable _ _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          integral_cos_nat k hk1, integral_sin_nat k, mul_zero, mul_zero, add_zero, zero_add,
          intervalIntegral.integral_finsetSum fun m _ => (by fun_prop : Continuous _).intervalIntegrable _ _]
        have hsum_val : ∀ m ∈ Finset.Icc 1 K,
            (∫ t in (0 : ℝ)..(2 * Real.pi),
              (2 * ρ ^ m * Real.cos ((k : ℝ) * φ) * (Real.cos ((k : ℝ) * t) * Real.cos ((m : ℝ) * t)) +
               2 * ρ ^ m * Real.sin ((k : ℝ) * φ) * (Real.sin ((k : ℝ) * t) * Real.cos ((m : ℝ) * t)))) =
            if k = m then 2 * Real.pi * ρ ^ k * Real.cos ((k : ℝ) * φ) else 0 := by
          intro m hm
          rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
            ((by fun_prop : Continuous _).intervalIntegrable _ _),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
            integral_cos_mul_cos k m hk1 (Finset.mem_Icc.mp hm).1,
            integral_sin_mul_cos k m, mul_zero, add_zero]
          split_ifs with hkm
          · subst hkm; ring
          · simp
        rw [Finset.sum_congr rfl hsum_val, Finset.sum_ite_eq, if_pos hkK]
      rw [hQ_int, Finset.sum_congr rfl hterm_int]
      have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      rw [mul_add, Finset.mul_sum]
      congr 1
      · field_simp
      · refine Finset.sum_congr rfl fun k _ => ?_
        field_simp
    -- Now bound the remainder integral
    have hsplit_int : (∫ t in (0 : ℝ)..(2 * Real.pi), T (φ - t) * P t) =
        (∫ t in (0 : ℝ)..(2 * Real.pi), T (φ - t) * Q t) +
        (∫ t in (0 : ℝ)..(2 * Real.pi), T (φ - t) * R t) := by
      simp_rw [hPQ, mul_add]
      exact intervalIntegral.integral_add
        ((hT_cont.mul hQ_cont).intervalIntegrable _ _)
        ((hT_cont.mul hR_cont).intervalIntegrable _ _)
    rw [hsplit_int, mul_add, hmain_int, add_sub_cancel_left, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi))]
    have hR_bound : ∀ t : ℝ, |R t| ≤ 2 * ρ ^ (K + 1) / (1 - ρ) := by
      intro t
      set z : ℂ := (ρ : ℂ) * Complex.exp (Complex.I * (t : ℂ))
      have hz_norm : ‖z‖ = ρ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ0,
            show Complex.I * (t : ℂ) = (t : ℂ) * Complex.I by ring,
            Complex.norm_exp_ofReal_mul_I, mul_one]
      have hden_ge : 1 - ρ ≤ ‖(1 : ℂ) - z‖ := by
        have := norm_sub_norm_le (1 : ℂ) z
        rw [norm_one, hz_norm] at this
        exact this
      calc
        |R t| ≤ ‖2 * z ^ (K + 1) / (1 - z)‖ := Complex.abs_re_le_norm _
        _ = 2 * ρ ^ (K + 1) / ‖(1 : ℂ) - z‖ := by
          rw [norm_div, norm_mul, norm_pow, hz_norm]; norm_num
        _ ≤ 2 * ρ ^ (K + 1) / (1 - ρ) :=
          div_le_div_of_nonneg_left (by positivity) (by linarith) hden_ge
    calc
      (1 / (2 * Real.pi)) * |∫ t in (0 : ℝ)..(2 * Real.pi), T (φ - t) * R t|
          ≤ (1 / (2 * Real.pi)) * ∫ t in (0 : ℝ)..(2 * Real.pi), |T (φ - t) * R t| := by
        gcongr; exact intervalIntegral.abs_integral_le_integral_abs (by positivity)
      _ ≤ (1 / (2 * Real.pi)) * ∫ _ in (0 : ℝ)..(2 * Real.pi), (B * (2 * ρ ^ (K + 1) / (1 - ρ))) := by
        gcongr
        apply intervalIntegral.integral_mono_on (by positivity)
          ((hT_cont.mul hR_cont).abs.intervalIntegrable _ _) intervalIntegrable_const
        intro t _
        dsimp only [Pi.mul_apply]
        rw [abs_mul]
        exact mul_le_mul (hT_bound t) (hR_bound t) (abs_nonneg _)
          (add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _))
      _ = B * (2 * ρ ^ (K + 1) / (1 - ρ)) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
        have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
        field_simp
  -- Take K -> ∞: the value equals the nonnegative integral!
  have hval_eq : c₀ + ∑ k ∈ Finset.Icc 1 M, (w k : ℝ) * ρ ^ k * Real.cos ((k : ℝ) * φ) =
      (1 / (2 * Real.pi)) * ∫ t in (0 : ℝ)..(2 * Real.pi), T (φ - t) * P t := by
    by_contra hne
    set δ : ℝ := |(1 / (2 * Real.pi)) * (∫ t in (0 : ℝ)..(2 * Real.pi), T (φ - t) * P t) -
        (c₀ + ∑ k ∈ Finset.Icc 1 M, (w k : ℝ) * ρ ^ k * Real.cos ((k : ℝ) * φ))|
    have hδ : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
    have htend : Tendsto (fun K : ℕ => B * (2 * ρ ^ (K + 1) / (1 - ρ))) atTop (nhds 0) := by
      have h1 : Tendsto (fun K : ℕ => ρ ^ (K + 1)) atTop (nhds 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).comp (tendsto_add_atTop_nat 1)
      have h2 := ((h1.const_mul 2).div_const (1 - ρ)).const_mul B
      simpa using h2
    obtain ⟨K, hKlt, hKM⟩ := ((htend.eventually (gt_mem_nhds hδ)).and (Filter.eventually_ge_atTop M)).exists
    have := happrox K hKM
    linarith
  linarith

private lemma log_norm_one_sub_approx (w : ℂ) (hw : ‖w‖ < 1) (J : ℕ) :
    |Real.log ‖(1 : ℂ) - w‖ + ∑ j ∈ Finset.range J, ((w ^ (j + 1)).re / ((j : ℝ) + 1))| ≤
      ‖w‖ ^ (J + 1) / (1 - ‖w‖) := by
  let h : ℝ → ℝ := fun t =>
    (1 / 2 : ℝ) * Real.log (Complex.normSq (1 - (t : ℂ) * w)) +
      ∑ j ∈ Finset.range J, (t ^ (j + 1) * (w ^ (j + 1)).re / ((j : ℝ) + 1))
  let h' : ℝ → ℝ := fun t =>
    (-((t : ℂ) ^ J * w ^ (J + 1)) / (1 - (t : ℂ) * w)).re
  have h1tw_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 : ℂ) - (t : ℂ) * w ≠ 0 := by
    intro t ht h0
    have hnorm : ‖(t : ℂ) * w‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
      calc
        t * ‖w‖ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg w)
        _ = ‖w‖ := one_mul _
        _ < 1 := hw
    have : ‖(t : ℂ) * w‖ = 1 := by
      have : (t : ℂ) * w = 1 := (sub_eq_zero.mp h0).symm
      rw [this]; simp
    linarith
  have hns_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < Complex.normSq (1 - (t : ℂ) * w) :=
    fun t ht => Complex.normSq_pos.mpr (h1tw_ne t ht)
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt h (h' t) t := by
    intro t ht
    -- Derivative of (1/2) * log (normSq (1 - t * w))
    have hns_eq : (fun s : ℝ => Complex.normSq (1 - (s : ℂ) * w)) =
        fun s : ℝ => (1 - s * w.re) ^ 2 + (s * w.im) ^ 2 := by
      ext s
      rw [Complex.normSq_apply]
      simp; ring
    have hd_ns : HasDerivAt (fun s : ℝ => Complex.normSq (1 - (s : ℂ) * w))
        (-2 * (w.re - t * (w.re ^ 2 + w.im ^ 2))) t := by
      rw [hns_eq]
      have h1 : HasDerivAt (fun s : ℝ => 1 - s * w.re) (-w.re) t := by
        have h := (hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id t).mul_const w.re)
        rwa [show (0 : ℝ) - 1 * w.re = -w.re by ring] at h
      have h2 : HasDerivAt (fun s : ℝ => (1 - s * w.re) ^ 2) (2 * (1 - t * w.re) ^ 1 * (-w.re)) t :=
        h1.pow 2
      have h3 : HasDerivAt (fun s : ℝ => s * w.im) w.im t := by
        have h := (hasDerivAt_id t).mul_const w.im
        rwa [one_mul] at h
      have h4 : HasDerivAt (fun s : ℝ => (s * w.im) ^ 2) (2 * (t * w.im) ^ 1 * w.im) t :=
        h3.pow 2
      have h5 := h2.fun_add h4
      rwa [show 2 * (1 - t * w.re) ^ 1 * -w.re + 2 * (t * w.im) ^ 1 * w.im =
        -2 * (w.re - t * (w.re ^ 2 + w.im ^ 2)) by ring] at h5
    have hd_log : HasDerivAt (fun s : ℝ => (1 / 2 : ℝ) * Real.log (Complex.normSq (1 - (s : ℂ) * w)))
        ((-w / (1 - (t : ℂ) * w)).re) t := by
      have h1 := (hd_ns.log (hns_pos t ht).ne').const_mul (1 / 2 : ℝ)
      have hder : (1 / 2 : ℝ) * (-2 * (w.re - t * (w.re ^ 2 + w.im ^ 2)) /
          Complex.normSq (1 - (t : ℂ) * w)) = (-w / (1 - (t : ℂ) * w)).re := by
        rw [Complex.div_re]
        simp only [Complex.neg_re, Complex.neg_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
          Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
        have hne : Complex.normSq (1 - (t : ℂ) * w) ≠ 0 := (hns_pos t ht).ne'
        field_simp
        ring
      rwa [hder] at h1
    -- Derivative of finite sum
    have hd_sum : HasDerivAt
        (fun s : ℝ => ∑ j ∈ Finset.range J, (s ^ (j + 1) * (w ^ (j + 1)).re / ((j : ℝ) + 1)))
        (∑ j ∈ Finset.range J, (t ^ j * (w ^ (j + 1)).re)) t := by
      have hterm : ∀ j ∈ Finset.range J,
          HasDerivAt (fun s : ℝ => s ^ (j + 1) * (w ^ (j + 1)).re / ((j : ℝ) + 1))
            (t ^ j * (w ^ (j + 1)).re) t := by
        intro j _
        have h1 := ((hasDerivAt_pow (j + 1) t).mul_const (w ^ (j + 1)).re).div_const ((j : ℝ) + 1)
        have hder : ((j + 1 : ℕ) : ℝ) * t ^ (j + 1 - 1) * (w ^ (j + 1)).re / ((j : ℝ) + 1) =
            t ^ j * (w ^ (j + 1)).re := by
          have hjp : (j : ℝ) + 1 ≠ 0 := by positivity
          simp only [Nat.add_sub_cancel]
          push_cast
          field_simp
        rwa [hder] at h1
      exact HasDerivAt.fun_sum hterm
    have hcomb := hd_log.fun_add hd_sum
    have hder : (-w / (1 - (t : ℂ) * w)).re + ∑ j ∈ Finset.range J, (t ^ j * (w ^ (j + 1)).re) =
        h' t := by
      -- Combine via geom_sum_mul
      have hsum_re : ∑ j ∈ Finset.range J, t ^ j * (w ^ (j + 1)).re =
          (w * ∑ j ∈ Finset.range J, ((t : ℂ) * w) ^ j).re := by
        rw [Finset.mul_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have heq : w * ((t : ℂ) * w) ^ j = ((t ^ j : ℝ) : ℂ) * w ^ (j + 1) := by
          rw [mul_pow, pow_succ]; push_cast; ring
        rw [heq]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      dsimp [h']
      rw [hsum_re, ← Complex.add_re]
      apply congrArg Complex.re
      have hgs : (∑ j ∈ Finset.range J, ((t : ℂ) * w) ^ j) * (1 - (t : ℂ) * w) =
          1 - ((t : ℂ) * w) ^ J := by
        have := geom_sum_mul ((t : ℂ) * w) J
        linear_combination -this
      rw [mul_pow] at hgs
      have hne := h1tw_ne t ht
      calc
        -w / (1 - (t : ℂ) * w) + w * ∑ j ∈ Finset.range J, ((t : ℂ) * w) ^ j
            = -w / (1 - (t : ℂ) * w) +
                (w * ((∑ j ∈ Finset.range J, ((t : ℂ) * w) ^ j) * (1 - (t : ℂ) * w))) /
                  (1 - (t : ℂ) * w) := by
              rw [← mul_assoc, mul_div_cancel_right₀ _ hne]
        _ = (-w + w * ((∑ j ∈ Finset.range J, ((t : ℂ) * w) ^ j) * (1 - (t : ℂ) * w))) /
              (1 - (t : ℂ) * w) := (add_div _ _ _).symm
        _ = (-w + w * (1 - (t : ℂ) ^ J * w ^ J)) / (1 - (t : ℂ) * w) := by rw [hgs]
        _ = -((t : ℂ) ^ J * w ^ (J + 1)) / (1 - (t : ℂ) * w) := by rw [pow_succ]; ring
    rwa [hder] at hcomb
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, |h' t| ≤ ‖w‖ ^ (J + 1) / (1 - ‖w‖) := by
    intro t ht
    have hden : 1 - ‖w‖ ≤ ‖(1 : ℂ) - (t : ℂ) * w‖ := by
      have h1 := norm_sub_norm_le (1 : ℂ) ((t : ℂ) * w)
      rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1] at h1
      have h2 : t * ‖w‖ ≤ ‖w‖ := by nlinarith [ht.2, norm_nonneg w]
      linarith
    have htJ : t ^ J ≤ 1 := pow_le_one₀ ht.1 ht.2
    calc
      |h' t| ≤ ‖-((t : ℂ) ^ J * w ^ (J + 1)) / (1 - (t : ℂ) * w)‖ := Complex.abs_re_le_norm _
      _ = t ^ J * ‖w‖ ^ (J + 1) / ‖(1 : ℂ) - (t : ℂ) * w‖ := by
        rw [norm_div, norm_neg, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg ht.1]
      _ ≤ 1 * ‖w‖ ^ (J + 1) / (1 - ‖w‖) := by
        apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right htJ (by positivity))
          (by linarith) hden
      _ = ‖w‖ ^ (J + 1) / (1 - ‖w‖) := by rw [one_mul]
  have hmvt : |h 1 - h 0| ≤ ‖w‖ ^ (J + 1) / (1 - ‖w‖) := by
    have hcont : ContinuousOn h (Set.Icc 0 1) :=
      fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    obtain ⟨c, hc, heq⟩ := exists_hasDerivAt_eq_slope h h' (by norm_num : (0 : ℝ) < 1) hcont
      (fun t ht => hderiv t (Set.Ioo_subset_Icc_self ht))
    have hsub : h 1 - h 0 = h' c := by
      rw [sub_zero, div_one] at heq; exact heq.symm
    rw [hsub]
    exact hbound c (Set.Ioo_subset_Icc_self hc)
  have hh0 : h 0 = 0 := by
    dsimp [h]
    simp
  have hh1 : h 1 = Real.log ‖(1 : ℂ) - w‖ + ∑ j ∈ Finset.range J, ((w ^ (j + 1)).re / ((j : ℝ) + 1)) := by
    dsimp [h]
    have hlog : (1 / 2 : ℝ) * Real.log (Complex.normSq (1 - (1 : ℂ) * w)) = Real.log ‖(1 : ℂ) - w‖ := by
      rw [one_mul, Complex.normSq_eq_norm_sq, Real.log_pow]
      ring
    rw [hlog]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by simp
  rwa [hh1, hh0, sub_zero] at hmvt

private lemma poly_circle_to_circle_bound (P : Polynomial ℂ) (D : ℕ) (hD : P.natDegree ≤ D)
    (hD1 : 1 ≤ D) (K : ℝ) (hK0 : 0 ≤ K)
    (hK : ∀ θ : ℝ, ‖P.eval (((D : ℝ) / ((D : ℝ) + 1) : ℝ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ≤ K)
    (z : ℂ) (hz : ‖z‖ = 1) :
    ‖P.eval z‖ ≤ 3 * ((D : ℝ) + 1) * K := by
  let r : ℝ := (D : ℝ) / ((D : ℝ) + 1)
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hP_eval : ∀ w : ℂ, P.eval w = ∑ m ∈ Finset.range (D + 1), P.coeff m * w ^ m := by
    intro w
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hD)]
  -- Bound each coeff m by K / r^m
  have hcoeff : ∀ m ∈ Finset.range (D + 1), ‖P.coeff m‖ ≤ K / r ^ D := by
    intro m hm
    have hmD : m ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have horth : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        P.eval ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
          Complex.exp (Complex.I * (-(m : ℤ) : ℂ) * (θ : ℂ))) =
        ((2 * Real.pi : ℝ) : ℂ) * P.coeff m * (r : ℂ) ^ m := by
      have hexp : ∀ θ : ℝ,
          P.eval ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
            Complex.exp (Complex.I * (-(m : ℤ) : ℂ) * (θ : ℂ)) =
          ∑ j ∈ Finset.range (D + 1),
            (P.coeff j * (r : ℂ) ^ j) *
              Complex.exp (Complex.I * (((j : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := by
        intro θ
        rw [hP_eval, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_pow, ← Complex.exp_nat_mul]
        have harg : (j : ℂ) * (Complex.I * (θ : ℂ)) + Complex.I * (-(m : ℤ) : ℂ) * (θ : ℂ) =
            Complex.I * (((j : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) := by push_cast; ring
        calc
          P.coeff j * ((r : ℂ) ^ j * Complex.exp ((j : ℂ) * (Complex.I * (θ : ℂ)))) *
              Complex.exp (Complex.I * (-(m : ℤ) : ℂ) * (θ : ℂ))
              = (P.coeff j * (r : ℂ) ^ j) *
                  (Complex.exp ((j : ℂ) * (Complex.I * (θ : ℂ))) *
                    Complex.exp (Complex.I * (-(m : ℤ) : ℂ) * (θ : ℂ))) := by ring
          _ = (P.coeff j * (r : ℂ) ^ j) *
                Complex.exp (Complex.I * (((j : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := by
              rw [← Complex.exp_add, harg]
      simp_rw [hexp]
      rw [intervalIntegral.integral_finsetSum fun j _ => (by fun_prop : Continuous _).intervalIntegrable _ _]
      have hterm : ∀ j ∈ Finset.range (D + 1),
          (∫ θ in (0 : ℝ)..(2 * Real.pi),
            (P.coeff j * (r : ℂ) ^ j) *
              Complex.exp (Complex.I * (((j : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ))) =
          if j = m then ((2 * Real.pi : ℝ) : ℂ) * P.coeff m * (r : ℂ) ^ m else 0 := by
        intro j _
        rw [intervalIntegral.integral_const_mul, integral_cexp_int_mul]
        by_cases hjm : j = m
        · subst hjm; simp [sub_self]; ring
        · have hsub : ((j : ℤ) - (m : ℤ)) ≠ 0 := by omega
          rw [if_neg hsub, if_neg hjm, mul_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', if_pos hm]
    have hnorm_int : ‖((2 * Real.pi : ℝ) : ℂ) * P.coeff m * (r : ℂ) ^ m‖ ≤ (2 * Real.pi) * K := by
      rw [← horth]
      have hcont : Continuous (fun θ : ℝ =>
          P.eval ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
            Complex.exp (Complex.I * (-(m : ℤ) : ℂ) * (θ : ℂ))) := by
        fun_prop
      calc
        ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
            P.eval ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
              Complex.exp (Complex.I * (-(m : ℤ) : ℂ) * (θ : ℂ))‖
            ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi),
              ‖P.eval ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
                Complex.exp (Complex.I * (-(m : ℤ) : ℂ) * (θ : ℂ))‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by positivity)
        _ ≤ ∫ _ in (0 : ℝ)..(2 * Real.pi), K := by
          apply intervalIntegral.integral_mono_on (by positivity)
            (hcont.norm.intervalIntegrable _ _) intervalIntegrable_const
          intro θ _
          rw [norm_mul,
              show Complex.I * (-(m : ℤ) : ℂ) * (θ : ℂ) = (((-(m : ℤ) : ℝ) * θ : ℝ) : ℂ) * Complex.I by
                push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, mul_one]
          exact hK θ
        _ = (2 * Real.pi) * K := by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
        norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0] at hnorm_int
    have hrm_le : ‖P.coeff m‖ * r ^ m ≤ K := by
      nlinarith [Real.pi_pos]
    have hrD_le : r ^ D ≤ r ^ m := pow_le_pow_of_le_one hr0.le hr1.le hmD
    have h1 : ‖P.coeff m‖ * r ^ D ≤ K :=
      le_trans (mul_le_mul_of_nonneg_left hrD_le (norm_nonneg _)) hrm_le
    exact (le_div_iff₀ (pow_pos hr0 D)).mpr h1
  -- Sum over m ∈ range (D + 1)
  have hsum_bound : ‖P.eval z‖ ≤ ((D : ℝ) + 1) * (K / r ^ D) := by
    rw [hP_eval]
    calc
      ‖∑ m ∈ Finset.range (D + 1), P.coeff m * z ^ m‖
          ≤ ∑ m ∈ Finset.range (D + 1), ‖P.coeff m * z ^ m‖ := norm_sum_le _ _
      _ ≤ ∑ _ ∈ Finset.range (D + 1), (K / r ^ D) := by
        refine Finset.sum_le_sum fun m hm => ?_
        rw [norm_mul, norm_pow, hz, one_pow, mul_one]
        exact hcoeff m hm
      _ = ((D : ℝ) + 1) * (K / r ^ D) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; rfl
  -- Bound r^(-D) = (1 + 1/D)^D <= exp 1 < 3
  have hinv_rD : (1 : ℝ) / r ^ D ≤ 3 := by
    have h1 : (1 : ℝ) / r = 1 + 1 / (D : ℝ) := by
      dsimp [r]; have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD1
      field_simp
    have h2 : (1 + 1 / (D : ℝ)) ^ D ≤ Real.exp 1 := by
      calc
        (1 + 1 / (D : ℝ)) ^ D ≤ (Real.exp (1 / (D : ℝ))) ^ D := by
          apply pow_le_pow_left₀ (by positivity)
          linarith [Real.add_one_le_exp (1 / (D : ℝ))]
        _ = Real.exp ((D : ℝ) * (1 / (D : ℝ))) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp 1 := by
          congr 1; have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD1; field_simp
    have h3 : Real.exp 1 ≤ 3 := le_of_lt Real.exp_one_lt_d9 |>.trans (by norm_num)
    rw [← one_div_pow, h1]
    exact h2.trans h3
  calc
    ‖P.eval z‖ ≤ ((D : ℝ) + 1) * (K * (1 / r ^ D)) := by
      simpa [div_eq_mul_inv, one_div] using hsum_bound
    _ ≤ ((D : ℝ) + 1) * (K * 3) := by gcongr
    _ = 3 * ((D : ℝ) + 1) * K := by ring

private lemma build_monotone_tuple (M : ℕ) (w : ℕ → ℕ) :
    let n := ∑ k ∈ Finset.Icc 1 M, w k
    ∃ a : Fin n → ℕ, (∀ i, 1 ≤ a i) ∧ Monotone a ∧
      ∀ z : ℂ, (∏ i : Fin n, (1 - z ^ a i)) = ∏ k ∈ Finset.Icc 1 M, (1 - z ^ k) ^ w k := by
  intro n
  let L : List ℕ := (List.range M).flatMap fun i => List.replicate (w (i + 1)) (i + 1)
  have hlen : L.length = n := by
    dsimp [L, n]
    rw [List.length_flatMap]
    simp only [List.length_replicate]
    induction M with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, ih]
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), add_comm]
  have hmem : ∀ x ∈ L, 1 ≤ x := by
    intro x hx
    simp only [L, List.mem_flatMap, List.mem_range, List.mem_replicate] at hx
    rcases hx with ⟨i, _, _, rfl⟩
    omega
  have hsorted : L.Pairwise (· ≤ ·) := by
    dsimp [L]
    rw [List.pairwise_flatMap]
    refine ⟨fun i _ => List.pairwise_replicate.mpr (Or.inr le_rfl), ?_⟩
    have hrange : (List.range M).Pairwise (· < ·) := List.pairwise_lt_range
    refine hrange.imp fun {i j} hij x hx y hy => ?_
    rw [List.mem_replicate] at hx hy
    omega
  let a : Fin n → ℕ := fun i => L.get (i.cast hlen.symm)
  refine ⟨a, fun i => hmem _ (List.get_mem _ _), ?_, ?_⟩
  · intro i j hij
    dsimp [a]
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_get.mp hsorted (i.cast hlen.symm) (j.cast hlen.symm) hlt
  · intro z
    have hprod_list : ∀ (xs : List ℕ),
        (∏ i : Fin xs.length, (1 - z ^ xs.get i)) = (xs.map (fun x => 1 - z ^ x)).prod := by
      intro xs
      induction xs with
      | nil => simp
      | cons x xs ih =>
        change (∏ i : Fin (xs.length + 1), (1 - z ^ (x :: xs).get i)) =
          (List.map (fun x => 1 - z ^ x) (x :: xs)).prod
        rw [Fin.prod_univ_succ, List.map_cons, List.prod_cons, ← ih]
        rfl
    have hprod_fin : ∏ i : Fin n, (1 - z ^ a i) = (L.map (fun x => 1 - z ^ x)).prod := by
      have h1 : ∏ i : Fin n, (1 - z ^ a i) = ∏ i : Fin L.length, (1 - z ^ L.get i) :=
        Equiv.prod_comp (finCongr hlen.symm) (fun i : Fin L.length => 1 - z ^ L.get i)
      rw [h1, hprod_list]
    rw [hprod_fin]
    dsimp [L]
    have hflat : ∀ k : ℕ,
        (List.map (fun x => 1 - z ^ x)
          ((List.range k).flatMap fun i => List.replicate (w (i + 1)) (i + 1))).prod =
        ∏ j ∈ Finset.Icc 1 k, (1 - z ^ j) ^ w j := by
      intro k
      induction k with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.flatMap_append, List.map_append, List.prod_append, ih,
            List.flatMap_singleton, List.map_replicate, List.prod_replicate]
        have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.prod_insert (by simp), mul_comm]
    exact hflat M

private lemma supNorm_bound_of_cosine_nonneg (M : ℕ) (w : ℕ → ℕ) (c₀ : ℝ)
    (hM : 1 ≤ M) (hc₀ : 0 ≤ c₀)
    (hw1 : ∀ k ∈ Finset.Icc 1 M, 1 ≤ w k)
    (hnonneg : ∀ θ : ℝ, 0 ≤ c₀ + ∑ k ∈ Finset.Icc 1 M, (w k : ℝ) * Real.cos ((k : ℝ) * θ)) :
    let n := ∑ k ∈ Finset.Icc 1 M, w k
    ∃ a : Fin n → ℕ, (∀ i, 1 ≤ a i) ∧ Monotone a ∧
      OMA.S_erdos_256.supNorm a ≤
        Real.exp ((c₀ + 3) * (6 + 5 * Real.log (n : ℝ))) := by
  intro n
  have hnM : M ≤ n := by
    calc
      M = ∑ _ ∈ Finset.Icc 1 M, 1 := by simp
      _ ≤ ∑ k ∈ Finset.Icc 1 M, w k := Finset.sum_le_sum hw1
  have hn1 : 1 ≤ n := le_trans hM hnM
  obtain ⟨a, ha1, hamono, haprod⟩ := build_monotone_tuple M w
  refine ⟨a, ha1, hamono, ?_⟩
  let D : ℕ := ∑ k ∈ Finset.Icc 1 M, k * w k
  have hDn : n ≤ D := by
    refine Finset.sum_le_sum fun k hk => ?_
    exact Nat.le_mul_of_pos_left _ (Finset.mem_Icc.mp hk).1
  have hD1 : 1 ≤ D := le_trans hn1 hDn
  have hD_le : D ≤ M * n := by
    calc
      D = ∑ k ∈ Finset.Icc 1 M, k * w k := rfl
      _ ≤ ∑ k ∈ Finset.Icc 1 M, M * w k :=
        Finset.sum_le_sum fun k hk => Nat.mul_le_mul_right _ (Finset.mem_Icc.mp hk).2
      _ = M * n := by rw [← Finset.mul_sum]
  have hD_le_n2 : D ≤ n * n := le_trans hD_le (Nat.mul_le_mul_right n hnM)
  let P : Polynomial ℂ := ∏ k ∈ Finset.Icc 1 M, (1 - Polynomial.X ^ k) ^ w k
  have hP_deg : P.natDegree ≤ D := by
    calc
      P.natDegree ≤ ∑ k ∈ Finset.Icc 1 M, ((1 - Polynomial.X ^ k : Polynomial ℂ) ^ w k).natDegree :=
        Polynomial.natDegree_prod_le _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 M, k * w k := by
        refine Finset.sum_le_sum fun k _ => ?_
        calc
          ((1 - Polynomial.X ^ k : Polynomial ℂ) ^ w k).natDegree
              ≤ w k * (1 - Polynomial.X ^ k : Polynomial ℂ).natDegree :=
            Polynomial.natDegree_pow_le
          _ ≤ w k * k := by
            gcongr
            exact Polynomial.natDegree_sub_le _ _ |>.trans (by simp)
          _ = k * w k := mul_comm _ _
  have hP_eval : ∀ z : ℂ, P.eval z = ∏ k ∈ Finset.Icc 1 M, (1 - z ^ k) ^ w k := by
    intro z
    simp [P, Polynomial.eval_prod]
  let r : ℝ := (D : ℝ) / ((D : ℝ) + 1)
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have h1mr : 1 - r = 1 / ((D : ℝ) + 1) := by
    dsimp [r]
    have hne : (D : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  let J : ℕ := (D + 1) * (Nat.floor (Real.log ((n : ℝ) * ((D : ℝ) + 1) + 1)) + 1)
  have hJ1 : 1 ≤ J := Nat.mul_pos (Nat.succ_pos D) (Nat.succ_pos _)
  -- Step 3B: bound ‖P.eval (r * exp(I θ))‖ <= exp(c₀ * (1 + log J) + 1)
  let K : ℝ := Real.exp (c₀ * (1 + Real.log (J : ℝ)) + 1)
  have hK_bound : ∀ θ : ℝ, ‖P.eval ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ≤ K := by
    intro θ
    set z : ℂ := (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
    have hz_norm : ‖z‖ = r := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0,
          show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [hP_eval z]
    have hnorm_pos : 0 < ‖∏ k ∈ Finset.Icc 1 M, (1 - z ^ k) ^ w k‖ := by
      rw [norm_prod]
      refine Finset.prod_pos fun k hk => ?_
      rw [norm_pow]
      refine pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr ?_)) _
      intro h1
      have hzk : ‖z ^ k‖ < 1 := by
        rw [norm_pow, hz_norm]
        exact pow_lt_one₀ hr0.le hr1 (Nat.pos_iff_ne_zero.mp (Finset.mem_Icc.mp hk).1)
      rw [← h1] at hzk
      simp at hzk
    rw [← Real.exp_log hnorm_pos]
    apply Real.exp_le_exp.mpr
    have hlog_prod : Real.log ‖∏ k ∈ Finset.Icc 1 M, (1 - z ^ k) ^ w k‖ =
        ∑ k ∈ Finset.Icc 1 M, (w k : ℝ) * Real.log ‖1 - z ^ k‖ := by
      rw [norm_prod, Real.log_prod]
      · refine Finset.sum_congr rfl fun k _ => by rw [norm_pow, Real.log_pow]
      · intro k hk
        rw [norm_pow]
        refine pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr ?_))
        intro h1
        have hzk : ‖z ^ k‖ < 1 := by
          rw [norm_pow, hz_norm]
          exact pow_lt_one₀ hr0.le hr1 (Nat.pos_iff_ne_zero.mp (Finset.mem_Icc.mp hk).1)
        rw [← h1] at hzk; simp at hzk
    rw [hlog_prod]
    have hterm_le : ∀ k ∈ Finset.Icc 1 M,
        (w k : ℝ) * Real.log ‖1 - z ^ k‖ ≤
          -(w k : ℝ) * (∑ j ∈ Finset.range J, ((z ^ k) ^ (j + 1)).re / ((j : ℝ) + 1)) +
            (w k : ℝ) * (r ^ (J + 1) / (1 - r)) := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hzk_norm : ‖z ^ k‖ = r ^ k := by rw [norm_pow, hz_norm]
      have hzk_lt1 : ‖z ^ k‖ < 1 := by rw [hzk_norm]; exact pow_lt_one₀ hr0.le hr1 (by omega)
      have happrox := (abs_le.mp (log_norm_one_sub_approx (z ^ k) hzk_lt1 J)).2
      have hzk_le_r : r ^ k ≤ r := pow_le_of_le_one hr0.le hr1.le (by omega)
      have herr_mono : ‖z ^ k‖ ^ (J + 1) / (1 - ‖z ^ k‖) ≤ r ^ (J + 1) / (1 - r) := by
        rw [hzk_norm]
        exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (by positivity) hzk_le_r _)
          (by linarith) (by linarith)
      have hw_nn : (0 : ℝ) ≤ (w k : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hsum1 := Finset.sum_le_sum hterm_le
    rw [Finset.sum_add_distrib, ← Finset.sum_mul] at hsum1
    -- Swap sums and apply Poisson smoothing
    have hswap_sum : (∑ k ∈ Finset.Icc 1 M,
        -(w k : ℝ) * ∑ j ∈ Finset.range J, ((z ^ k) ^ (j + 1)).re / ((j : ℝ) + 1)) =
        ∑ j ∈ Finset.range J, (1 / ((j : ℝ) + 1)) *
          (-(∑ k ∈ Finset.Icc 1 M, (w k : ℝ) * (r ^ (j + 1)) ^ k * Real.cos ((k : ℝ) * (((j + 1 : ℕ) : ℝ) * θ)))) := by
      have hre : ∀ k j : ℕ, ((z ^ k) ^ (j + 1)).re = (r ^ (j + 1)) ^ k * Real.cos ((k : ℝ) * (((j + 1 : ℕ) : ℝ) * θ)) := by
        intro k j
        dsimp [z]
        rw [← pow_mul, mul_pow, ← Complex.exp_nat_mul]
        have harg : ((k * (j + 1) : ℕ) : ℂ) * (Complex.I * (θ : ℂ)) =
            (((k : ℝ) * (((j + 1 : ℕ) : ℝ) * θ) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
            ← Complex.ofReal_pow]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
          Complex.add_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero,
          mul_one]
        rw [← pow_mul, Nat.mul_comm k (j + 1), mul_comm]
      simp_rw [hre, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hpois : ∑ j ∈ Finset.range J, (1 / ((j : ℝ) + 1)) *
        (-(∑ k ∈ Finset.Icc 1 M, (w k : ℝ) * (r ^ (j + 1)) ^ k * Real.cos ((k : ℝ) * (((j + 1 : ℕ) : ℝ) * θ)))) ≤
        c₀ * (1 + Real.log (J : ℝ)) := by
      calc
        _ ≤ ∑ j ∈ Finset.range J, (1 / ((j : ℝ) + 1)) * c₀ := by
          refine Finset.sum_le_sum fun j _ => ?_
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have hsm := poisson_smoothing M w c₀ hnonneg (r ^ (j + 1))
            (pow_pos hr0 _) (pow_lt_one₀ hr0.le hr1 (Nat.succ_ne_zero j)) (((j + 1 : ℕ) : ℝ) * θ)
          linarith
        _ = (∑ j ∈ Finset.range J, (1 : ℝ) / ((j : ℝ) + 1)) * c₀ := by rw [← Finset.sum_mul]
        _ ≤ (1 + Real.log (J : ℝ)) * c₀ :=
          mul_le_mul_of_nonneg_right (harmonic_sum_le J hJ1) hc₀
        _ = c₀ * (1 + Real.log (J : ℝ)) := mul_comm _ _
    have hrem_le1 : (∑ k ∈ Finset.Icc 1 M, (w k : ℝ)) * (r ^ (J + 1) / (1 - r)) ≤ 1 := by
      have hsum_w : (∑ k ∈ Finset.Icc 1 M, (w k : ℝ)) = (n : ℝ) := by
        dsimp [n]; push_cast; rfl
      rw [hsum_w, h1mr]
      have hr_exp : r ≤ Real.exp (-(1 / ((D : ℝ) + 1))) := by
        have h := Real.add_one_le_exp (-(1 / ((D : ℝ) + 1)))
        have heq : -(1 / ((D : ℝ) + 1)) + 1 = r := by
          dsimp [r]
          have hne : (D : ℝ) + 1 ≠ 0 := by positivity
          field_simp
          ring
        linarith
      have hrJ_exp : r ^ (J + 1) ≤ Real.exp (-((J : ℝ) / ((D : ℝ) + 1))) := by
        have h1 : r ^ (J + 1) ≤ r ^ J := by
          rw [pow_succ]; nlinarith [pow_nonneg hr0.le J]
        have h2 : r ^ J ≤ (Real.exp (-(1 / ((D : ℝ) + 1)))) ^ J :=
          pow_le_pow_left₀ hr0.le hr_exp J
        rw [← Real.exp_nat_mul] at h2
        have h3 : (J : ℝ) * -(1 / ((D : ℝ) + 1)) = -((J : ℝ) / ((D : ℝ) + 1)) := by ring
        rw [h3] at h2
        exact h1.trans h2
      have hJ_div : Real.log ((n : ℝ) * ((D : ℝ) + 1) + 1) ≤ (J : ℝ) / ((D : ℝ) + 1) := by
        have h1 : (J : ℝ) / ((D : ℝ) + 1) =
            (Nat.floor (Real.log ((n : ℝ) * ((D : ℝ) + 1) + 1)) : ℝ) + 1 := by
          dsimp [J]; push_cast
          have hne : (D : ℝ) + 1 ≠ 0 := by positivity
          field_simp
        rw [h1]
        exact (Nat.lt_floor_add_one _).le
      have hexp_le : Real.exp (-((J : ℝ) / ((D : ℝ) + 1))) ≤ 1 / ((n : ℝ) * ((D : ℝ) + 1) + 1) := by
        calc
          Real.exp (-((J : ℝ) / ((D : ℝ) + 1)))
              ≤ Real.exp (-Real.log ((n : ℝ) * ((D : ℝ) + 1) + 1)) :=
            Real.exp_le_exp.mpr (neg_le_neg hJ_div)
          _ = 1 / ((n : ℝ) * ((D : ℝ) + 1) + 1) := by
            rw [Real.exp_neg, Real.exp_log (by positivity), one_div]
      have hcomb : (n : ℝ) * (r ^ (J + 1) / (1 / ((D : ℝ) + 1))) ≤
          (n : ℝ) * ((D : ℝ) + 1) / ((n : ℝ) * ((D : ℝ) + 1) + 1) := by
        have h1 : (n : ℝ) * (r ^ (J + 1) / (1 / ((D : ℝ) + 1))) =
            (n : ℝ) * ((D : ℝ) + 1) * r ^ (J + 1) := by
          have hne : (D : ℝ) + 1 ≠ 0 := by positivity
          field_simp
        rw [h1, div_eq_mul_inv]
        have hle := hrJ_exp.trans hexp_le
        rw [one_div] at hle
        exact mul_le_mul_of_nonneg_left hle (by positivity)
      have hlt1 : (n : ℝ) * ((D : ℝ) + 1) / ((n : ℝ) * ((D : ℝ) + 1) + 1) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by linarith)
      exact hcomb.trans hlt1
    linarith
  -- Step 3C: circle-to-circle bound + simplify exponent
  apply ciSup_le
  intro ⟨z, hz⟩
  rw [Metric.mem_sphere, dist_zero_right] at hz
  rw [haprod z, ← hP_eval z]
  have hcc := poly_circle_to_circle_bound P D hP_deg hD1 K (Real.exp_pos _).le hK_bound z hz
  -- Bound 3 * (D + 1) * exp(c₀ * (1 + log J) + 1) <= exp((c₀ + 3) * (6 + 5 * log n))
  have hD_r : (D : ℝ) ≤ (n : ℝ) ^ 2 := by
    have : (D : ℝ) ≤ (n : ℝ) * (n : ℝ) := by exact_mod_cast hD_le_n2
    linarith [sq (n : ℝ)]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn_ge1
  have h3D : 3 * ((D : ℝ) + 1) ≤ Real.exp (2 + 2 * Real.log (n : ℝ)) := by
    have h1 : 3 * ((D : ℝ) + 1) ≤ 6 * (n : ℝ) ^ 2 := by nlinarith
    have h6 : (6 : ℝ) ≤ Real.exp 2 := by
      have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      nlinarith
    have h2 : Real.exp (2 + 2 * Real.log (n : ℝ)) = Real.exp 2 * (n : ℝ) ^ 2 := by
      rw [Real.exp_add, show (2 : ℝ) * Real.log (n : ℝ) = ((2 : ℕ) : ℝ) * Real.log (n : ℝ) by norm_num,
          ← Real.log_pow, Real.exp_log (pow_pos hn_pos 2)]
    rw [h2]
    exact h1.trans (mul_le_mul_of_nonneg_right h6 (by positivity))
  have hJ_le : (J : ℝ) ≤ 12 * (n : ℝ) ^ 5 := by
    have hlog_le : Real.log ((n : ℝ) * ((D : ℝ) + 1) + 1) ≤ (n : ℝ) * ((D : ℝ) + 1) := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (n : ℝ) * ((D : ℝ) + 1) + 1)
      linarith
    have hfl_le : (Nat.floor (Real.log ((n : ℝ) * ((D : ℝ) + 1) + 1)) : ℝ) ≤
        (n : ℝ) * ((D : ℝ) + 1) := by
      have hnn : 0 ≤ Real.log ((n : ℝ) * ((D : ℝ) + 1) + 1) :=
        Real.log_nonneg (by nlinarith)
      exact (Nat.floor_le hnn).trans hlog_le
    have hJ_r : (J : ℝ) = ((D : ℝ) + 1) *
        ((Nat.floor (Real.log ((n : ℝ) * ((D : ℝ) + 1) + 1)) : ℝ) + 1) := by
      dsimp [J]; push_cast; rfl
    have hD1_le : (D : ℝ) + 1 ≤ 2 * (n : ℝ) ^ 2 := by nlinarith
    have hfac2 : (Nat.floor (Real.log ((n : ℝ) * ((D : ℝ) + 1) + 1)) : ℝ) + 1 ≤ 6 * (n : ℝ) ^ 3 := by
      have hn3 : (n : ℝ) * ((D : ℝ) + 1) ≤ 2 * (n : ℝ) ^ 3 := by nlinarith
      have h1n3 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ hn_ge1
      nlinarith
    rw [hJ_r]
    have hmul := mul_le_mul hD1_le hfac2 (by positivity) (by positivity)
    linarith
  have hlogJ_le : Real.log (J : ℝ) ≤ 3 + 5 * Real.log (n : ℝ) := by
    have hJpos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr hJ1
    have h1 := Real.log_le_log hJpos hJ_le
    rw [Real.log_mul (by norm_num) (pow_pos hn_pos 5).ne', Real.log_pow] at h1
    have hlog12 : Real.log 12 ≤ 3 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h3 : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add, ← Real.exp_add]; norm_num
      nlinarith
    push_cast at h1
    linarith
  calc
    ‖P.eval z‖ ≤ 3 * ((D : ℝ) + 1) * K := hcc
    _ ≤ Real.exp (2 + 2 * Real.log (n : ℝ)) * Real.exp (c₀ * (1 + Real.log (J : ℝ)) + 1) :=
      mul_le_mul_of_nonneg_right h3D (Real.exp_pos _).le
    _ = Real.exp (2 + 2 * Real.log (n : ℝ) + (c₀ * (1 + Real.log (J : ℝ)) + 1)) :=
      (Real.exp_add _ _).symm
    _ ≤ Real.exp ((c₀ + 3) * (6 + 5 * Real.log (n : ℝ))) := by
      apply Real.exp_le_exp.mpr
      nlinarith

/-! ### Part 4: Main disproof -/

private lemma f_le_supNorm {n : ℕ} (a : Fin n → ℕ) (ha1 : ∀ i, 1 ≤ a i) (hamono : Monotone a) :
    OMA.S_erdos_256.f n ≤ OMA.S_erdos_256.supNorm a := by
  unfold OMA.S_erdos_256.f
  have hbdd : BddBelow (Set.range fun x : {a : Fin n → ℕ // (∀ i, 1 ≤ a i) ∧ Monotone a} =>
      OMA.S_erdos_256.supNorm x.1) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, rfl⟩
    unfold OMA.S_erdos_256.supNorm
    have hbdd_sup : BddAbove (Set.range fun z : Metric.sphere (0 : ℂ) 1 =>
        ‖∏ i : Fin n, (1 - (z : ℂ) ^ x.1 i)‖) := by
      refine ⟨(2 : ℝ) ^ n, ?_⟩
      rintro _ ⟨⟨z, hz⟩, rfl⟩
      rw [Metric.mem_sphere, dist_zero_right] at hz
      dsimp only
      rw [norm_prod]
      calc
        ∏ i : Fin n, ‖1 - z ^ x.1 i‖ ≤ ∏ _ : Fin n, (2 : ℝ) := by
          refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => ?_
          calc
            ‖1 - z ^ x.1 i‖ ≤ ‖(1 : ℂ)‖ + ‖z ^ x.1 i‖ := norm_sub_le _ _
            _ = 2 := by rw [norm_one, norm_pow, hz, one_pow]; norm_num
        _ = 2 ^ n := by simp
    have h1mem : (1 : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := by simp
    exact le_trans (norm_nonneg _) (le_ciSup hbdd_sup ⟨1, h1mem⟩)
  exact ciInf_le hbdd ⟨a, ha1, hamono⟩

private lemma f_nonneg (n : ℕ) : 0 ≤ OMA.S_erdos_256.f n := by
  unfold OMA.S_erdos_256.f
  have : Nonempty {a : Fin n → ℕ // (∀ i, 1 ≤ a i) ∧ Monotone a} :=
    ⟨⟨fun _ => 1, fun _ => le_rfl, fun _ _ _ => le_rfl⟩⟩
  apply le_ciInf
  intro x
  unfold OMA.S_erdos_256.supNorm
  have hbdd_sup : BddAbove (Set.range fun z : Metric.sphere (0 : ℂ) 1 =>
      ‖∏ i : Fin n, (1 - (z : ℂ) ^ x.1 i)‖) := by
    refine ⟨(2 : ℝ) ^ n, ?_⟩
    rintro _ ⟨⟨z, hz⟩, rfl⟩
    rw [Metric.mem_sphere, dist_zero_right] at hz
    dsimp only
    rw [norm_prod]
    calc
      ∏ i : Fin n, ‖1 - z ^ x.1 i‖ ≤ ∏ _ : Fin n, (2 : ℝ) := by
        refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => ?_
        calc
          ‖1 - z ^ x.1 i‖ ≤ ‖(1 : ℂ)‖ + ‖z ^ x.1 i‖ := norm_sub_le _ _
          _ = 2 := by rw [norm_one, norm_pow, hz, one_pow]; norm_num
      _ = 2 ^ n := by simp
  have h1mem : (1 : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := by simp
  exact le_trans (norm_nonneg _) (le_ciSup hbdd_sup ⟨1, h1mem⟩)

private lemma log_lt_of_le_exp_lt {y B : ℝ} (hy0 : 0 ≤ y) (hB : 0 < B) (hy : y < Real.exp B) :
    Real.log y < B := by
  rcases eq_or_lt_of_le hy0 with rfl | hypos
  · simpa using hB
  · calc
      Real.log y < Real.log (Real.exp B) := Real.log_lt_log hypos hy
      _ = B := Real.log_exp B

theorem erdos_256_disproof :
    ¬ (∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
      ∀ᶠ n : ℕ in Filter.atTop, C * (n : ℝ) ^ c ≤ Real.log (OMA.S_erdos_256.f n)) := by
  rintro ⟨c, hc, C, hC, hev⟩
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  -- Pick integer q >= 2 with 1/q < c/2
  let q : ℕ := Nat.ceil (2 / c) + 2
  have hq2 : 2 ≤ q := by omega
  have hq_gt : 2 / c < (q : ℝ) := by
    have h1 : 2 / c ≤ (Nat.ceil (2 / c) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (2 / c) : ℝ) + 2 = (q : ℝ) := by dsimp [q]; push_cast; rfl
    linarith
  have hinv_q : (1 : ℝ) / (q : ℝ) < c / 2 := by
    have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
    rw [div_lt_div_iff₀ hqpos (by norm_num : (0 : ℝ) < 2)]
    have := (div_lt_iff₀ hc).mp hq_gt
    linarith
  let A : ℕ := (280 * q) ^ (q + 1)
  have hA1 : 1 ≤ A := Nat.one_le_pow _ _ (by omega)
  -- Choose M large enough that for n >= M, (4*A*n^(1/q) + 3)*(6 + 5*log n) < C * n^c
  let δ : ℝ := c / 4
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hexp_gap : (1 : ℝ) / (q : ℝ) + δ < c := by dsimp [δ]; linarith
  let Kconst : ℝ := (5 * (A : ℝ) + 3) * (6 + 5 / δ)
  have hKpos : 0 < Kconst := by positivity
  let M : ℕ := max (max N₀ 2) (Nat.ceil ((Kconst / C) ^ (1 / (c - (1 / (q : ℝ) + δ)))) + 2)
  have hM1 : 1 ≤ M := by omega
  have hMN₀ : N₀ ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  let w : ℕ → ℕ := bkWeight q A M
  let n : ℕ := ∑ k ∈ Finset.Icc 1 M, w k
  have hw1 : ∀ k ∈ Finset.Icc 1 M, 1 ≤ w k := fun k hk =>
    bkWeight_pos q A M k hq2 hA1 hM1 (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2
  have hMn : M ≤ n := by
    calc
      M = ∑ _ ∈ Finset.Icc 1 M, 1 := by simp
      _ ≤ ∑ k ∈ Finset.Icc 1 M, w k := Finset.sum_le_sum hw1
  have hnN₀ : N₀ ≤ n := le_trans hMN₀ hMn
  have hn2 : 2 ≤ n := le_trans (le_trans (le_max_right N₀ 2) (le_max_left _ _)) hMn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  let c₀ : ℝ := 5 * (A : ℝ) * (M : ℝ) ^ ((1 : ℝ) / (q : ℝ))
  have hc₀ : 0 ≤ c₀ := by positivity
  have hcos : ∀ θ : ℝ, 0 ≤ c₀ + ∑ k ∈ Finset.Icc 1 M, (w k : ℝ) * Real.cos ((k : ℝ) * θ) :=
    cosine_poly_nonneg q M hq2 hM1
  obtain ⟨a, ha1, hamono, hsup⟩ := supNorm_bound_of_cosine_nonneg M w c₀ hM1 hc₀ hw1 hcos
  -- Show exponent < C * n^c
  have hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) ^ δ / δ := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos δ)
    rw [Real.log_rpow hn_pos] at h1
    have h2 : δ * Real.log (n : ℝ) ≤ (n : ℝ) ^ δ := by linarith
    exact (le_div_iff₀ hδ).mpr (by linarith)
  have hc₀_le : c₀ ≤ 5 * (A : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ)) := by
    dsimp [c₀]
    have hMn_r : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hMn
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg M) hMn_r (by positivity)) (by positivity)
  have hn_q_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / (q : ℝ)) := Real.one_le_rpow hn_ge1 (by positivity)
  have hn_δ_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ δ := Real.one_le_rpow hn_ge1 hδ.le
  have hexp_bound : (c₀ + 3) * (6 + 5 * Real.log (n : ℝ)) ≤
      Kconst * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ) + δ) := by
    have hf1 : c₀ + 3 ≤ (5 * (A : ℝ) + 3) * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ)) := by nlinarith
    have hf2 : 6 + 5 * Real.log (n : ℝ) ≤ (6 + 5 / δ) * (n : ℝ) ^ δ := by
      have h5 : 5 * Real.log (n : ℝ) ≤ (5 / δ) * (n : ℝ) ^ δ := by
        have := mul_le_mul_of_nonneg_left hlog_le (by norm_num : (0 : ℝ) ≤ 5)
        linarith [show (5 : ℝ) * ((n : ℝ) ^ δ / δ) = (5 / δ) * (n : ℝ) ^ δ by ring]
      nlinarith
    have hmul := mul_le_mul hf1 hf2 (by positivity) (by positivity)
    rw [Real.rpow_add hn_pos]
    dsimp [Kconst]
    linarith
  have hlt_Cnc : Kconst * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ) + δ) < C * (n : ℝ) ^ c := by
    have hrem_pos : 0 < c - (1 / (q : ℝ) + δ) := by linarith
    have hM_gt : (Kconst / C) ^ (1 / (c - (1 / (q : ℝ) + δ))) < (n : ℝ) := by
      have h1 : (Kconst / C) ^ (1 / (c - (1 / (q : ℝ) + δ))) ≤
          (Nat.ceil ((Kconst / C) ^ (1 / (c - (1 / (q : ℝ) + δ)))) : ℝ) := Nat.le_ceil _
      have h2 : Nat.ceil ((Kconst / C) ^ (1 / (c - (1 / (q : ℝ) + δ)))) + 2 ≤ n :=
        le_trans (le_max_right _ _) hMn
      have h2r : (Nat.ceil ((Kconst / C) ^ (1 / (c - (1 / (q : ℝ) + δ)))) : ℝ) + 2 ≤ (n : ℝ) := by
        exact_mod_cast h2
      linarith
    have hpow := Real.rpow_lt_rpow (by positivity) hM_gt hrem_pos
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hrem_pos.ne', Real.rpow_one] at hpow
    have hmul := (div_lt_iff₀ hC).mp hpow
    have hkey : (n : ℝ) ^ c = (n : ℝ) ^ (c - (1 / (q : ℝ) + δ)) * (n : ℝ) ^ (1 / (q : ℝ) + δ) := by
      rw [← Real.rpow_add hn_pos]; congr 1; ring
    rw [hkey]
    nlinarith [Real.rpow_pos_of_pos hn_pos (1 / (q : ℝ) + δ)]
  have hf_lt : OMA.S_erdos_256.f n < Real.exp (C * (n : ℝ) ^ c) := by
    calc
      OMA.S_erdos_256.f n ≤ OMA.S_erdos_256.supNorm a := f_le_supNorm a ha1 hamono
      _ ≤ Real.exp ((c₀ + 3) * (6 + 5 * Real.log (n : ℝ))) := hsup
      _ < Real.exp (C * (n : ℝ) ^ c) := Real.exp_lt_exp.mpr (lt_of_le_of_lt hexp_bound hlt_Cnc)
  have hlog_lt := log_lt_of_le_exp_lt (f_nonneg n) (by positivity) hf_lt
  have hge := hN₀ n hnN₀
  linarith

end Erdos256Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_erdos_256.main) :=
  Erdos256Disproof.erdos_256_disproof
