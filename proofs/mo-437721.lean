import OMAStatements.S_mo_437721

namespace MO437721Proof

open OMA.S_mo_437721 MeasureTheory Filter intervalIntegral
open scoped BigOperators Topology

/-! ### Section 1: Basic properties of `e`, `sawtooth`, and `sawtoothPartialSum` -/

private lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma e_sub (x y : ℝ) : e (x - y) = e x * e (-y) := by
  rw [sub_eq_add_neg, e_add]

private lemma e_zero : e 0 = 1 := by
  simp [e]

private lemma e_int (k : ℤ) : e (k : ℝ) = 1 := by
  unfold e
  have h : 2 * (Real.pi : ℂ) * Complex.I * ((k : ℝ) : ℂ) =
      (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast; ring
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I k

private lemma e_nat (k : ℕ) : e (k : ℝ) = 1 := by
  simpa using e_int (k : ℤ)

private lemma e_nat_mul_int (k : ℕ) (m : ℤ) : e ((k : ℝ) * (m : ℝ)) = 1 := by
  have h : (k : ℝ) * (m : ℝ) = (((k : ℤ) * m : ℤ) : ℝ) := by push_cast; ring
  rw [h]
  exact e_int ((k : ℤ) * m)

private lemma e_neg_nat_mul_int (k : ℕ) (m : ℤ) : e (-(k : ℝ) * (m : ℝ)) = 1 := by
  have h : -(k : ℝ) * (m : ℝ) = ((-((k : ℤ) * m) : ℤ) : ℝ) := by push_cast; ring
  rw [h]
  exact e_int (-((k : ℤ) * m))

private lemma e_pow_nat (α : ℝ) (j : ℕ) : e α ^ j = e ((j : ℝ) * α) := by
  unfold e
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma norm_e (x : ℝ) : ‖e x‖ = 1 := by
  unfold e
  have h : 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * x)

private lemma hasDerivAt_e (x : ℝ) : HasDerivAt e (2 * Real.pi * Complex.I * e x) x := by
  unfold e
  have hlin : HasDerivAt (fun u : ℝ => 2 * (Real.pi : ℂ) * Complex.I * (u : ℂ))
      (2 * (Real.pi : ℂ) * Complex.I) x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (2 * (Real.pi : ℂ) * Complex.I)
  simpa [mul_comm] using hlin.cexp

private lemma hasDerivAt_e_comp {f : ℝ → ℝ} {f' u : ℝ} (hf : HasDerivAt f f' u) :
    HasDerivAt (fun x : ℝ => e (f x)) (2 * Real.pi * Complex.I * (f' : ℂ) * e (f u)) u := by
  have h := (hasDerivAt_e (f u)).scomp u hf
  refine h.congr_deriv ?_
  rw [Complex.real_smul]
  ring

private lemma continuous_e : Continuous e := by
  unfold e
  fun_prop

private lemma e_ne_one_of_abs_le_half {α : ℝ} (hα0 : α ≠ 0) (hα : |α| ≤ 1 / 2) :
    e α ≠ 1 := by
  intro h1
  unfold e at h1
  rw [Complex.exp_eq_one_iff] at h1
  obtain ⟨n, hn⟩ := h1
  have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    exact mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero
  have hC : (α : ℂ) = (n : ℂ) := by
    apply mul_left_cancel₀ h2pi
    calc 2 * (Real.pi : ℂ) * Complex.I * (α : ℂ)
        = (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hn
      _ = 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) := by ring
  have hR : α = (n : ℝ) := by exact_mod_cast hC
  have hn0 : n ≠ 0 := by
    intro h0; apply hα0; rw [hR, h0]; simp
  have hge1 : (1 : ℝ) ≤ |(n : ℝ)| := by
    have : (1 : ℤ) ≤ |n| := Int.one_le_abs hn0
    exact_mod_cast this
  rw [hR] at hα
  linarith

private lemma sawtooth_add_int (u : ℝ) (k : ℤ) : sawtooth (u + k) = sawtooth u := by
  unfold sawtooth
  rw [Int.floor_add_intCast]
  push_cast
  ring

private lemma abs_sawtooth_le (u : ℝ) : |sawtooth u| ≤ 1 / 2 := by
  unfold sawtooth
  have h1 : (⌊u⌋ : ℝ) ≤ u := Int.floor_le u
  have h2 : u < (⌊u⌋ : ℝ) + 1 := Int.lt_floor_add_one u
  rw [abs_le]
  constructor <;> linarith

private lemma sawtooth_eq_on_Ico (m : ℤ) {u : ℝ} (h1 : (m : ℝ) - 1 ≤ u) (h2 : u < (m : ℝ)) :
    sawtooth u = u - (m : ℝ) + 1 / 2 := by
  unfold sawtooth
  have hfl : ⌊u⌋ = m - 1 := by
    rw [Int.floor_eq_iff]
    constructor <;> push_cast <;> linarith
  rw [hfl]
  push_cast
  ring

private noncomputable def sawtoothPartialSumReal (N : ℕ) (u : ℝ) : ℝ :=
  -∑ k ∈ Finset.Icc 1 N, Real.sin (2 * Real.pi * (k : ℝ) * u) / (Real.pi * (k : ℝ))

private lemma e_sub_e_neg (θ : ℝ) :
    e θ - e (-θ) = 2 * (Real.sin (2 * Real.pi * θ) : ℂ) * Complex.I := by
  unfold e
  have h1 : 2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) = ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have h2 : 2 * (Real.pi : ℂ) * Complex.I * ((-θ : ℝ) : ℂ) =
      ((-(2 * Real.pi * θ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg,
    Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  ring

private lemma sawtoothPartialSum_eq_ofReal (N : ℕ) (u : ℝ) :
    sawtoothPartialSum N u = (sawtoothPartialSumReal N u : ℂ) := by
  unfold sawtoothPartialSum sawtoothPartialSumReal
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp hk).1)
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hneg : -((k : ℝ) * u) = -(k : ℝ) * u := by ring
  rw [← hneg, e_sub_e_neg ((k : ℝ) * u)]
  have harg : 2 * Real.pi * ((k : ℝ) * u) = 2 * Real.pi * (k : ℝ) * u := by ring
  rw [harg]
  rw [div_eq_div_iff
    (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero) hk0)
    (mul_ne_zero hpi hk0), Complex.ofReal_sin]
  push_cast
  ring

private lemma sawtoothPartialSumReal_add_int (N : ℕ) (u : ℝ) (m : ℤ) :
    sawtoothPartialSumReal N (u + m) = sawtoothPartialSumReal N u := by
  unfold sawtoothPartialSumReal
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  have h : 2 * Real.pi * (k : ℝ) * (u + (m : ℝ)) =
      2 * Real.pi * (k : ℝ) * u + (((k : ℤ) * m : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast; ring
  rw [h, Real.sin_add_int_mul_two_pi]

private lemma continuous_sawtoothPartialSumReal (N : ℕ) :
    Continuous (sawtoothPartialSumReal N) := by
  unfold sawtoothPartialSumReal
  fun_prop

/-! ### Section 2: `Finset.Ioc M M'` helpers & Part 1 (Euler–Maclaurin / Partial Summation) -/

private lemma sum_Ioc_int_eq_range {E : Type*} [AddCommMonoid E]
    (M M' : ℤ) (hM : M ≤ M') (F : ℤ → E) :
    ∑ m ∈ Finset.Ioc M M', F m =
    ∑ j ∈ Finset.range (M' - M).toNat, F (M + (j : ℤ) + 1) := by
  symm
  refine Finset.sum_nbij (fun j => M + (j : ℤ) + 1) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.mem_Ioc]
    omega
  · intro j₁ _ j₂ _ h
    dsimp only at h
    omega
  · intro m hm
    simp only [Finset.mem_coe, Finset.mem_Ioc] at hm
    refine ⟨(m - M - 1).toNat, ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_range]; omega
    · dsimp only; omega
  · intro _ _; rfl

private lemma unit_interval_euler_maclaurin (m : ℤ) {f f' : ℝ → ℝ}
    (hf : ∀ u ∈ Set.Icc ((m : ℝ) - 1) (m : ℝ), HasDerivAt f (f' u) u)
    (hf' : ContinuousOn f' (Set.Icc ((m : ℝ) - 1) (m : ℝ))) :
    IntervalIntegrable (fun u => e (f u)) volume ((m : ℝ) - 1) (m : ℝ) ∧
    IntervalIntegrable (fun u => (f' u : ℂ) * e (f u) * (sawtooth u : ℂ))
      volume ((m : ℝ) - 1) (m : ℝ) ∧
    e (f m) =
      (∫ u in ((m : ℝ) - 1)..(m : ℝ), e (f u)) +
      (1 / 2 : ℂ) * (e (f m) - e (f ((m : ℝ) - 1))) +
      2 * Real.pi * Complex.I *
        ∫ u in ((m : ℝ) - 1)..(m : ℝ), (f' u : ℂ) * e (f u) * (sawtooth u : ℂ) := by
  have hle : (m : ℝ) - 1 ≤ (m : ℝ) := by linarith
  have hcont_f : ContinuousOn f (Set.Icc ((m : ℝ) - 1) (m : ℝ)) := fun u hu =>
    (hf u hu).continuousAt.continuousWithinAt
  have hcont_ef : ContinuousOn (fun u => e (f u)) (Set.Icc ((m : ℝ) - 1) (m : ℝ)) :=
    continuous_e.comp_continuousOn hcont_f
  have hint_ef : IntervalIntegrable (fun u => e (f u)) volume ((m : ℝ) - 1) (m : ℝ) :=
    hcont_ef.intervalIntegrable_of_Icc hle
  let g : ℝ → ℂ := fun u => (f' u : ℂ) * e (f u) * ((u - (m : ℝ) + 1 / 2 : ℝ) : ℂ)
  have hcont_g : ContinuousOn g (Set.Icc ((m : ℝ) - 1) (m : ℝ)) := by
    have h1 : ContinuousOn (fun u => (f' u : ℂ)) (Set.Icc ((m : ℝ) - 1) (m : ℝ)) :=
      Complex.continuous_ofReal.comp_continuousOn hf'
    have h2 : ContinuousOn (fun u : ℝ => ((u - (m : ℝ) + 1 / 2 : ℝ) : ℂ))
        (Set.Icc ((m : ℝ) - 1) (m : ℝ)) := by
      fun_prop
    exact (h1.mul hcont_ef).mul h2
  have hint_g : IntervalIntegrable g volume ((m : ℝ) - 1) (m : ℝ) :=
    hcont_g.intervalIntegrable_of_Icc hle
  have hae : ∀ᵐ u ∂volume, u ∈ Set.uIoc ((m : ℝ) - 1) (m : ℝ) →
      g u = (f' u : ℂ) * e (f u) * (sawtooth u : ℂ) := by
    have hne : ∀ᵐ u ∂volume, u ≠ (m : ℝ) := by
      rw [ae_iff]
      have : {u : ℝ | ¬ u ≠ (m : ℝ)} = {(m : ℝ)} := by ext u; simp
      rw [this, Real.volume_singleton]
    filter_upwards [hne] with u hu hmem
    rw [Set.uIoc_of_le hle] at hmem
    have hlt : u < (m : ℝ) := lt_of_le_of_ne hmem.2 hu
    dsimp only [g]
    rw [sawtooth_eq_on_Ico m hmem.1.le hlt]
  have hint_saw : IntervalIntegrable (fun u => (f' u : ℂ) * e (f u) * (sawtooth u : ℂ))
      volume ((m : ℝ) - 1) (m : ℝ) :=
    hint_g.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr hae)
  have hcongr : ∫ u in ((m : ℝ) - 1)..(m : ℝ), g u =
      ∫ u in ((m : ℝ) - 1)..(m : ℝ), (f' u : ℂ) * e (f u) * (sawtooth u : ℂ) :=
    intervalIntegral.integral_congr_ae hae
  let F : ℝ → ℂ := fun u => ((u - (m : ℝ) + 1 / 2 : ℝ) : ℂ) * e (f u)
  have hF_deriv : ∀ u ∈ Set.uIcc ((m : ℝ) - 1) (m : ℝ),
      HasDerivAt F (e (f u) + 2 * Real.pi * Complex.I * g u) u := by
    intro u hu
    rw [Set.uIcc_of_le hle] at hu
    have hlin : HasDerivAt (fun x : ℝ => ((x - (m : ℝ) + 1 / 2 : ℝ) : ℂ)) (1 : ℂ) u := by
      have hr : HasDerivAt (fun x : ℝ => x - (m : ℝ) + 1 / 2) 1 u := by
        simpa using ((hasDerivAt_id u).sub_const (m : ℝ)).add_const (1 / 2 : ℝ)
      simpa using hr.ofReal_comp
    have hprod := hlin.mul (hasDerivAt_e_comp (hf u hu))
    refine hprod.congr_deriv ?_
    dsimp only [g]
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
    (hint_ef.add (hint_g.const_mul _))
  rw [intervalIntegral.integral_add hint_ef (hint_g.const_mul _),
    intervalIntegral.integral_const_mul, hcongr] at hftc
  have hFm : F (m : ℝ) = (1 / 2 : ℂ) * e (f m) := by
    dsimp only [F]; push_cast; ring
  have hFm1 : F ((m : ℝ) - 1) = -(1 / 2 : ℂ) * e (f ((m : ℝ) - 1)) := by
    dsimp only [F]; push_cast; ring
  rw [hFm, hFm1] at hftc
  refine ⟨hint_ef, hint_saw, ?_⟩
  linear_combination -hftc

private lemma part1_euler_maclaurin (M M' : ℤ) (hM : M ≤ M') (f f' : ℝ → ℝ)
    (hf : ∀ u ∈ Set.Icc (M : ℝ) (M' : ℝ), HasDerivAt f (f' u) u)
    (hf' : ContinuousOn f' (Set.Icc (M : ℝ) (M' : ℝ))) :
    (∑ m ∈ Finset.Ioc M M', e (f m) =
      (∫ u in (M : ℝ)..(M' : ℝ), e (f u)) +
      (1 / 2 : ℂ) * (e (f M') - e (f M)) +
      2 * Real.pi * Complex.I *
        ∫ u in (M : ℝ)..(M' : ℝ), (f' u : ℂ) * e (f u) * (sawtooth u : ℂ)) ∧
    ‖(∑ m ∈ Finset.Ioc M M', e (f m)) - ∫ u in (M : ℝ)..(M' : ℝ), e (f u)‖ ≤
      1 + Real.pi * ∫ u in (M : ℝ)..(M' : ℝ), |f' u| := by
  set n : ℕ := (M' - M).toNat
  have hMn : (M : ℝ) + (n : ℝ) = (M' : ℝ) := by
    have : (M : ℤ) + (n : ℤ) = M' := by omega
    exact_mod_cast this
  let a : ℕ → ℝ := fun j => (M : ℝ) + (j : ℝ)
  have ha0 : a 0 = (M : ℝ) := by simp [a]
  have han : a n = (M' : ℝ) := by simpa [a] using hMn
  have hsub : ∀ j < n, Set.Icc (a j) (a (j + 1)) ⊆ Set.Icc (M : ℝ) (M' : ℝ) := by
    intro j hj u hu
    refine ⟨?_, ?_⟩
    · have : (M : ℝ) ≤ a j := by dsimp only [a]; linarith [Nat.cast_nonneg (α := ℝ) j]
      exact this.trans hu.1
    · have hle : a (j + 1) ≤ (M' : ℝ) := by
        rw [← han]; dsimp only [a]
        have : ((j + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hj
        linarith
      exact hu.2.trans hle
  have hunit : ∀ j < n,
      IntervalIntegrable (fun u => e (f u)) volume (a j) (a (j + 1)) ∧
      IntervalIntegrable (fun u => (f' u : ℂ) * e (f u) * (sawtooth u : ℂ))
        volume (a j) (a (j + 1)) ∧
      e (f ((M + (j : ℤ) + 1 : ℤ) : ℝ)) =
        (∫ u in a j..a (j + 1), e (f u)) +
        (1 / 2 : ℂ) * (e (f (a (j + 1))) - e (f (a j))) +
        2 * Real.pi * Complex.I *
          ∫ u in a j..a (j + 1), (f' u : ℂ) * e (f u) * (sawtooth u : ℂ) := by
    intro j hj
    let m : ℤ := M + (j : ℤ) + 1
    have hm1 : (m : ℝ) - 1 = a j := by dsimp only [m, a]; push_cast; ring
    have hm2 : (m : ℝ) = a (j + 1) := by dsimp only [m, a]; push_cast; ring
    have h := unit_interval_euler_maclaurin m
      (fun u hu => hf u (hsub j hj (by rwa [← hm1, ← hm2])))
      (hf'.mono (by rw [hm1, hm2]; exact hsub j hj))
    refine ⟨by rw [hm1, hm2] at h; exact h.1, ?_, ?_⟩
    · rw [hm1, hm2] at h; exact h.2.1
    · have h2 := h.2.2
      rw [hm1] at h2
      simpa only [m, hm2] using h2
  have hident : ∑ m ∈ Finset.Ioc M M', e (f m) =
      (∫ u in (M : ℝ)..(M' : ℝ), e (f u)) +
      (1 / 2 : ℂ) * (e (f M') - e (f M)) +
      2 * Real.pi * Complex.I *
        ∫ u in (M : ℝ)..(M' : ℝ), (f' u : ℂ) * e (f u) * (sawtooth u : ℂ) := by
    rw [sum_Ioc_int_eq_range M M' hM]
    have hsum_eq : ∑ j ∈ Finset.range n, e (f ((M + (j : ℤ) + 1 : ℤ) : ℝ)) =
        (∑ j ∈ Finset.range n, ∫ u in a j..a (j + 1), e (f u)) +
        (1 / 2 : ℂ) * (∑ j ∈ Finset.range n, (e (f (a (j + 1))) - e (f (a j)))) +
        2 * Real.pi * Complex.I *
          ∑ j ∈ Finset.range n,
            ∫ u in a j..a (j + 1), (f' u : ℂ) * e (f u) * (sawtooth u : ℂ) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      exact (hunit j (Finset.mem_range.mp hj)).2.2
    rw [hsum_eq]
    have h1 := intervalIntegral.sum_integral_adjacent_intervals
      (fun j hj => (hunit j hj).1)
    have h2 := intervalIntegral.sum_integral_adjacent_intervals
      (fun j hj => (hunit j hj).2.1)
    have htel := Finset.sum_range_sub (fun j => e (f (a j))) n
    rw [h1, h2, htel, ha0, han]
  refine ⟨hident, ?_⟩
  have hdiff : (∑ m ∈ Finset.Ioc M M', e (f m)) - ∫ u in (M : ℝ)..(M' : ℝ), e (f u) =
      (1 / 2 : ℂ) * (e (f M') - e (f M)) +
      2 * Real.pi * Complex.I *
        ∫ u in (M : ℝ)..(M' : ℝ), (f' u : ℂ) * e (f u) * (sawtooth u : ℂ) := by
    rw [hident]; ring
  rw [hdiff]
  have hle : (M : ℝ) ≤ (M' : ℝ) := by exact_mod_cast hM
  have hb1 : ‖(1 / 2 : ℂ) * (e (f M') - e (f M))‖ ≤ 1 := by
    rw [norm_mul]
    have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [hhalf]
    have hsub_le : ‖e (f M') - e (f M)‖ ≤ 2 := by
      calc ‖e (f M') - e (f M)‖ ≤ ‖e (f M')‖ + ‖e (f M)‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_e, norm_e]; norm_num
    linarith
  have hint_saw_all : IntervalIntegrable
      (fun u => (f' u : ℂ) * e (f u) * (sawtooth u : ℂ)) volume (M : ℝ) (M' : ℝ) := by
    rw [← ha0, ← han]
    exact IntervalIntegrable.trans_iterate (fun j hj => (hunit j hj).2.1)
  have hint_abs : IntervalIntegrable (fun u => |f' u|) volume (M : ℝ) (M' : ℝ) :=
    (continuous_abs.comp_continuousOn hf').intervalIntegrable_of_Icc hle
  have hb2 : ‖2 * (Real.pi : ℂ) * Complex.I *
      ∫ u in (M : ℝ)..(M' : ℝ), (f' u : ℂ) * e (f u) * (sawtooth u : ℂ)‖ ≤
      Real.pi * ∫ u in (M : ℝ)..(M' : ℝ), |f' u| := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
    have hnorm_int :
        ‖∫ u in (M : ℝ)..(M' : ℝ), (f' u : ℂ) * e (f u) * (sawtooth u : ℂ)‖ ≤
        ∫ u in (M : ℝ)..(M' : ℝ), ‖(f' u : ℂ) * e (f u) * (sawtooth u : ℂ)‖ :=
      intervalIntegral.norm_integral_le_integral_norm hle
    have hmono :
        ∫ u in (M : ℝ)..(M' : ℝ), ‖(f' u : ℂ) * e (f u) * (sawtooth u : ℂ)‖ ≤
        ∫ u in (M : ℝ)..(M' : ℝ), (1 / 2) * |f' u| := by
      refine intervalIntegral.integral_mono_on hle hint_saw_all.norm (hint_abs.const_mul _) ?_
      intro u _
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_e, mul_one,
        Complex.norm_real, Real.norm_eq_abs]
      have hs := abs_sawtooth_le u
      nlinarith [abs_nonneg (f' u)]
    rw [intervalIntegral.integral_const_mul] at hmono
    have hle' := hnorm_int.trans hmono
    nlinarith [Real.pi_pos]
  calc ‖(1 / 2 : ℂ) * (e (f M') - e (f M)) +
          2 * (Real.pi : ℂ) * Complex.I *
            ∫ u in (M : ℝ)..(M' : ℝ), (f' u : ℂ) * e (f u) * (sawtooth u : ℂ)‖
      ≤ ‖(1 / 2 : ℂ) * (e (f M') - e (f M))‖ +
          ‖2 * (Real.pi : ℂ) * Complex.I *
            ∫ u in (M : ℝ)..(M' : ℝ), (f' u : ℂ) * e (f u) * (sawtooth u : ℂ)‖ :=
        norm_add_le _ _
    _ ≤ 1 + Real.pi * ∫ u in (M : ℝ)..(M' : ℝ), |f' u| := add_le_add hb1 hb2

/-! ### Section 3: Part 2 — Fourier–Poisson bridge, `L²` convergence, infinite Poisson -/

private lemma part2_truncated_poisson (M M' : ℤ) (hM : M ≤ M') (N : ℕ) (f f' : ℝ → ℝ)
    (hf : ∀ u ∈ Set.Icc (M : ℝ) (M' : ℝ), HasDerivAt f (f' u) u)
    (hf' : ContinuousOn f' (Set.Icc (M : ℝ) (M' : ℝ))) :
    2 * Real.pi * Complex.I *
        ∫ u in (M : ℝ)..(M' : ℝ), (f' u : ℂ) * e (f u) * sawtoothPartialSum N u =
      ∑ k ∈ Finset.Icc 1 N,
        ((∫ u in (M : ℝ)..(M' : ℝ), e (f u + (k : ℝ) * u)) +
         ∫ u in (M : ℝ)..(M' : ℝ), e (f u - (k : ℝ) * u)) := by
  have hle : (M : ℝ) ≤ (M' : ℝ) := by exact_mod_cast hM
  have hcont_f : ContinuousOn f (Set.Icc (M : ℝ) (M' : ℝ)) := fun u hu =>
    (hf u hu).continuousAt.continuousWithinAt
  have hcont_ef : ContinuousOn (fun u => e (f u)) (Set.Icc (M : ℝ) (M' : ℝ)) :=
    continuous_e.comp_continuousOn hcont_f
  have hmode : ∀ k ∈ Finset.Icc 1 N,
      2 * Real.pi * Complex.I *
          ∫ u in (M : ℝ)..(M' : ℝ),
            (f' u : ℂ) * e (f u) *
              (-((e ((k : ℝ) * u) - e (-(k : ℝ) * u)) / (2 * Real.pi * Complex.I * (k : ℂ)))) =
        (∫ u in (M : ℝ)..(M' : ℝ), e (f u + (k : ℝ) * u)) +
        ∫ u in (M : ℝ)..(M' : ℝ), e (f u - (k : ℝ) * u) := by
    intro k hk
    have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp hk).1)
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hc0 : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero) hk0
    let G : ℝ → ℂ := fun u =>
      e (f u) * (e ((k : ℝ) * u) - e (-(k : ℝ) * u)) / (2 * Real.pi * Complex.I * (k : ℂ))
    have hG_deriv : ∀ u ∈ Set.uIcc (M : ℝ) (M' : ℝ),
        HasDerivAt G
          ((f' u : ℂ) * e (f u) * (e ((k : ℝ) * u) - e (-(k : ℝ) * u)) / (k : ℂ) +
            (e (f u + (k : ℝ) * u) + e (f u - (k : ℝ) * u))) u := by
      intro u hu
      rw [Set.uIcc_of_le hle] at hu
      have h1 := hasDerivAt_e_comp (hf u hu)
      have h2 : HasDerivAt (fun x : ℝ => e ((k : ℝ) * x))
          (2 * Real.pi * Complex.I * (k : ℂ) * e ((k : ℝ) * u)) u := by
        have hlin : HasDerivAt (fun x : ℝ => (k : ℝ) * x) (k : ℝ) u := by
          simpa using (hasDerivAt_id u).const_mul (k : ℝ)
        simpa using hasDerivAt_e_comp hlin
      have h3 : HasDerivAt (fun x : ℝ => e (-(k : ℝ) * x))
          (2 * Real.pi * Complex.I * (-(k : ℂ)) * e (-(k : ℝ) * u)) u := by
        have hlin : HasDerivAt (fun x : ℝ => -(k : ℝ) * x) (-(k : ℝ)) u := by
          simpa using (hasDerivAt_id u).const_mul (-(k : ℝ))
        simpa using hasDerivAt_e_comp hlin
      have hprod := (h1.mul (h2.sub h3)).div_const (2 * Real.pi * Complex.I * (k : ℂ))
      refine hprod.congr_deriv ?_
      rw [e_add, e_sub]
      have hneg : -((k : ℝ) * u) = -(k : ℝ) * u := by ring
      rw [hneg, div_eq_iff hc0]
      have hmul :
          ((f' u : ℂ) * e (f u) * (e ((k : ℝ) * u) - e (-(k : ℝ) * u)) / (k : ℂ) +
            (e (f u) * e ((k : ℝ) * u) + e (f u) * e (-(k : ℝ) * u))) *
            (2 * Real.pi * Complex.I * (k : ℂ)) =
          (f' u : ℂ) * e (f u) * (e ((k : ℝ) * u) - e (-(k : ℝ) * u)) *
            (2 * Real.pi * Complex.I) +
          (e (f u) * e ((k : ℝ) * u) + e (f u) * e (-(k : ℝ) * u)) *
            (2 * Real.pi * Complex.I * (k : ℂ)) := by
        rw [add_mul]
        congr 1
        rw [div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_right₀ _ hk0]
      rw [hmul]
      simp only [Pi.sub_apply]
      ring
    have hint1 : IntervalIntegrable
        (fun u => (f' u : ℂ) * e (f u) * (e ((k : ℝ) * u) - e (-(k : ℝ) * u)) / (k : ℂ))
        volume (M : ℝ) (M' : ℝ) := by
      have hcont : ContinuousOn
          (fun u => (f' u : ℂ) * e (f u) * (e ((k : ℝ) * u) - e (-(k : ℝ) * u)) / (k : ℂ))
          (Set.Icc (M : ℝ) (M' : ℝ)) := by
        have h1 : ContinuousOn (fun u => (f' u : ℂ)) (Set.Icc (M : ℝ) (M' : ℝ)) :=
          Complex.continuous_ofReal.comp_continuousOn hf'
        have h2 : Continuous (fun u : ℝ => e ((k : ℝ) * u) - e (-(k : ℝ) * u)) :=
          (continuous_e.comp (continuous_const.mul continuous_id)).sub
            (continuous_e.comp (continuous_const.mul continuous_id))
        exact ((h1.mul hcont_ef).mul h2.continuousOn).div_const _
      exact hcont.intervalIntegrable_of_Icc hle
    have hint_p : IntervalIntegrable (fun u => e (f u + (k : ℝ) * u)) volume (M : ℝ) (M' : ℝ) :=
      (continuous_e.comp_continuousOn
        (hcont_f.add (continuous_const.mul continuous_id).continuousOn)).intervalIntegrable_of_Icc hle
    have hint_m : IntervalIntegrable (fun u => e (f u - (k : ℝ) * u)) volume (M : ℝ) (M' : ℝ) :=
      (continuous_e.comp_continuousOn
        (hcont_f.sub (continuous_const.mul continuous_id).continuousOn)).intervalIntegrable_of_Icc hle
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv
      (hint1.add (hint_p.add hint_m))
    have hGM : G (M : ℝ) = 0 := by
      dsimp only [G]
      rw [e_nat_mul_int, e_neg_nat_mul_int, sub_self, mul_zero, zero_div]
    have hGM' : G (M' : ℝ) = 0 := by
      dsimp only [G]
      rw [e_nat_mul_int, e_neg_nat_mul_int, sub_self, mul_zero, zero_div]
    rw [hGM, hGM', sub_self, intervalIntegral.integral_add hint1 (hint_p.add hint_m),
      intervalIntegral.integral_add hint_p hint_m] at hftc
    have hsimp :
        2 * Real.pi * Complex.I *
          ∫ u in (M : ℝ)..(M' : ℝ),
            (f' u : ℂ) * e (f u) *
              (-((e ((k : ℝ) * u) - e (-(k : ℝ) * u)) / (2 * Real.pi * Complex.I * (k : ℂ)))) =
        -(∫ u in (M : ℝ)..(M' : ℝ),
            (f' u : ℂ) * e (f u) * (e ((k : ℝ) * u) - e (-(k : ℝ) * u)) / (k : ℂ)) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun u _ => ?_
      field_simp [hpi, Complex.I_ne_zero, hk0]
    rw [hsimp]
    linear_combination -hftc
  have hsum_int :
      ∫ u in (M : ℝ)..(M' : ℝ), (f' u : ℂ) * e (f u) * sawtoothPartialSum N u =
      ∑ k ∈ Finset.Icc 1 N,
        ∫ u in (M : ℝ)..(M' : ℝ),
          (f' u : ℂ) * e (f u) *
            (-((e ((k : ℝ) * u) - e (-(k : ℝ) * u)) / (2 * Real.pi * Complex.I * (k : ℂ)))) := by
    have hcongr : ∀ u, (f' u : ℂ) * e (f u) * sawtoothPartialSum N u =
        ∑ k ∈ Finset.Icc 1 N,
          (f' u : ℂ) * e (f u) *
            (-((e ((k : ℝ) * u) - e (-(k : ℝ) * u)) / (2 * Real.pi * Complex.I * (k : ℂ)))) := by
      intro u
      unfold sawtoothPartialSum
      rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    simp_rw [hcongr]
    refine intervalIntegral.integral_finsetSum fun k _ => ?_
    have hcont : ContinuousOn
        (fun u => (f' u : ℂ) * e (f u) *
          (-((e ((k : ℝ) * u) - e (-(k : ℝ) * u)) / (2 * Real.pi * Complex.I * (k : ℂ)))))
        (Set.Icc (M : ℝ) (M' : ℝ)) := by
      have h1 : ContinuousOn (fun u => (f' u : ℂ)) (Set.Icc (M : ℝ) (M' : ℝ)) :=
        Complex.continuous_ofReal.comp_continuousOn hf'
      have h2 : Continuous (fun u : ℝ =>
          -((e ((k : ℝ) * u) - e (-(k : ℝ) * u)) / (2 * Real.pi * Complex.I * (k : ℂ)))) :=
        (((continuous_e.comp (continuous_const.mul continuous_id)).sub
          (continuous_e.comp (continuous_const.mul continuous_id))).div_const _).neg
      exact (h1.mul hcont_ef).mul h2.continuousOn
    exact hcont.intervalIntegrable_of_Icc hle
  rw [hsum_int, Finset.mul_sum]
  exact Finset.sum_congr rfl hmode

/-! #### Elementary Fourier `L²` integrals on `[0, 1]` -/

private lemma integral_sub_half_sq :
    ∫ u in (0 : ℝ)..1, (u - 1 / 2) ^ 2 = 1 / 12 := by
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ => (x - 1 / 2) ^ 3 / 3) ((u - 1 / 2) ^ 2) u := by
    intro u _
    have h1 : HasDerivAt (fun x : ℝ => x - 1 / 2) 1 u := by
      simpa using (hasDerivAt_id u).sub_const (1 / 2 : ℝ)
    have h2 := (h1.pow 3).div_const (3 : ℝ)
    refine h2.congr_deriv ?_
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun u : ℝ => (u - 1 / 2) ^ 2).intervalIntegrable 0 1)]
  norm_num

private lemma integral_sub_half_mul_sin {k : ℕ} (hk : 1 ≤ k) :
    ∫ u in (0 : ℝ)..1, (u - 1 / 2) * Real.sin (2 * Real.pi * (k : ℝ) * u) =
    -(1 / (2 * Real.pi * (k : ℝ))) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hk)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  let c : ℝ := 2 * Real.pi * (k : ℝ)
  have hc0 : c ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hpi) hk0
  let F : ℝ → ℝ := fun u =>
    -(u - 1 / 2) * Real.cos (c * u) / c + Real.sin (c * u) / c ^ 2
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F ((u - 1 / 2) * Real.sin (c * u)) u := by
    intro u _
    have hlin : HasDerivAt (fun x : ℝ => c * x) c u := by
      simpa using (hasDerivAt_id u).const_mul c
    have h1 : HasDerivAt (fun x : ℝ => -(x - 1 / 2)) (-1) u :=
      ((hasDerivAt_id u).sub_const (1 / 2 : ℝ)).neg
    have h2 : HasDerivAt (fun x : ℝ => Real.cos (c * x)) (-Real.sin (c * u) * c) u :=
      (Real.hasDerivAt_cos (c * u)).comp u hlin
    have h3 : HasDerivAt (fun x : ℝ => Real.sin (c * x)) (Real.cos (c * u) * c) u :=
      (Real.hasDerivAt_sin (c * u)).comp u hlin
    have hF := ((h1.mul h2).div_const c).add (h3.div_const (c ^ 2))
    refine hF.congr_deriv ?_
    field_simp [hc0]
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun u => (u - 1 / 2) * Real.sin (c * u)).intervalIntegrable 0 1)
  have hcos1 : Real.cos (c * 1) = 1 := by
    dsimp only [c]
    have : 2 * Real.pi * (k : ℝ) * 1 = (k : ℝ) * (2 * Real.pi) := by ring
    rw [this, Real.cos_nat_mul_two_pi]
  have hsin1 : Real.sin (c * 1) = 0 := by
    dsimp only [c]
    have : 2 * Real.pi * (k : ℝ) * 1 = 0 + ((k : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
    rw [this, Real.sin_add_int_mul_two_pi, Real.sin_zero]
  have hF1 : F 1 = -(1 / (2 * c)) := by
    dsimp only [F]; rw [hcos1, hsin1]; ring
  have hF0 : F 0 = 1 / (2 * c) := by
    dsimp only [F]; simp [mul_zero, Real.cos_zero, Real.sin_zero]; ring
  rw [hF1, hF0] at hftc
  calc ∫ u in (0 : ℝ)..1, (u - 1 / 2) * Real.sin (2 * Real.pi * (k : ℝ) * u)
      = -(1 / (2 * c)) - 1 / (2 * c) := hftc
    _ = -(1 / (2 * Real.pi * (k : ℝ))) := by dsimp only [c]; ring

private lemma integral_sin_sq {k : ℕ} (hk : 1 ≤ k) :
    ∫ u in (0 : ℝ)..1, Real.sin (2 * Real.pi * (k : ℝ) * u) ^ 2 = 1 / 2 := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hk)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  let c : ℝ := 2 * Real.pi * (k : ℝ)
  have hc0 : c ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hpi) hk0
  let F : ℝ → ℝ := fun u => u / 2 - Real.sin (2 * c * u) / (4 * c)
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (Real.sin (c * u) ^ 2) u := by
    intro u _
    have h1 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) u := by
      simpa using (hasDerivAt_id u).div_const (2 : ℝ)
    have hlin : HasDerivAt (fun x : ℝ => 2 * c * x) (2 * c) u := by
      simpa using (hasDerivAt_id u).const_mul (2 * c)
    have h2 : HasDerivAt (fun x : ℝ => Real.sin (2 * c * x) / (4 * c))
        (Real.cos (2 * c * u) * (2 * c) / (4 * c)) u :=
      ((Real.hasDerivAt_sin (2 * c * u)).comp u hlin).div_const (4 * c)
    have hF := h1.sub h2
    refine hF.congr_deriv ?_
    have hcos : Real.cos (2 * c * u) = 1 - 2 * Real.sin (c * u) ^ 2 := by
      have : 2 * c * u = 2 * (c * u) := by ring
      rw [this, Real.cos_two_mul']
      have hsc := Real.sin_sq_add_cos_sq (c * u)
      linarith
    rw [hcos]
    field_simp [hc0]
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun u => Real.sin (c * u) ^ 2).intervalIntegrable 0 1)
  have hsin1 : Real.sin (2 * c * 1) = 0 := by
    dsimp only [c]
    have : 2 * (2 * Real.pi * (k : ℝ)) * 1 = 0 + (((2 * k : ℕ) : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast; ring
    rw [this, Real.sin_add_int_mul_two_pi, Real.sin_zero]
  have hF1 : F 1 = 1 / 2 := by dsimp only [F]; rw [hsin1]; ring
  have hF0 : F 0 = 0 := by dsimp only [F]; simp
  rw [hF1, hF0, sub_zero] at hftc
  exact hftc

private lemma integral_sin_mul_sin_ne {j k : ℕ} (hjk : j ≠ k) :
    ∫ u in (0 : ℝ)..1,
      Real.sin (2 * Real.pi * (j : ℝ) * u) * Real.sin (2 * Real.pi * (k : ℝ) * u) = 0 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hd_ne : ((j : ℤ) - (k : ℤ) : ℝ) ≠ 0 := by
    have : (j : ℤ) - (k : ℤ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hjk)
    exact_mod_cast this
  have hs_ne : ((j : ℤ) + (k : ℤ) : ℝ) ≠ 0 := by
    have : j + k ≠ 0 := by omega
    have hpos : (0 : ℝ) < (j : ℝ) + (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero this
    have heq : ((j : ℤ) + (k : ℤ) : ℝ) = (j : ℝ) + (k : ℝ) := by push_cast; ring
    rw [heq]; exact hpos.ne'
  let a : ℝ := 2 * Real.pi * ((j : ℤ) - (k : ℤ) : ℝ)
  let b : ℝ := 2 * Real.pi * ((j : ℤ) + (k : ℤ) : ℝ)
  have ha0 : a ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hpi) hd_ne
  have hb0 : b ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hpi) hs_ne
  let F : ℝ → ℝ := fun u => Real.sin (a * u) / (2 * a) - Real.sin (b * u) / (2 * b)
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F (Real.sin (2 * Real.pi * (j : ℝ) * u) * Real.sin (2 * Real.pi * (k : ℝ) * u)) u := by
    intro u _
    have h1 : HasDerivAt (fun x : ℝ => Real.sin (a * x) / (2 * a))
        (Real.cos (a * u) * a / (2 * a)) u :=
      ((Real.hasDerivAt_sin (a * u)).comp u (by simpa using (hasDerivAt_id u).const_mul a)).div_const _
    have h2 : HasDerivAt (fun x : ℝ => Real.sin (b * x) / (2 * b))
        (Real.cos (b * u) * b / (2 * b)) u :=
      ((Real.hasDerivAt_sin (b * u)).comp u (by simpa using (hasDerivAt_id u).const_mul b)).div_const _
    have hF := h1.sub h2
    refine hF.congr_deriv ?_
    have hprod :
        Real.sin (2 * Real.pi * (j : ℝ) * u) * Real.sin (2 * Real.pi * (k : ℝ) * u) =
        (Real.cos (2 * Real.pi * (j : ℝ) * u - 2 * Real.pi * (k : ℝ) * u) -
         Real.cos (2 * Real.pi * (j : ℝ) * u + 2 * Real.pi * (k : ℝ) * u)) / 2 := by
      rw [Real.cos_sub, Real.cos_add]
      ring
    have hdiff : 2 * Real.pi * (j : ℝ) * u - 2 * Real.pi * (k : ℝ) * u = a * u := by
      dsimp only [a]; push_cast; ring
    have hsum : 2 * Real.pi * (j : ℝ) * u + 2 * Real.pi * (k : ℝ) * u = b * u := by
      dsimp only [b]; push_cast; ring
    rw [hdiff, hsum] at hprod
    rw [hprod]
    field_simp [ha0, hb0]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun u =>
      Real.sin (2 * Real.pi * (j : ℝ) * u) * Real.sin (2 * Real.pi * (k : ℝ) * u)).intervalIntegrable 0 1)
  have hsin_a : Real.sin (a * 1) = 0 := by
    dsimp only [a]
    have : 2 * Real.pi * ((j : ℤ) - (k : ℤ) : ℝ) * 1 =
        0 + (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
    rw [this, Real.sin_add_int_mul_two_pi, Real.sin_zero]
  have hsin_b : Real.sin (b * 1) = 0 := by
    dsimp only [b]
    have : 2 * Real.pi * ((j : ℤ) + (k : ℤ) : ℝ) * 1 =
        0 + (((j : ℤ) + (k : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
    rw [this, Real.sin_add_int_mul_two_pi, Real.sin_zero]
  have hF1 : F 1 = 0 := by dsimp only [F]; rw [hsin_a, hsin_b]; ring
  have hF0 : F 0 = 0 := by dsimp only [F]; simp
  rw [hF1, hF0, sub_zero] at hftc
  exact hftc

private lemma part2_l2_identity (N : ℕ) :
    ∫ u in (0 : ℝ)..1, ‖(sawtooth u : ℂ) - sawtoothPartialSum N u‖ ^ 2 =
    1 / 12 - ∑ k ∈ Finset.Icc 1 N, 1 / (2 * Real.pi ^ 2 * (k : ℝ) ^ 2) := by
  have hae : ∀ᵐ u ∂volume, u ∈ Set.uIoc (0 : ℝ) 1 →
      ‖(sawtooth u : ℂ) - sawtoothPartialSum N u‖ ^ 2 =
      ((u - 1 / 2) - sawtoothPartialSumReal N u) ^ 2 := by
    have hne : ∀ᵐ u ∂volume, u ≠ (1 : ℝ) := by
      rw [ae_iff]
      have : {u : ℝ | ¬ u ≠ (1 : ℝ)} = {(1 : ℝ)} := by ext u; simp
      rw [this, Real.volume_singleton]
    filter_upwards [hne] with u hu hmem
    rw [Set.uIoc_of_le zero_le_one] at hmem
    rw [sawtoothPartialSum_eq_ofReal, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
    have hlt : u < ((1 : ℤ) : ℝ) := by push_cast; exact lt_of_le_of_ne hmem.2 hu
    have hs := sawtooth_eq_on_Ico 1 (by push_cast; linarith [hmem.1]) hlt
    rw [hs]; push_cast; ring_nf
  rw [intervalIntegral.integral_congr_ae hae]
  let c : ℕ → ℝ := fun k => 1 / (Real.pi * (k : ℝ))
  let s : ℕ → ℝ → ℝ := fun k u => Real.sin (2 * Real.pi * (k : ℝ) * u)
  have hexpand : ∀ u : ℝ,
      ((u - 1 / 2) - sawtoothPartialSumReal N u) ^ 2 =
      (u - 1 / 2) ^ 2 +
      2 * (∑ k ∈ Finset.Icc 1 N, c k * ((u - 1 / 2) * s k u)) +
      ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N, (c j * c k) * (s j u * s k u) := by
    intro u
    have hS : sawtoothPartialSumReal N u = -(∑ k ∈ Finset.Icc 1 N, c k * s k u) := by
      unfold sawtoothPartialSumReal
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [c, s]; ring
    rw [hS, sub_neg_eq_add]
    have hsq : (∑ k ∈ Finset.Icc 1 N, c k * s k u) ^ 2 =
        ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N, (c j * c k) * (s j u * s k u) := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hcross : 2 * (u - 1 / 2) * (∑ k ∈ Finset.Icc 1 N, c k * s k u) =
        2 * ∑ k ∈ Finset.Icc 1 N, c k * ((u - 1 / 2) * s k u) := by
      rw [mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => by ring
    calc ((u - 1 / 2) + ∑ k ∈ Finset.Icc 1 N, c k * s k u) ^ 2
        = (u - 1 / 2) ^ 2 + 2 * (u - 1 / 2) * (∑ k ∈ Finset.Icc 1 N, c k * s k u) +
          (∑ k ∈ Finset.Icc 1 N, c k * s k u) ^ 2 := by ring
      _ = _ := by rw [hcross, hsq]
  simp_rw [hexpand]
  have hint1 : IntervalIntegrable (fun u : ℝ => (u - 1 / 2) ^ 2) volume 0 1 :=
    (by fun_prop : Continuous _).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable
      (fun u : ℝ => 2 * ∑ k ∈ Finset.Icc 1 N, c k * ((u - 1 / 2) * s k u)) volume 0 1 :=
    (by fun_prop : Continuous _).intervalIntegrable 0 1
  have hint3 : IntervalIntegrable
      (fun u : ℝ => ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N, (c j * c k) * (s j u * s k u))
      volume 0 1 :=
    (by fun_prop : Continuous _).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add (hint1.add hint2) hint3,
    intervalIntegral.integral_add hint1 hint2,
    integral_sub_half_sq, intervalIntegral.integral_const_mul]
  have hterm2 :
      ∫ u in (0 : ℝ)..1, ∑ k ∈ Finset.Icc 1 N, c k * ((u - 1 / 2) * s k u) =
      ∑ k ∈ Finset.Icc 1 N, -(1 / (2 * Real.pi ^ 2 * (k : ℝ) ^ 2)) := by
    rw [intervalIntegral.integral_finsetSum fun k _ =>
      (by fun_prop : Continuous _).intervalIntegrable 0 1]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [intervalIntegral.integral_const_mul,
      integral_sub_half_mul_sin (Finset.mem_Icc.mp hk).1]
    dsimp only [c]
    ring
  have hterm3 :
      ∫ u in (0 : ℝ)..1,
        ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N, (c j * c k) * (s j u * s k u) =
      ∑ k ∈ Finset.Icc 1 N, 1 / (2 * Real.pi ^ 2 * (k : ℝ) ^ 2) := by
    rw [intervalIntegral.integral_finsetSum fun j _ =>
      (by fun_prop : Continuous _).intervalIntegrable 0 1]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [intervalIntegral.integral_finsetSum fun k _ =>
      (by fun_prop : Continuous _).intervalIntegrable 0 1]
    have hinner : ∀ k ∈ Finset.Icc 1 N,
        ∫ u in (0 : ℝ)..1, (c j * c k) * (s j u * s k u) =
        if k = j then 1 / (2 * Real.pi ^ 2 * (j : ℝ) ^ 2) else 0 := by
      intro k _
      rw [intervalIntegral.integral_const_mul]
      split_ifs with hkj
      · subst hkj
        have hsq : (fun u => s k u * s k u) = (fun u => s k u ^ 2) := by ext u; ring
        rw [hsq, integral_sin_sq (Finset.mem_Icc.mp hj).1]
        dsimp only [c]; ring
      · rw [integral_sin_mul_sin_ne (Ne.symm hkj), mul_zero]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' (Finset.Icc 1 N) j, if_pos hj]
  rw [hterm2, hterm3, Finset.mul_sum]
  have hcomb :
      (∑ k ∈ Finset.Icc 1 N, 2 * -(1 / (2 * Real.pi ^ 2 * (k : ℝ) ^ 2))) +
      ∑ k ∈ Finset.Icc 1 N, 1 / (2 * Real.pi ^ 2 * (k : ℝ) ^ 2) =
      -(∑ k ∈ Finset.Icc 1 N, 1 / (2 * Real.pi ^ 2 * (k : ℝ) ^ 2)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [add_assoc, hcomb]
  ring

private lemma sum_Icc_zeta_eq_range (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ^ 2 =
    ∑ k ∈ Finset.range (N + 1), (1 : ℝ) / (k : ℝ) ^ 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ← ih]
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : N + 1 ∉ Finset.Icc 1 N := by simp
    rw [hIcc, Finset.sum_insert hnot, add_comm]

private lemma part2_l2_tendsto_zero :
    Tendsto
      (fun N : ℕ => ∫ u in (0 : ℝ)..1, ‖(sawtooth u : ℂ) - sawtoothPartialSum N u‖ ^ 2)
      atTop (nhds 0) := by
  simp_rw [part2_l2_identity]
  have hzeta : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range (N + 1), (1 : ℝ) / (k : ℝ) ^ 2)
      atTop (nhds (Real.pi ^ 2 / 6)) :=
    (hasSum_zeta_two.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  have hscaled : Tendsto
      (fun N : ℕ => ∑ k ∈ Finset.Icc 1 N, 1 / (2 * Real.pi ^ 2 * (k : ℝ) ^ 2))
      atTop (nhds (1 / 12)) := by
    have heq : ∀ N : ℕ,
        ∑ k ∈ Finset.Icc 1 N, 1 / (2 * Real.pi ^ 2 * (k : ℝ) ^ 2) =
        (1 / (2 * Real.pi ^ 2)) * ∑ k ∈ Finset.range (N + 1), (1 : ℝ) / (k : ℝ) ^ 2 := by
      intro N
      rw [← sum_Icc_zeta_eq_range N, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    simp_rw [heq]
    have h := hzeta.const_mul (1 / (2 * Real.pi ^ 2))
    have hval : 1 / (2 * Real.pi ^ 2) * (Real.pi ^ 2 / 6) = 1 / 12 := by
      field_simp [Real.pi_ne_zero]
      ring
    rwa [hval] at h
  simpa using (tendsto_const_nhds (x := (1 / 12 : ℝ))).sub hscaled

private lemma integral_unit_shift_l2 (N : ℕ) (m : ℤ) :
    ∫ u in (m : ℝ)..((m : ℝ) + 1), ‖(sawtooth u : ℂ) - sawtoothPartialSum N u‖ ^ 2 =
    ∫ u in (0 : ℝ)..1, ‖(sawtooth u : ℂ) - sawtoothPartialSum N u‖ ^ 2 := by
  have hshift := intervalIntegral.integral_comp_add_right
    (fun u => ‖(sawtooth u : ℂ) - sawtoothPartialSum N u‖ ^ 2) (m : ℝ) (a := (0 : ℝ)) (b := 1)
  simp only [zero_add] at hshift
  rw [add_comm (1 : ℝ) (m : ℝ)] at hshift
  rw [← hshift]
  refine intervalIntegral.integral_congr fun u _ => ?_
  rw [sawtoothPartialSum_eq_ofReal, sawtoothPartialSum_eq_ofReal,
    sawtooth_add_int u m, sawtoothPartialSumReal_add_int N u m]

private lemma intervalIntegrable_sawtooth_diff_sq (N : ℕ) (m : ℤ) :
    IntervalIntegrable (fun u => ‖(sawtooth u : ℂ) - sawtoothPartialSum N u‖ ^ 2)
      volume (m : ℝ) ((m : ℝ) + 1) := by
  have hle : (m : ℝ) ≤ (m : ℝ) + 1 := by linarith
  have hcont : ContinuousOn
      (fun u => ((u - ((m : ℝ) + 1) + 1 / 2) - sawtoothPartialSumReal N u) ^ 2)
      (Set.Icc (m : ℝ) ((m : ℝ) + 1)) := by
    have h1 : Continuous (fun u : ℝ => u - ((m : ℝ) + 1) + 1 / 2) := by fun_prop
    exact ((h1.sub (continuous_sawtoothPartialSumReal N)).pow 2).continuousOn
  have hint : IntervalIntegrable
      (fun u => ((u - ((m : ℝ) + 1) + 1 / 2) - sawtoothPartialSumReal N u) ^ 2)
      volume (m : ℝ) ((m : ℝ) + 1) := hcont.intervalIntegrable_of_Icc hle
  refine hint.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr ?_)
  have hne : ∀ᵐ u ∂volume, u ≠ (m : ℝ) + 1 := by
    rw [ae_iff]
    have : {u : ℝ | ¬ u ≠ (m : ℝ) + 1} = {(m : ℝ) + 1} := by ext u; simp
    rw [this, Real.volume_singleton]
  filter_upwards [hne] with u hu hmem
  rw [Set.uIoc_of_le hle] at hmem
  have hlt : u < ((m + 1 : ℤ) : ℝ) := by
    push_cast; exact lt_of_le_of_ne hmem.2 hu
  have hs := sawtooth_eq_on_Ico (m + 1) (by push_cast; linarith [hmem.1]) hlt
  rw [sawtoothPartialSum_eq_ofReal, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, hs]
  push_cast
  ring_nf

private lemma part2_infinite_poisson (M M' : ℤ) (hM : M ≤ M') (f f' : ℝ → ℝ)
    (hf : ∀ u ∈ Set.Icc (M : ℝ) (M' : ℝ), HasDerivAt f (f' u) u)
    (hf' : ContinuousOn f' (Set.Icc (M : ℝ) (M' : ℝ))) :
    Tendsto
      (fun N : ℕ =>
        (1 / 2 : ℂ) * (e (f M') - e (f M)) +
        ∑ k ∈ Finset.Icc 1 N,
          ((∫ u in (M : ℝ)..(M' : ℝ), e (f u + (k : ℝ) * u)) +
           ∫ u in (M : ℝ)..(M' : ℝ), e (f u - (k : ℝ) * u)))
      atTop
      (nhds ((∑ m ∈ Finset.Ioc M M', e (f m)) - ∫ u in (M : ℝ)..(M' : ℝ), e (f u))) := by
  have hle : (M : ℝ) ≤ (M' : ℝ) := by exact_mod_cast hM
  have hcont_f : ContinuousOn f (Set.Icc (M : ℝ) (M' : ℝ)) := fun u hu =>
    (hf u hu).continuousAt.continuousWithinAt
  have hcont_ef : ContinuousOn (fun u => e (f u)) (Set.Icc (M : ℝ) (M' : ℝ)) :=
    continuous_e.comp_continuousOn hcont_f
  have hEM := (part1_euler_maclaurin M M' hM f f' hf hf').1
  rw [tendsto_iff_norm_sub_tendsto_zero]
  set n : ℕ := (M' - M).toNat
  have hMn : (M : ℝ) + (n : ℝ) = (M' : ℝ) := by
    have : (M : ℤ) + (n : ℤ) = M' := by omega
    exact_mod_cast this
  let a : ℕ → ℝ := fun j => (M : ℝ) + (j : ℝ)
  have ha0 : a 0 = (M : ℝ) := by simp [a]
  have han : a n = (M' : ℝ) := by simpa [a] using hMn
  have hint_saw : IntervalIntegrable
      (fun u => (f' u : ℂ) * e (f u) * (sawtooth u : ℂ)) volume (M : ℝ) (M' : ℝ) := by
    rw [← ha0, ← han]
    refine IntervalIntegrable.trans_iterate fun j hj => ?_
    let m : ℤ := M + (j : ℤ) + 1
    have hm1 : (m : ℝ) - 1 = a j := by dsimp only [m, a]; push_cast; ring
    have hm2 : (m : ℝ) = a (j + 1) := by dsimp only [m, a]; push_cast; ring
    have hsub : Set.Icc ((m : ℝ) - 1) (m : ℝ) ⊆ Set.Icc (M : ℝ) (M' : ℝ) := by
      rw [hm1, hm2]
      intro u hu
      refine ⟨?_, ?_⟩
      · have hMa : (M : ℝ) ≤ a j := by dsimp only [a]; linarith [Nat.cast_nonneg (α := ℝ) j]
        exact hMa.trans hu.1
      · have hle' : a (j + 1) ≤ (M' : ℝ) := by
          rw [← han]; dsimp only [a]
          have : ((j + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hj
          linarith
        exact hu.2.trans hle'
    have h := (unit_interval_euler_maclaurin m
      (fun u hu => hf u (hsub hu)) (hf'.mono hsub)).2.1
    rwa [hm1, hm2] at h
  have hK : ∃ K : ℝ, 0 ≤ K ∧ ∀ u ∈ Set.Icc (M : ℝ) (M' : ℝ), |f' u| ≤ K := by
    have hcomp : IsCompact (Set.Icc (M : ℝ) (M' : ℝ)) := isCompact_Icc
    have hbdd := hcomp.exists_bound_of_continuousOn hf'
    obtain ⟨K, hK⟩ := hbdd
    refine ⟨max K 0, le_max_right _ _, fun u hu => ?_⟩
    have := hK u hu
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  obtain ⟨K, hK0, hKf'⟩ := hK
  have hint_l2 : ∀ N : ℕ,
      IntervalIntegrable (fun u => ‖(sawtooth u : ℂ) - sawtoothPartialSum N u‖ ^ 2)
        volume (M : ℝ) (M' : ℝ) ∧
      ∫ u in (M : ℝ)..(M' : ℝ), ‖(sawtooth u : ℂ) - sawtoothPartialSum N u‖ ^ 2 =
        (n : ℝ) * ∫ u in (0 : ℝ)..1, ‖(sawtooth u : ℂ) - sawtoothPartialSum N u‖ ^ 2 := by
    intro N
    have hunit : ∀ j < n,
        IntervalIntegrable (fun u => ‖(sawtooth u : ℂ) - sawtoothPartialSum N u‖ ^ 2)
          volume (a j) (a (j + 1)) ∧
        ∫ u in a j..a (j + 1), ‖(sawtooth u : ℂ) - sawtoothPartialSum N u‖ ^ 2 =
          ∫ u in (0 : ℝ)..1, ‖(sawtooth u : ℂ) - sawtoothPartialSum N u‖ ^ 2 := by
      intro j _
      let m : ℤ := M + (j : ℤ)
      have hm1 : (m : ℝ) = a j := by dsimp only [m, a]; push_cast; ring
      have hm2 : (m : ℝ) + 1 = a (j + 1) := by dsimp only [m, a]; push_cast; ring
      rw [← hm1, ← hm2]
      exact ⟨intervalIntegrable_sawtooth_diff_sq N m, integral_unit_shift_l2 N m⟩
    refine ⟨?_, ?_⟩
    · rw [← ha0, ← han]
      exact IntervalIntegrable.trans_iterate fun j hj => (hunit j hj).1
    · rw [← ha0, ← han, ← intervalIntegral.sum_integral_adjacent_intervals fun j hj => (hunit j hj).1]
      have hsum : ∑ j ∈ Finset.range n,
            ∫ u in a j..a (j + 1), ‖(sawtooth u : ℂ) - sawtoothPartialSum N u‖ ^ 2 =
          ∑ _j ∈ Finset.range n,
            ∫ u in (0 : ℝ)..1, ‖(sawtooth u : ℂ) - sawtoothPartialSum N u‖ ^ 2 :=
        Finset.sum_congr rfl fun j hj => (hunit j (Finset.mem_range.mp hj)).2
      rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [Metric.tendsto_atTop]
  intro ε hε
  let C : ℝ := 2 * Real.pi * K * (n : ℝ) + 1
  have hC_pos : 0 < C := by positivity
  let δ : ℝ := ε / (2 * C)
  have hδ_pos : 0 < δ := by positivity
  have hlim := Metric.tendsto_atTop.mp part2_l2_tendsto_zero (2 * δ ^ 2) (by positivity)
  obtain ⟨N₀, hN₀⟩ := hlim
  refine ⟨N₀, fun N hN => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have htrunc := part2_truncated_poisson M M' hM N f f' hf hf'
  have hint_part : IntervalIntegrable
      (fun u => (f' u : ℂ) * e (f u) * sawtoothPartialSum N u) volume (M : ℝ) (M' : ℝ) := by
    have hcont : ContinuousOn (fun u => (f' u : ℂ) * e (f u) * sawtoothPartialSum N u)
        (Set.Icc (M : ℝ) (M' : ℝ)) := by
      have h1 : ContinuousOn (fun u => (f' u : ℂ)) (Set.Icc (M : ℝ) (M' : ℝ)) :=
        Complex.continuous_ofReal.comp_continuousOn hf'
      have h2 : Continuous (sawtoothPartialSum N) := by
        have heq : sawtoothPartialSum N = fun u => (sawtoothPartialSumReal N u : ℂ) :=
          funext (sawtoothPartialSum_eq_ofReal N)
        rw [heq]
        exact Complex.continuous_ofReal.comp (continuous_sawtoothPartialSumReal N)
      exact (h1.mul hcont_ef).mul h2.continuousOn
    exact hcont.intervalIntegrable_of_Icc hle
  have hsub_eq :
      (1 / 2 : ℂ) * (e (f M') - e (f M)) +
        ∑ k ∈ Finset.Icc 1 N,
          ((∫ u in (M : ℝ)..(M' : ℝ), e (f u + (k : ℝ) * u)) +
           ∫ u in (M : ℝ)..(M' : ℝ), e (f u - (k : ℝ) * u)) -
      ((∑ m ∈ Finset.Ioc M M', e (f m)) - ∫ u in (M : ℝ)..(M' : ℝ), e (f u)) =
      -(2 * Real.pi * Complex.I *
        ∫ u in (M : ℝ)..(M' : ℝ),
          (f' u : ℂ) * e (f u) * ((sawtooth u : ℂ) - sawtoothPartialSum N u)) := by
    rw [← htrunc, hEM]
    have hdiff_int :
        ∫ u in (M : ℝ)..(M' : ℝ),
          (f' u : ℂ) * e (f u) * ((sawtooth u : ℂ) - sawtoothPartialSum N u) =
        (∫ u in (M : ℝ)..(M' : ℝ), (f' u : ℂ) * e (f u) * (sawtooth u : ℂ)) -
        ∫ u in (M : ℝ)..(M' : ℝ), (f' u : ℂ) * e (f u) * sawtoothPartialSum N u := by
      rw [← intervalIntegral.integral_sub hint_saw hint_part]
      refine intervalIntegral.integral_congr fun u _ => by ring
    rw [hdiff_int]
    ring
  rw [hsub_eq, norm_neg, norm_mul, norm_mul, norm_mul,
    Complex.norm_ofNat,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
  have hdiff_int_ok : IntervalIntegrable
      (fun u => (f' u : ℂ) * e (f u) * ((sawtooth u : ℂ) - sawtoothPartialSum N u))
      volume (M : ℝ) (M' : ℝ) := by
    refine (hint_saw.sub hint_part).congr_ae (Filter.Eventually.of_forall fun u => by ring)
  have hnorm_le :
      ‖∫ u in (M : ℝ)..(M' : ℝ),
        (f' u : ℂ) * e (f u) * ((sawtooth u : ℂ) - sawtoothPartialSum N u)‖ ≤
      ∫ u in (M : ℝ)..(M' : ℝ),
        K * (δ + ‖(sawtooth u : ℂ) - sawtoothPartialSum N u‖ ^ 2 / (4 * δ)) := by
    calc ‖∫ u in (M : ℝ)..(M' : ℝ),
            (f' u : ℂ) * e (f u) * ((sawtooth u : ℂ) - sawtoothPartialSum N u)‖
        ≤ ∫ u in (M : ℝ)..(M' : ℝ),
            ‖(f' u : ℂ) * e (f u) * ((sawtooth u : ℂ) - sawtoothPartialSum N u)‖ :=
          intervalIntegral.norm_integral_le_integral_norm hle
      _ ≤ ∫ u in (M : ℝ)..(M' : ℝ),
            K * (δ + ‖(sawtooth u : ℂ) - sawtoothPartialSum N u‖ ^ 2 / (4 * δ)) := by
          refine intervalIntegral.integral_mono_on hle hdiff_int_ok.norm
            ((intervalIntegrable_const.add ((hint_l2 N).1.div_const (4 * δ))).const_mul K) ?_
          intro u hu
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_e, mul_one]
          have h1 : |f' u| ≤ K := hKf' u hu
          have hamgm : ‖(sawtooth u : ℂ) - sawtoothPartialSum N u‖ ≤
              δ + ‖(sawtooth u : ℂ) - sawtoothPartialSum N u‖ ^ 2 / (4 * δ) := by
            have hsq : 0 ≤ (2 * δ - ‖(sawtooth u : ℂ) - sawtoothPartialSum N u‖) ^ 2 := sq_nonneg _
            have h4δ : 0 < 4 * δ := by positivity
            apply sub_nonneg.mp
            have : δ + ‖(sawtooth u : ℂ) - sawtoothPartialSum N u‖ ^ 2 / (4 * δ) -
                ‖(sawtooth u : ℂ) - sawtoothPartialSum N u‖ =
                (2 * δ - ‖(sawtooth u : ℂ) - sawtoothPartialSum N u‖) ^ 2 / (4 * δ) := by
              field_simp [hδ_pos.ne']
              ring
            rw [this]
            exact div_nonneg hsq h4δ.le
          exact mul_le_mul h1 hamgm (norm_nonneg _) hK0
  have heval :
      ∫ u in (M : ℝ)..(M' : ℝ),
        K * (δ + ‖(sawtooth u : ℂ) - sawtoothPartialSum N u‖ ^ 2 / (4 * δ)) =
      K * (δ * (n : ℝ) +
        (n : ℝ) * (∫ u in (0 : ℝ)..1, ‖(sawtooth u : ℂ) - sawtoothPartialSum N u‖ ^ 2) / (4 * δ)) := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add intervalIntegrable_const ((hint_l2 N).1.div_const (4 * δ)),
      intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_div, (hint_l2 N).2]
    have hsubM : (M' : ℝ) - (M : ℝ) = (n : ℝ) := by linarith
    rw [hsubM]
    ring
  have hl2_small :
      ∫ u in (0 : ℝ)..1, ‖(sawtooth u : ℂ) - sawtoothPartialSum N u‖ ^ 2 < 2 * δ ^ 2 := by
    have hdist := hN₀ N hN
    rw [Real.dist_eq, sub_zero, abs_lt] at hdist
    exact hdist.2
  have hl2_div :
      (∫ u in (0 : ℝ)..1, ‖(sawtooth u : ℂ) - sawtoothPartialSum N u‖ ^ 2) / (4 * δ) ≤ δ / 2 := by
    rw [div_le_iff₀ (by positivity : 0 < 4 * δ)]
    nlinarith
  have hbound :
      2 * Real.pi *
        ‖∫ u in (M : ℝ)..(M' : ℝ),
          (f' u : ℂ) * e (f u) * ((sawtooth u : ℂ) - sawtoothPartialSum N u)‖ ≤
      2 * Real.pi * K * (n : ℝ) * (3 / 2 * δ) := by
    have h1 := mul_le_mul_of_nonneg_left (hnorm_le.trans_eq heval) (by positivity : 0 ≤ 2 * Real.pi)
    have h2 : δ * (n : ℝ) +
        (n : ℝ) * (∫ u in (0 : ℝ)..1, ‖(sawtooth u : ℂ) - sawtoothPartialSum N u‖ ^ 2) / (4 * δ) ≤
        (n : ℝ) * (3 / 2 * δ) := by
      have : (n : ℝ) * (∫ u in (0 : ℝ)..1, ‖(sawtooth u : ℂ) - sawtoothPartialSum N u‖ ^ 2) / (4 * δ) =
          (n : ℝ) * ((∫ u in (0 : ℝ)..1, ‖(sawtooth u : ℂ) - sawtoothPartialSum N u‖ ^ 2) / (4 * δ)) := by
        ring
      rw [this]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have h3 : 2 * Real.pi * (K * (δ * (n : ℝ) +
        (n : ℝ) * (∫ u in (0 : ℝ)..1, ‖(sawtooth u : ℂ) - sawtoothPartialSum N u‖ ^ 2) / (4 * δ))) ≤
        2 * Real.pi * (K * ((n : ℝ) * (3 / 2 * δ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hK0) (by positivity)
    calc 2 * Real.pi *
          ‖∫ u in (M : ℝ)..(M' : ℝ),
            (f' u : ℂ) * e (f u) * ((sawtooth u : ℂ) - sawtoothPartialSum N u)‖
        ≤ 2 * Real.pi * (K * ((n : ℝ) * (3 / 2 * δ))) := h1.trans h3
      _ = 2 * Real.pi * K * (n : ℝ) * (3 / 2 * δ) := by ring
  have hfinal : 2 * Real.pi * K * (n : ℝ) * (3 / 2 * δ) < ε := by
    have hleC : 2 * Real.pi * K * (n : ℝ) < C := by dsimp only [C]; linarith
    have h1 : 2 * Real.pi * K * (n : ℝ) * (3 / 2 * δ) < C * (3 / 2 * δ) :=
      mul_lt_mul_of_pos_right hleC (by positivity)
    have h2 : C * (3 / 2 * δ) = 3 / 4 * ε := by
      dsimp only [δ]
      field_simp [hC_pos.ne']
      ring
    linarith
  exact lt_of_le_of_lt hbound hfinal

/-! ### Section 4: Part 3 — First-derivative oscillatory bound & paired-mode cancellation -/

private lemma oscillatory_ibp_identity {a b : ℝ} (hab : a ≤ b) {g g' g'' : ℝ → ℝ}
    (hg : ∀ u ∈ Set.Icc a b, HasDerivAt g (g' u) u)
    (hg' : ∀ u ∈ Set.Icc a b, HasDerivAt g' (g'' u) u)
    (hg'' : ContinuousOn g'' (Set.Icc a b))
    (hne : ∀ u ∈ Set.Icc a b, g' u ≠ 0) :
    ∫ u in a..b, e (g u) =
      e (g b) / (2 * Real.pi * Complex.I * (g' b : ℂ)) -
      e (g a) / (2 * Real.pi * Complex.I * (g' a : ℂ)) +
      (1 / (2 * Real.pi * Complex.I)) *
        ∫ u in a..b, e (g u) * ((g'' u / (g' u) ^ 2 : ℝ) : ℂ) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hcont_g : ContinuousOn g (Set.Icc a b) := fun u hu => (hg u hu).continuousAt.continuousWithinAt
  have hcont_g' : ContinuousOn g' (Set.Icc a b) := fun u hu => (hg' u hu).continuousAt.continuousWithinAt
  have hcont_eg : ContinuousOn (fun u => e (g u)) (Set.Icc a b) :=
    continuous_e.comp_continuousOn hcont_g
  let H : ℝ → ℂ := fun u => e (g u) / (2 * Real.pi * Complex.I * (g' u : ℂ))
  have hH_deriv : ∀ u ∈ Set.uIcc a b,
      HasDerivAt H
        (e (g u) - (1 / (2 * Real.pi * Complex.I)) * (e (g u) * ((g'' u / (g' u) ^ 2 : ℝ) : ℂ))) u := by
    intro u hu
    rw [Set.uIcc_of_le hab] at hu
    have h1 := hasDerivAt_e_comp (hg u hu)
    have h2 : HasDerivAt (fun x : ℝ => 2 * Real.pi * Complex.I * (g' x : ℂ))
        (2 * Real.pi * Complex.I * (g'' u : ℂ)) u :=
      (hg' u hu).ofReal_comp.const_mul (2 * Real.pi * Complex.I)
    have hgu0 : (g' u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hne u hu)
    have hden0 : 2 * (Real.pi : ℂ) * Complex.I * (g' u : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero) hgu0
    have hdiv := h1.div h2 hden0
    refine hdiv.congr_deriv ?_
    push_cast
    field_simp [hpi, Complex.I_ne_zero, hgu0]
  have hint_eg : IntervalIntegrable (fun u => e (g u)) volume a b :=
    hcont_eg.intervalIntegrable_of_Icc hab
  have hint_rem : IntervalIntegrable
      (fun u => e (g u) * ((g'' u / (g' u) ^ 2 : ℝ) : ℂ)) volume a b := by
    have hcont_r : ContinuousOn (fun u => g'' u / (g' u) ^ 2) (Set.Icc a b) :=
      hg''.div (hcont_g'.pow 2) (fun u hu => pow_ne_zero 2 (hne u hu))
    exact (hcont_eg.mul (Complex.continuous_ofReal.comp_continuousOn hcont_r)).intervalIntegrable_of_Icc hab
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hH_deriv
    (hint_eg.sub (hint_rem.const_mul _))
  rw [intervalIntegral.integral_sub hint_eg (hint_rem.const_mul _),
    intervalIntegral.integral_const_mul] at hftc
  linear_combination hftc

private lemma constant_sign_of_ne_zero {a b : ℝ} (hab : a ≤ b) {g' : ℝ → ℝ}
    (hcont : ContinuousOn g' (Set.Icc a b)) (hne : ∀ u ∈ Set.Icc a b, g' u ≠ 0) :
    (0 < g' a ∧ 0 < g' b) ∨ (g' a < 0 ∧ g' b < 0) := by
  have ha0 := hne a ⟨le_rfl, hab⟩
  have hb0 := hne b ⟨hab, le_rfl⟩
  rcases lt_or_gt_of_ne ha0 with ha_neg | ha_pos
  · rcases lt_or_gt_of_ne hb0 with hb_neg | hb_pos
    · exact Or.inr ⟨ha_neg, hb_neg⟩
    · exfalso
      have h0 : (0 : ℝ) ∈ Set.Icc (g' a) (g' b) := ⟨ha_neg.le, hb_pos.le⟩
      obtain ⟨c, hc, hgc⟩ := intermediate_value_Icc hab hcont h0
      exact hne c hc hgc
  · rcases lt_or_gt_of_ne hb0 with hb_neg | hb_pos
    · exfalso
      have h0 : (0 : ℝ) ∈ Set.Icc (g' b) (g' a) := ⟨hb_neg.le, ha_pos.le⟩
      obtain ⟨c, hc, hgc⟩ := intermediate_value_Icc' hab hcont h0
      exact hne c hc hgc
    · exact Or.inl ⟨ha_pos, hb_pos⟩

private lemma part3_first_deriv_bound (a b lam : ℝ) (hab : a ≤ b) (hlam : 0 < lam)
    (g g' g'' : ℝ → ℝ)
    (hg : ∀ u ∈ Set.Icc a b, HasDerivAt g (g' u) u)
    (hg' : ∀ u ∈ Set.Icc a b, HasDerivAt g' (g'' u) u)
    (hg'' : ContinuousOn g'' (Set.Icc a b))
    (hmono : (∀ u ∈ Set.Icc a b, 0 ≤ g'' u) ∨ (∀ u ∈ Set.Icc a b, g'' u ≤ 0))
    (hbd : ∀ u ∈ Set.Icc a b, lam ≤ |g' u|) :
    ‖∫ u in a..b, e (g u)‖ ≤ 1 / (Real.pi * lam) := by
  have hne : ∀ u ∈ Set.Icc a b, g' u ≠ 0 := fun u hu => by
    have := hbd u hu
    intro h0; rw [h0, abs_zero] at this; linarith
  have hcont_g : ContinuousOn g (Set.Icc a b) := fun u hu => (hg u hu).continuousAt.continuousWithinAt
  have hcont_g' : ContinuousOn g' (Set.Icc a b) := fun u hu => (hg' u hu).continuousAt.continuousWithinAt
  have hibp := oscillatory_ibp_identity hab hg hg' hg'' hne
  rw [hibp]
  have hcont_rat : ContinuousOn (fun u => g'' u / (g' u) ^ 2) (Set.Icc a b) :=
    hg''.div (hcont_g'.pow 2) (fun u hu => pow_ne_zero 2 (hne u hu))
  have hint_rat : IntervalIntegrable (fun u => g'' u / (g' u) ^ 2) volume a b :=
    hcont_rat.intervalIntegrable_of_Icc hab
  have hftc_inv : ∫ u in a..b, g'' u / (g' u) ^ 2 = (g' a)⁻¹ - (g' b)⁻¹ := by
    have hderiv : ∀ u ∈ Set.uIcc a b, HasDerivAt (fun x => -(g' x)⁻¹) (g'' u / (g' u) ^ 2) u := by
      intro u hu
      rw [Set.uIcc_of_le hab] at hu
      have h := ((hg' u hu).inv (hne u hu)).neg
      refine h.congr_deriv ?_
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_rat]
    ring
  have habs_int : ∫ u in a..b, |g'' u / (g' u) ^ 2| = |(g' a)⁻¹ - (g' b)⁻¹| := by
    rcases hmono with hpos | hneg
    · have heq : ∫ u in a..b, |g'' u / (g' u) ^ 2| = ∫ u in a..b, g'' u / (g' u) ^ 2 := by
        refine intervalIntegral.integral_congr fun u hu => ?_
        rw [Set.uIcc_of_le hab] at hu
        exact abs_of_nonneg (div_nonneg (hpos u hu) (sq_nonneg _))
      have hnn : 0 ≤ ∫ u in a..b, g'' u / (g' u) ^ 2 :=
        intervalIntegral.integral_nonneg hab fun u hu => div_nonneg (hpos u hu) (sq_nonneg _)
      rw [heq, hftc_inv]
      rw [hftc_inv] at hnn
      exact (abs_of_nonneg hnn).symm
    · have heq : ∫ u in a..b, |g'' u / (g' u) ^ 2| = -(∫ u in a..b, g'' u / (g' u) ^ 2) := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun u hu => ?_
        rw [Set.uIcc_of_le hab] at hu
        exact abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (hneg u hu) (sq_nonneg _))
      have hnp : ∫ u in a..b, g'' u / (g' u) ^ 2 ≤ 0 := by
        have hpos' : 0 ≤ -(∫ u in a..b, g'' u / (g' u) ^ 2) := by
          rw [← intervalIntegral.integral_neg]
          exact intervalIntegral.integral_nonneg hab fun u hu =>
            neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg (hneg u hu) (sq_nonneg _))
        linarith
      rw [heq, hftc_inv]
      rw [hftc_inv] at hnp
      exact (abs_of_nonpos hnp).symm
  have hnorm_rem :
      ‖(1 / (2 * Real.pi * Complex.I)) *
        ∫ u in a..b, e (g u) * ((g'' u / (g' u) ^ 2 : ℝ) : ℂ)‖ ≤
      |(g' a)⁻¹ - (g' b)⁻¹| / (2 * Real.pi) := by
    rw [norm_mul, norm_div, norm_one, norm_mul, norm_mul,
      Complex.norm_ofNat,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
    have h1 : ‖∫ u in a..b, e (g u) * ((g'' u / (g' u) ^ 2 : ℝ) : ℂ)‖ ≤
        ∫ u in a..b, ‖e (g u) * ((g'' u / (g' u) ^ 2 : ℝ) : ℂ)‖ :=
      intervalIntegral.norm_integral_le_integral_norm hab
    have h2 : ∫ u in a..b, ‖e (g u) * ((g'' u / (g' u) ^ 2 : ℝ) : ℂ)‖ =
        ∫ u in a..b, |g'' u / (g' u) ^ 2| := by
      refine intervalIntegral.integral_congr fun u _ => ?_
      rw [norm_mul, norm_e, one_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [h2, habs_int] at h1
    rw [one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right h1 (by positivity)
  have hnorm_bdry : ∀ u,
      ‖e (g u) / (2 * Real.pi * Complex.I * (g' u : ℂ))‖ =
      |g' u|⁻¹ / (2 * Real.pi) := by
    intro u
    rw [norm_div, norm_e, norm_mul, norm_mul, norm_mul,
      Complex.norm_ofNat,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
    field_simp [Real.pi_ne_zero]
  have hsame : |(g' a)⁻¹ - (g' b)⁻¹| = abs (|g' a|⁻¹ - |g' b|⁻¹) := by
    rcases constant_sign_of_ne_zero hab hcont_g' hne with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [abs_of_pos ha, abs_of_pos hb]
    · rw [abs_of_neg ha, abs_of_neg hb, inv_neg, inv_neg]
      have : -((g' a)⁻¹) - -((g' b)⁻¹) = -((g' a)⁻¹ - (g' b)⁻¹) := by ring
      rw [this, abs_neg]
  have ha_le : |g' a|⁻¹ ≤ lam⁻¹ := inv_anti₀ hlam (hbd a ⟨le_rfl, hab⟩)
  have hb_le : |g' b|⁻¹ ≤ lam⁻¹ := inv_anti₀ hlam (hbd b ⟨hab, le_rfl⟩)
  have htri :
      ‖e (g b) / (2 * Real.pi * Complex.I * (g' b : ℂ)) -
        e (g a) / (2 * Real.pi * Complex.I * (g' a : ℂ)) +
        (1 / (2 * Real.pi * Complex.I)) *
          ∫ u in a..b, e (g u) * ((g'' u / (g' u) ^ 2 : ℝ) : ℂ)‖ ≤
      (|g' b|⁻¹ + |g' a|⁻¹ + abs (|g' a|⁻¹ - |g' b|⁻¹)) / (2 * Real.pi) := by
    calc ‖e (g b) / (2 * Real.pi * Complex.I * (g' b : ℂ)) -
            e (g a) / (2 * Real.pi * Complex.I * (g' a : ℂ)) +
            (1 / (2 * Real.pi * Complex.I)) *
              ∫ u in a..b, e (g u) * ((g'' u / (g' u) ^ 2 : ℝ) : ℂ)‖
        ≤ ‖e (g b) / (2 * Real.pi * Complex.I * (g' b : ℂ)) -
            e (g a) / (2 * Real.pi * Complex.I * (g' a : ℂ))‖ +
          ‖(1 / (2 * Real.pi * Complex.I)) *
            ∫ u in a..b, e (g u) * ((g'' u / (g' u) ^ 2 : ℝ) : ℂ)‖ := norm_add_le _ _
      _ ≤ (‖e (g b) / (2 * Real.pi * Complex.I * (g' b : ℂ))‖ +
            ‖e (g a) / (2 * Real.pi * Complex.I * (g' a : ℂ))‖) +
          |(g' a)⁻¹ - (g' b)⁻¹| / (2 * Real.pi) := add_le_add (norm_sub_le _ _) hnorm_rem
      _ = (|g' b|⁻¹ + |g' a|⁻¹ + abs (|g' a|⁻¹ - |g' b|⁻¹)) / (2 * Real.pi) := by
          rw [hnorm_bdry b, hnorm_bdry a, hsame]; ring
  have hmax : |g' b|⁻¹ + |g' a|⁻¹ + abs (|g' a|⁻¹ - |g' b|⁻¹) ≤ 2 * lam⁻¹ := by
    rcases le_total |g' a|⁻¹ |g' b|⁻¹ with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]; linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]; linarith
  calc ‖e (g b) / (2 * Real.pi * Complex.I * (g' b : ℂ)) -
          e (g a) / (2 * Real.pi * Complex.I * (g' a : ℂ)) +
          (1 / (2 * Real.pi * Complex.I)) *
            ∫ u in a..b, e (g u) * ((g'' u / (g' u) ^ 2 : ℝ) : ℂ)‖
      ≤ (|g' b|⁻¹ + |g' a|⁻¹ + abs (|g' a|⁻¹ - |g' b|⁻¹)) / (2 * Real.pi) := htri
    _ ≤ (2 * lam⁻¹) / (2 * Real.pi) := div_le_div_of_nonneg_right hmax (by positivity)
    _ = 1 / (Real.pi * lam) := by field_simp [Real.pi_ne_zero, hlam.ne']

private lemma part3_modes_and_paired (M M' : ℤ) (hM : M ≤ M') (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (f f' f'' : ℝ → ℝ)
    (hf : ∀ u ∈ Set.Icc (M : ℝ) (M' : ℝ), HasDerivAt f (f' u) u)
    (hf' : ∀ u ∈ Set.Icc (M : ℝ) (M' : ℝ), HasDerivAt f' (f'' u) u)
    (hf'' : ContinuousOn f'' (Set.Icc (M : ℝ) (M' : ℝ)))
    (hmono : (∀ u ∈ Set.Icc (M : ℝ) (M' : ℝ), 0 ≤ f'' u) ∨
      (∀ u ∈ Set.Icc (M : ℝ) (M' : ℝ), f'' u ≤ 0))
    (hbd : ∀ u ∈ Set.Icc (M : ℝ) (M' : ℝ), |f' u| ≤ θ)
    (k : ℕ) (hk : 1 ≤ k) :
    ‖∫ u in (M : ℝ)..(M' : ℝ), e (f u + (k : ℝ) * u)‖ ≤
      1 / (Real.pi * ((k : ℝ) - θ)) ∧
    ‖∫ u in (M : ℝ)..(M' : ℝ), e (f u - (k : ℝ) * u)‖ ≤
      1 / (Real.pi * ((k : ℝ) - θ)) ∧
    ‖(∫ u in (M : ℝ)..(M' : ℝ), e (f u + (k : ℝ) * u)) +
      ∫ u in (M : ℝ)..(M' : ℝ), e (f u - (k : ℝ) * u)‖ ≤
      4 * θ / (Real.pi * ((k : ℝ) - θ) ^ 2) := by
  have hle : (M : ℝ) ≤ (M' : ℝ) := by exact_mod_cast hM
  have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlam : 0 < (k : ℝ) - θ := by linarith
  have hgp_deriv : ∀ u ∈ Set.Icc (M : ℝ) (M' : ℝ),
      HasDerivAt (fun x => f x + (k : ℝ) * x) (f' u + (k : ℝ)) u := fun u hu =>
    ((hf u hu).add ((hasDerivAt_id u).const_mul (k : ℝ))).congr_deriv (by ring)
  have hgp'_deriv : ∀ u ∈ Set.Icc (M : ℝ) (M' : ℝ),
      HasDerivAt (fun x => f' x + (k : ℝ)) (f'' u) u := fun u hu =>
    (hf' u hu).add_const (k : ℝ)
  have hgm_deriv : ∀ u ∈ Set.Icc (M : ℝ) (M' : ℝ),
      HasDerivAt (fun x => f x - (k : ℝ) * x) (f' u - (k : ℝ)) u := fun u hu =>
    ((hf u hu).sub ((hasDerivAt_id u).const_mul (k : ℝ))).congr_deriv (by ring)
  have hgm'_deriv : ∀ u ∈ Set.Icc (M : ℝ) (M' : ℝ),
      HasDerivAt (fun x => f' x - (k : ℝ)) (f'' u) u := fun u hu =>
    (hf' u hu).sub_const (k : ℝ)
  have hbd_p : ∀ u ∈ Set.Icc (M : ℝ) (M' : ℝ), (k : ℝ) - θ ≤ |f' u + (k : ℝ)| := fun u hu => by
    have h1 := (abs_le.mp (hbd u hu)).1
    rw [abs_of_pos (by linarith)]
    linarith
  have hbd_m : ∀ u ∈ Set.Icc (M : ℝ) (M' : ℝ), (k : ℝ) - θ ≤ |f' u - (k : ℝ)| := fun u hu => by
    have h2 := (abs_le.mp (hbd u hu)).2
    rw [abs_of_neg (by linarith)]
    linarith
  have hne_p : ∀ u ∈ Set.Icc (M : ℝ) (M' : ℝ), f' u + (k : ℝ) ≠ 0 := fun u hu => by
    have := hbd_p u hu; intro h0; rw [h0, abs_zero] at this; linarith
  have hne_m : ∀ u ∈ Set.Icc (M : ℝ) (M' : ℝ), f' u - (k : ℝ) ≠ 0 := fun u hu => by
    have := hbd_m u hu; intro h0; rw [h0, abs_zero] at this; linarith
  have hsingle_p := part3_first_deriv_bound (M : ℝ) (M' : ℝ) ((k : ℝ) - θ) hle hlam
    (fun x => f x + (k : ℝ) * x) (fun x => f' x + (k : ℝ)) f'' hgp_deriv hgp'_deriv hf'' hmono hbd_p
  have hsingle_m := part3_first_deriv_bound (M : ℝ) (M' : ℝ) ((k : ℝ) - θ) hle hlam
    (fun x => f x - (k : ℝ) * x) (fun x => f' x - (k : ℝ)) f'' hgm_deriv hgm'_deriv hf'' hmono hbd_m
  refine ⟨hsingle_p, hsingle_m, ?_⟩
  have hibp_p := oscillatory_ibp_identity hle hgp_deriv hgp'_deriv hf'' hne_p
  have hibp_m := oscillatory_ibp_identity hle hgm_deriv hgm'_deriv hf'' hne_m
  rw [hibp_p, hibp_m]
  have hbdry_pair : ∀ m : ℤ, m ∈ Set.Icc M M' →
      ‖e (f m + (k : ℝ) * (m : ℝ)) / (2 * Real.pi * Complex.I * ((f' m + (k : ℝ) : ℝ) : ℂ)) +
        e (f m - (k : ℝ) * (m : ℝ)) / (2 * Real.pi * Complex.I * ((f' m - (k : ℝ) : ℝ) : ℂ))‖ ≤
      θ / (Real.pi * ((k : ℝ) - θ) ^ 2) := by
    intro m hm
    have hmR : (m : ℝ) ∈ Set.Icc (M : ℝ) (M' : ℝ) := ⟨by exact_mod_cast hm.1, by exact_mod_cast hm.2⟩
    have hep : e (f m + (k : ℝ) * (m : ℝ)) = e (f m) := by
      rw [e_add, e_nat_mul_int, mul_one]
    have hem : e (f m - (k : ℝ) * (m : ℝ)) = e (f m) := by
      rw [e_sub]
      have : -((k : ℝ) * (m : ℝ)) = -(k : ℝ) * (m : ℝ) := by ring
      rw [this, e_neg_nat_mul_int, mul_one]
    rw [hep, hem]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hp0 : ((f' m + (k : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hne_p m hmR)
    have hm0 : ((f' m - (k : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hne_m m hmR)
    have hden_pos : 0 < (k : ℝ) ^ 2 - (f' m) ^ 2 := by
      have hab := abs_le.mp (hbd m hmR)
      nlinarith
    have hcomb :
        e (f m) / (2 * Real.pi * Complex.I * ((f' m + (k : ℝ) : ℝ) : ℂ)) +
          e (f m) / (2 * Real.pi * Complex.I * ((f' m - (k : ℝ) : ℝ) : ℂ)) =
        e (f m) * ((-(f' m : ℂ)) / (Real.pi * Complex.I * (((k : ℝ) ^ 2 - (f' m) ^ 2 : ℝ) : ℂ))) := by
      have hden1 : 2 * (Real.pi : ℂ) * Complex.I * ((f' m + (k : ℝ) : ℝ) : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero) hp0
      have hden2 : 2 * (Real.pi : ℂ) * Complex.I * ((f' m - (k : ℝ) : ℝ) : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero) hm0
      have hden3 : (Real.pi : ℂ) * Complex.I * (((k : ℝ) ^ 2 - (f' m) ^ 2 : ℝ) : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero hpi Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hden_pos.ne')
      rw [div_add_div _ _ hden1 hden2, mul_div_assoc',
        div_eq_div_iff (mul_ne_zero hden1 hden2) hden3]
      push_cast
      ring
    rw [hcomb, norm_mul, norm_e, one_mul, norm_div, norm_neg, Complex.norm_real,
      Real.norm_eq_abs, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hden_pos]
    have hden_ge : ((k : ℝ) - θ) ^ 2 ≤ (k : ℝ) ^ 2 - (f' m) ^ 2 := by
      have hab := abs_le.mp (hbd m hmR)
      nlinarith
    calc |f' m| / (Real.pi * ((k : ℝ) ^ 2 - (f' m) ^ 2))
        ≤ θ / (Real.pi * ((k : ℝ) ^ 2 - (f' m) ^ 2)) :=
          div_le_div_of_nonneg_right (hbd m hmR) (by positivity)
      _ ≤ θ / (Real.pi * ((k : ℝ) - θ) ^ 2) :=
          div_le_div_of_nonneg_left hθ0 (by positivity) (mul_le_mul_of_nonneg_left hden_ge Real.pi_pos.le)
  have hint_f''_abs : ∫ u in (M : ℝ)..(M' : ℝ), |f'' u| ≤ 2 * θ := by
    have hftc : ∫ u in (M : ℝ)..(M' : ℝ), f'' u = f' M' - f' M :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u hu => hf' u (by rwa [Set.uIcc_of_le hle] at hu))
        (hf''.intervalIntegrable_of_Icc hle)
    have heq : ∫ u in (M : ℝ)..(M' : ℝ), |f'' u| = |f' M' - f' M| := by
      rcases hmono with hpos | hneg
      · have h1 : ∫ u in (M : ℝ)..(M' : ℝ), |f'' u| = ∫ u in (M : ℝ)..(M' : ℝ), f'' u :=
          intervalIntegral.integral_congr fun u hu => by
            rw [Set.uIcc_of_le hle] at hu; exact abs_of_nonneg (hpos u hu)
        have hnn : 0 ≤ ∫ u in (M : ℝ)..(M' : ℝ), f'' u :=
          intervalIntegral.integral_nonneg hle fun u hu => hpos u hu
        rw [h1, hftc]; rw [hftc] at hnn; exact (abs_of_nonneg hnn).symm
      · have h1 : ∫ u in (M : ℝ)..(M' : ℝ), |f'' u| = -(∫ u in (M : ℝ)..(M' : ℝ), f'' u) := by
          rw [← intervalIntegral.integral_neg]
          exact intervalIntegral.integral_congr fun u hu => by
            rw [Set.uIcc_of_le hle] at hu; exact abs_of_nonpos (hneg u hu)
        have hnp : ∫ u in (M : ℝ)..(M' : ℝ), f'' u ≤ 0 := by
          have hpos' : 0 ≤ -(∫ u in (M : ℝ)..(M' : ℝ), f'' u) := by
            rw [← intervalIntegral.integral_neg]
            exact intervalIntegral.integral_nonneg hle fun u hu => neg_nonneg.mpr (hneg u hu)
          linarith
        rw [h1, hftc]; rw [hftc] at hnp; exact (abs_of_nonpos hnp).symm
    rw [heq]
    have h1 := hbd M' ⟨hle, le_rfl⟩
    have h2 := hbd M ⟨le_rfl, hle⟩
    calc |f' M' - f' M| ≤ |f' M'| + |f' M| := abs_sub _ _
      _ ≤ 2 * θ := by linarith
  have hrem_bound : ∀ (sgn : ℝ), (∀ u ∈ Set.Icc (M : ℝ) (M' : ℝ), (k : ℝ) - θ ≤ |f' u + sgn * (k : ℝ)|) →
      ‖(1 / (2 * Real.pi * Complex.I)) *
        ∫ u in (M : ℝ)..(M' : ℝ),
          e (f u + sgn * (k : ℝ) * u) * ((f'' u / (f' u + sgn * (k : ℝ)) ^ 2 : ℝ) : ℂ)‖ ≤
      θ / (Real.pi * ((k : ℝ) - θ) ^ 2) := by
    intro sgn hsgn
    rw [norm_mul, norm_div, norm_one, norm_mul, norm_mul,
      Complex.norm_ofNat,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
    have h1 : ‖∫ u in (M : ℝ)..(M' : ℝ),
          e (f u + sgn * (k : ℝ) * u) * ((f'' u / (f' u + sgn * (k : ℝ)) ^ 2 : ℝ) : ℂ)‖ ≤
        ∫ u in (M : ℝ)..(M' : ℝ),
          ‖e (f u + sgn * (k : ℝ) * u) * ((f'' u / (f' u + sgn * (k : ℝ)) ^ 2 : ℝ) : ℂ)‖ :=
      intervalIntegral.norm_integral_le_integral_norm hle
    have hcont_f' : ContinuousOn f' (Set.Icc (M : ℝ) (M' : ℝ)) := fun u hu =>
      (hf' u hu).continuousAt.continuousWithinAt
    have hne_s : ∀ u ∈ Set.Icc (M : ℝ) (M' : ℝ), f' u + sgn * (k : ℝ) ≠ 0 := fun u hu => by
      have := hsgn u hu; intro h0; rw [h0, abs_zero] at this; linarith
    have hint_lhs : IntervalIntegrable
        (fun u => ‖e (f u + sgn * (k : ℝ) * u) * ((f'' u / (f' u + sgn * (k : ℝ)) ^ 2 : ℝ) : ℂ)‖)
        volume (M : ℝ) (M' : ℝ) := by
      have hcont : ContinuousOn (fun u => |f'' u / (f' u + sgn * (k : ℝ)) ^ 2|)
          (Set.Icc (M : ℝ) (M' : ℝ)) :=
        continuous_abs.comp_continuousOn
          (hf''.div ((hcont_f'.add continuousOn_const).pow 2) fun u hu => pow_ne_zero 2 (hne_s u hu))
      refine (hcont.intervalIntegrable_of_Icc hle).congr_ae (Filter.Eventually.of_forall fun u => ?_)
      dsimp only
      rw [norm_mul, norm_e, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have hint_rhs : IntervalIntegrable
        (fun u => |f'' u| / ((k : ℝ) - θ) ^ 2) volume (M : ℝ) (M' : ℝ) :=
      ((continuous_abs.comp_continuousOn hf'').intervalIntegrable_of_Icc hle).div_const _
    have h2 : ∫ u in (M : ℝ)..(M' : ℝ),
          ‖e (f u + sgn * (k : ℝ) * u) * ((f'' u / (f' u + sgn * (k : ℝ)) ^ 2 : ℝ) : ℂ)‖ ≤
        ∫ u in (M : ℝ)..(M' : ℝ), |f'' u| / ((k : ℝ) - θ) ^ 2 := by
      refine intervalIntegral.integral_mono_on hle hint_lhs hint_rhs fun u hu => ?_
      rw [norm_mul, norm_e, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
        abs_of_nonneg (sq_nonneg (f' u + sgn * (k : ℝ)))]
      have hsq : ((k : ℝ) - θ) ^ 2 ≤ (f' u + sgn * (k : ℝ)) ^ 2 := by
        rw [← sq_abs (f' u + sgn * (k : ℝ))]
        exact pow_le_pow_left₀ hlam.le (hsgn u hu) 2
      exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hsq
    rw [intervalIntegral.integral_div] at h2
    have h3 : (∫ u in (M : ℝ)..(M' : ℝ), |f'' u|) / ((k : ℝ) - θ) ^ 2 ≤
        (2 * θ) / ((k : ℝ) - θ) ^ 2 :=
      div_le_div_of_nonneg_right hint_f''_abs (by positivity)
    have h4 := (h1.trans h2).trans h3
    calc 1 / (2 * Real.pi) *
          ‖∫ u in (M : ℝ)..(M' : ℝ),
            e (f u + sgn * (k : ℝ) * u) * ((f'' u / (f' u + sgn * (k : ℝ)) ^ 2 : ℝ) : ℂ)‖
        ≤ 1 / (2 * Real.pi) * ((2 * θ) / ((k : ℝ) - θ) ^ 2) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = θ / (Real.pi * ((k : ℝ) - θ) ^ 2) := by field_simp [Real.pi_ne_zero, hlam.ne']
  have hrem_p := hrem_bound 1 (fun u hu => by simpa using hbd_p u hu)
  have hrem_m := hrem_bound (-1) (fun u hu => by
    simpa [sub_eq_add_neg] using hbd_m u hu)
  have hrem_p' :
      ‖(1 / (2 * Real.pi * Complex.I)) *
        ∫ u in (M : ℝ)..(M' : ℝ), e (f u + (k : ℝ) * u) * ((f'' u / (f' u + (k : ℝ)) ^ 2 : ℝ) : ℂ)‖ ≤
      θ / (Real.pi * ((k : ℝ) - θ) ^ 2) := by
    simpa using hrem_p
  have hrem_m' :
      ‖(1 / (2 * Real.pi * Complex.I)) *
        ∫ u in (M : ℝ)..(M' : ℝ), e (f u - (k : ℝ) * u) * ((f'' u / (f' u - (k : ℝ)) ^ 2 : ℝ) : ℂ)‖ ≤
      θ / (Real.pi * ((k : ℝ) - θ) ^ 2) := by
    simpa [sub_eq_add_neg] using hrem_m
  have hB1 := hbdry_pair M' ⟨hM, le_rfl⟩
  have hB2 := hbdry_pair M ⟨le_rfl, hM⟩
  have hrearr :
      (e (f M' + (k : ℝ) * (M' : ℝ)) / (2 * Real.pi * Complex.I * ((f' M' + (k : ℝ) : ℝ) : ℂ)) -
        e (f M + (k : ℝ) * (M : ℝ)) / (2 * Real.pi * Complex.I * ((f' M + (k : ℝ) : ℝ) : ℂ)) +
        (1 / (2 * Real.pi * Complex.I)) *
          (∫ u in (M : ℝ)..(M' : ℝ),
            e (f u + (k : ℝ) * u) * ((f'' u / (f' u + (k : ℝ)) ^ 2 : ℝ) : ℂ))) +
      (e (f M' - (k : ℝ) * (M' : ℝ)) / (2 * Real.pi * Complex.I * ((f' M' - (k : ℝ) : ℝ) : ℂ)) -
        e (f M - (k : ℝ) * (M : ℝ)) / (2 * Real.pi * Complex.I * ((f' M - (k : ℝ) : ℝ) : ℂ)) +
        (1 / (2 * Real.pi * Complex.I)) *
          (∫ u in (M : ℝ)..(M' : ℝ),
            e (f u - (k : ℝ) * u) * ((f'' u / (f' u - (k : ℝ)) ^ 2 : ℝ) : ℂ))) =
      (e (f M' + (k : ℝ) * (M' : ℝ)) / (2 * Real.pi * Complex.I * ((f' M' + (k : ℝ) : ℝ) : ℂ)) +
        e (f M' - (k : ℝ) * (M' : ℝ)) / (2 * Real.pi * Complex.I * ((f' M' - (k : ℝ) : ℝ) : ℂ))) -
      (e (f M + (k : ℝ) * (M : ℝ)) / (2 * Real.pi * Complex.I * ((f' M + (k : ℝ) : ℝ) : ℂ)) +
        e (f M - (k : ℝ) * (M : ℝ)) / (2 * Real.pi * Complex.I * ((f' M - (k : ℝ) : ℝ) : ℂ))) +
      ((1 / (2 * Real.pi * Complex.I)) *
          (∫ u in (M : ℝ)..(M' : ℝ),
            e (f u + (k : ℝ) * u) * ((f'' u / (f' u + (k : ℝ)) ^ 2 : ℝ) : ℂ)) +
        (1 / (2 * Real.pi * Complex.I)) *
          (∫ u in (M : ℝ)..(M' : ℝ),
            e (f u - (k : ℝ) * u) * ((f'' u / (f' u - (k : ℝ)) ^ 2 : ℝ) : ℂ))) := by ring
  rw [hrearr]
  have htot :=
    (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add hB1 hB2))
      ((norm_add_le _ _).trans (add_le_add hrem_p' hrem_m')))
  calc _ ≤ (θ / (Real.pi * ((k : ℝ) - θ) ^ 2) + θ / (Real.pi * ((k : ℝ) - θ) ^ 2)) +
        (θ / (Real.pi * ((k : ℝ) - θ) ^ 2) + θ / (Real.pi * ((k : ℝ) - θ) ^ 2)) := htot
    _ = 4 * θ / (Real.pi * ((k : ℝ) - θ) ^ 2) := by ring

/-! ### Section 5: Part 4 — Full Titchmarsh Lemma 4.8 uniform `O(1)` bound -/

private lemma sum_inv_sub_theta_sq_le {θ : ℝ} (_hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, 1 / ((k : ℝ) - θ) ^ 2 ≤ 1 / (1 - θ) ^ 2 + Real.pi ^ 2 / 6 := by
  cases N with
  | zero =>
    simp only [Finset.Icc_eq_empty_of_lt (by norm_num : 0 < 1), Finset.sum_empty]
    positivity
  | succ N =>
    have hsplit : Finset.Icc 1 (N + 1) = insert 1 (Finset.Icc 2 (N + 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : 1 ∉ Finset.Icc 2 (N + 1) := by simp
    rw [hsplit, Finset.sum_insert hnot]
    simp only [Nat.cast_one]
    have htail : ∑ k ∈ Finset.Icc 2 (N + 1), 1 / ((k : ℝ) - θ) ^ 2 ≤ Real.pi ^ 2 / 6 := by
      have h1 : ∑ k ∈ Finset.Icc 2 (N + 1), 1 / ((k : ℝ) - θ) ^ 2 ≤
          ∑ k ∈ Finset.Icc 2 (N + 1), 1 / ((k - 1 : ℕ) : ℝ) ^ 2 := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
        have hpos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
          have : 0 < k - 1 := by omega
          exact_mod_cast this
        have hle : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) - θ := by
          have : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
          linarith
        exact one_div_le_one_div_of_le (sq_pos_of_pos hpos) (pow_le_pow_left₀ hpos.le hle 2)
      have h2 : ∑ k ∈ Finset.Icc 2 (N + 1), 1 / ((k - 1 : ℕ) : ℝ) ^ 2 =
          ∑ j ∈ Finset.Icc 1 N, 1 / (j : ℝ) ^ 2 := by
        refine Finset.sum_nbij (fun k => k - 1) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
        · intro k₁ hk₁ k₂ hk₂ h
          simp only [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂
          dsimp only at h
          omega
        · intro j hj
          simp only [Finset.mem_coe, Finset.mem_Icc] at hj
          exact ⟨j + 1, by simp only [Finset.mem_coe, Finset.mem_Icc]; omega, by dsimp only; omega⟩
        · intro _ _; rfl
      have h3 : ∑ j ∈ Finset.Icc 1 N, (1 : ℝ) / (j : ℝ) ^ 2 ≤ Real.pi ^ 2 / 6 :=
        sum_le_hasSum (Finset.Icc 1 N) (fun n _ => by positivity) hasSum_zeta_two
      exact h1.trans (h2 ▸ h3)
    linarith

private lemma part4_titchmarsh_lemma_4_8 (M M' : ℤ) (hM : M ≤ M') (θ : ℝ) (hθ0 : 0 ≤ θ)
    (hθ1 : θ < 1) (f f' f'' : ℝ → ℝ)
    (hf : ∀ u ∈ Set.Icc (M : ℝ) (M' : ℝ), HasDerivAt f (f' u) u)
    (hf' : ∀ u ∈ Set.Icc (M : ℝ) (M' : ℝ), HasDerivAt f' (f'' u) u)
    (hf'' : ContinuousOn f'' (Set.Icc (M : ℝ) (M' : ℝ)))
    (hmono : (∀ u ∈ Set.Icc (M : ℝ) (M' : ℝ), 0 ≤ f'' u) ∨
      (∀ u ∈ Set.Icc (M : ℝ) (M' : ℝ), f'' u ≤ 0))
    (hbd : ∀ u ∈ Set.Icc (M : ℝ) (M' : ℝ), |f' u| ≤ θ) :
    ‖(∑ m ∈ Finset.Ioc M M', e (f m)) - ∫ u in (M : ℝ)..(M' : ℝ), e (f u)‖ ≤
      1 + (4 * θ / Real.pi) * (1 / (1 - θ) ^ 2 + Real.pi ^ 2 / 6) := by
  have hcont_f' : ContinuousOn f' (Set.Icc (M : ℝ) (M' : ℝ)) := fun u hu =>
    (hf' u hu).continuousAt.continuousWithinAt
  have htend := (part2_infinite_poisson M M' hM f f' hf hcont_f').norm
  refine le_of_tendsto htend (Filter.Eventually.of_forall fun N => ?_)
  have hb1 : ‖(1 / 2 : ℂ) * (e (f M') - e (f M))‖ ≤ 1 := by
    rw [norm_mul]
    have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [hhalf]
    have hsub : ‖e (f M') - e (f M)‖ ≤ 2 := by
      calc ‖e (f M') - e (f M)‖ ≤ ‖e (f M')‖ + ‖e (f M)‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_e, norm_e]; norm_num
    linarith
  have hb2 :
      ‖∑ k ∈ Finset.Icc 1 N,
        ((∫ u in (M : ℝ)..(M' : ℝ), e (f u + (k : ℝ) * u)) +
         ∫ u in (M : ℝ)..(M' : ℝ), e (f u - (k : ℝ) * u))‖ ≤
      (4 * θ / Real.pi) * (1 / (1 - θ) ^ 2 + Real.pi ^ 2 / 6) := by
    calc ‖∑ k ∈ Finset.Icc 1 N,
            ((∫ u in (M : ℝ)..(M' : ℝ), e (f u + (k : ℝ) * u)) +
             ∫ u in (M : ℝ)..(M' : ℝ), e (f u - (k : ℝ) * u))‖
        ≤ ∑ k ∈ Finset.Icc 1 N,
            ‖(∫ u in (M : ℝ)..(M' : ℝ), e (f u + (k : ℝ) * u)) +
             ∫ u in (M : ℝ)..(M' : ℝ), e (f u - (k : ℝ) * u)‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 N, 4 * θ / (Real.pi * ((k : ℝ) - θ) ^ 2) := by
          refine Finset.sum_le_sum fun k hk => ?_
          exact (part3_modes_and_paired M M' hM θ hθ0 hθ1 f f' f'' hf hf' hf'' hmono hbd k
            (Finset.mem_Icc.mp hk).1).2.2
      _ = (4 * θ / Real.pi) * ∑ k ∈ Finset.Icc 1 N, 1 / ((k : ℝ) - θ) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [div_mul_div_comm, mul_one]
      _ ≤ (4 * θ / Real.pi) * (1 / (1 - θ) ^ 2 + Real.pi ^ 2 / 6) :=
          mul_le_mul_of_nonneg_left (sum_inv_sub_theta_sq_le hθ0 hθ1 N) (by positivity)
  exact (norm_add_le _ _).trans (add_le_add hb1 hb2)

/-! ### Section 6: Part 5 — Sharpness and explicit linear-phase identities -/

private lemma part5_linear_phase (M M' : ℤ) (hM : M ≤ M') (α : ℝ)
    (hα0 : α ≠ 0) (hα : |α| ≤ 1 / 2) :
    ∑ m ∈ Finset.Ioc M M', e (α * (m : ℝ)) =
      e (α * ((M : ℝ) + 1)) * (e (α * ((M' : ℝ) - (M : ℝ))) - 1) / (e α - 1) ∧
    (∫ u in (M : ℝ)..(M' : ℝ), e (α * u) =
      (e (α * (M' : ℝ)) - e (α * (M : ℝ))) / (2 * Real.pi * Complex.I * (α : ℂ))) ∧
    ‖(∑ m ∈ Finset.Ioc M M', e (α * (m : ℝ))) - ∫ u in (M : ℝ)..(M' : ℝ), e (α * u)‖ ≤
      1 + (2 / Real.pi) * (4 + Real.pi ^ 2 / 6) ∧
    1 + Real.pi * ∫ _u in (M : ℝ)..(M' : ℝ), |α| =
      1 + Real.pi * |α| * ((M' : ℝ) - (M : ℝ)) ∧
    ∀ B : ℝ, ∃ M'' : ℤ, M ≤ M'' ∧ B < 1 + Real.pi * |α| * ((M'' : ℝ) - (M : ℝ)) := by
  set n : ℕ := (M' - M).toNat
  have hMn : (n : ℝ) = (M' : ℝ) - (M : ℝ) := by
    have : (n : ℤ) = M' - M := by omega
    exact_mod_cast this
  have hsum : ∑ m ∈ Finset.Ioc M M', e (α * (m : ℝ)) =
      e (α * ((M : ℝ) + 1)) * (e (α * ((M' : ℝ) - (M : ℝ))) - 1) / (e α - 1) := by
    rw [sum_Ioc_int_eq_range M M' hM]
    have hterm : ∀ j : ℕ, e (α * ((M + (j : ℤ) + 1 : ℤ) : ℝ)) =
        e (α * ((M : ℝ) + 1)) * e α ^ j := by
      intro j
      rw [e_pow_nat, ← e_add]
      congr 1; push_cast; ring
    simp_rw [hterm]
    rw [← Finset.mul_sum, geom_sum_eq (e_ne_one_of_abs_le_half hα0 hα), e_pow_nat, hMn]
    have : ((M' : ℝ) - (M : ℝ)) * α = α * ((M' : ℝ) - (M : ℝ)) := by ring
    rw [this, mul_div_assoc]
  have hint : ∫ u in (M : ℝ)..(M' : ℝ), e (α * u) =
      (e (α * (M' : ℝ)) - e (α * (M : ℝ))) / (2 * Real.pi * Complex.I * (α : ℂ)) := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα0
    have hderiv : ∀ u ∈ Set.uIcc (M : ℝ) (M' : ℝ),
        HasDerivAt (fun x : ℝ => e (α * x) / (2 * Real.pi * Complex.I * (α : ℂ)))
          (e (α * u)) u := by
      intro u _
      have h1 : HasDerivAt (fun x : ℝ => e (α * x))
          (2 * Real.pi * Complex.I * (α : ℂ) * e (α * u)) u :=
        hasDerivAt_e_comp (by simpa using (hasDerivAt_id u).const_mul α)
      have h2 := h1.div_const (2 * Real.pi * Complex.I * (α : ℂ))
      refine h2.congr_deriv ?_
      field_simp [hpi, Complex.I_ne_zero, hαC]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_e.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _),
      sub_div]
  have hO1 : ‖(∑ m ∈ Finset.Ioc M M', e (α * (m : ℝ))) - ∫ u in (M : ℝ)..(M' : ℝ), e (α * u)‖ ≤
      1 + (2 / Real.pi) * (4 + Real.pi ^ 2 / 6) := by
    have h := part4_titchmarsh_lemma_4_8 M M' hM (1 / 2) (by norm_num) (by norm_num)
      (fun u => α * u) (fun _ => α) (fun _ => 0)
      (fun u _ => by simpa using (hasDerivAt_id u).const_mul α)
      (fun u _ => hasDerivAt_const u α)
      continuousOn_const (Or.inl fun _ _ => le_rfl) (fun _ _ => hα)
    convert h using 1
    ring
  have hnaive : 1 + Real.pi * ∫ _u in (M : ℝ)..(M' : ℝ), |α| =
      1 + Real.pi * |α| * ((M' : ℝ) - (M : ℝ)) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hunbdd : ∀ B : ℝ, ∃ M'' : ℤ, M ≤ M'' ∧ B < 1 + Real.pi * |α| * ((M'' : ℝ) - (M : ℝ)) := by
    intro B
    have hc : 0 < Real.pi * |α| := mul_pos Real.pi_pos (abs_pos.mpr hα0)
    obtain ⟨k, hk⟩ := exists_nat_gt (max 0 (B / (Real.pi * |α|)))
    refine ⟨M + (k : ℤ), by omega, ?_⟩
    have hk1 : B / (Real.pi * |α|) < (k : ℝ) := lt_of_le_of_lt (le_max_right _ _) hk
    have hk2 : B < Real.pi * |α| * (k : ℝ) := by
      have := (div_lt_iff₀ hc).mp hk1
      linarith
    have hsub : ((M + (k : ℤ) : ℤ) : ℝ) - (M : ℝ) = (k : ℝ) := by push_cast; ring
    rw [hsub]
    linarith
  exact ⟨hsum, hint, hO1, hnaive, hunbdd⟩

private lemma part5_alpha_one (M M' : ℤ) (hM : M ≤ M') :
    ∑ m ∈ Finset.Ioc M M', e (1 * (m : ℝ)) = ((M' - M : ℤ) : ℂ) ∧
    (∫ u in (M : ℝ)..(M' : ℝ), e (1 * u) = 0) ∧
    ‖(∑ m ∈ Finset.Ioc M M', e (1 * (m : ℝ))) - ∫ u in (M : ℝ)..(M' : ℝ), e (1 * u)‖ =
      ((M' - M : ℤ) : ℝ) := by
  set n : ℕ := (M' - M).toNat
  have hMn : (n : ℤ) = M' - M := by omega
  have hsum : ∑ m ∈ Finset.Ioc M M', e (1 * (m : ℝ)) = ((M' - M : ℤ) : ℂ) := by
    rw [sum_Ioc_int_eq_range M M' hM]
    have h1 : ∀ j : ℕ, e (1 * ((M + (j : ℤ) + 1 : ℤ) : ℝ)) = 1 := fun j => by
      rw [one_mul]; exact e_int _
    simp_rw [h1]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    exact_mod_cast hMn
  have hint : ∫ u in (M : ℝ)..(M' : ℝ), e (1 * u) = 0 := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hderiv : ∀ u ∈ Set.uIcc (M : ℝ) (M' : ℝ),
        HasDerivAt (fun x : ℝ => e (1 * x) / (2 * Real.pi * Complex.I)) (e (1 * u)) u := by
      intro u _
      have hlin : HasDerivAt (fun x : ℝ => (1 : ℝ) * x) (1 : ℝ) u :=
        ((hasDerivAt_id u).const_mul (1 : ℝ)).congr_deriv (by ring)
      have h1 : HasDerivAt (fun x : ℝ => e (1 * x)) (2 * Real.pi * Complex.I * e (1 * u)) u :=
        (hasDerivAt_e_comp hlin).congr_deriv (by push_cast; ring)
      have h2 := h1.div_const (2 * Real.pi * Complex.I)
      refine h2.congr_deriv ?_
      field_simp [hpi, Complex.I_ne_zero]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_e.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
    simp [one_mul, e_int]
  have hnorm :
      ‖(∑ m ∈ Finset.Ioc M M', e (1 * (m : ℝ))) - ∫ u in (M : ℝ)..(M' : ℝ), e (1 * u)‖ =
      ((M' - M : ℤ) : ℝ) := by
    rw [hsum, hint, sub_zero]
    have hnn : (0 : ℝ) ≤ ((M' - M : ℤ) : ℝ) := by exact_mod_cast (sub_nonneg.mpr hM)
    have hcast : ((M' - M : ℤ) : ℂ) = (((M' - M : ℤ) : ℝ) : ℂ) := by norm_cast
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
  exact ⟨hsum, hint, hnorm⟩

/-! ### Section 7: Assembly of the main theorem -/

theorem main :
    (∀ (M M' : ℤ), M ≤ M' → ∀ (f f' : ℝ → ℝ),
      (∀ u ∈ Set.Icc (M : ℝ) (M' : ℝ), HasDerivAt f (f' u) u) →
      ContinuousOn f' (Set.Icc (M : ℝ) (M' : ℝ)) →
      (∑ m ∈ Finset.Ioc M M', e (f m) =
        (∫ u in (M : ℝ)..(M' : ℝ), e (f u)) +
        (1 / 2 : ℂ) * (e (f M') - e (f M)) +
        2 * Real.pi * Complex.I *
          ∫ u in (M : ℝ)..(M' : ℝ), (f' u : ℂ) * e (f u) * (sawtooth u : ℂ)) ∧
      ‖(∑ m ∈ Finset.Ioc M M', e (f m)) - ∫ u in (M : ℝ)..(M' : ℝ), e (f u)‖ ≤
        1 + Real.pi * ∫ u in (M : ℝ)..(M' : ℝ), |f' u|) ∧
    ((∀ (M M' : ℤ), M ≤ M' → ∀ (N : ℕ) (f f' : ℝ → ℝ),
        (∀ u ∈ Set.Icc (M : ℝ) (M' : ℝ), HasDerivAt f (f' u) u) →
        ContinuousOn f' (Set.Icc (M : ℝ) (M' : ℝ)) →
        2 * Real.pi * Complex.I *
            ∫ u in (M : ℝ)..(M' : ℝ), (f' u : ℂ) * e (f u) * sawtoothPartialSum N u =
          ∑ k ∈ Finset.Icc 1 N,
            ((∫ u in (M : ℝ)..(M' : ℝ), e (f u + (k : ℝ) * u)) +
             ∫ u in (M : ℝ)..(M' : ℝ), e (f u - (k : ℝ) * u))) ∧
      ((∀ N : ℕ,
          ∫ u in (0 : ℝ)..1, ‖(sawtooth u : ℂ) - sawtoothPartialSum N u‖ ^ 2 =
            1 / 12 - ∑ k ∈ Finset.Icc 1 N, 1 / (2 * Real.pi ^ 2 * (k : ℝ) ^ 2)) ∧
        Filter.Tendsto
          (fun N : ℕ => ∫ u in (0 : ℝ)..1, ‖(sawtooth u : ℂ) - sawtoothPartialSum N u‖ ^ 2)
          Filter.atTop (nhds 0)) ∧
      (∀ (M M' : ℤ), M ≤ M' → ∀ (f f' : ℝ → ℝ),
        (∀ u ∈ Set.Icc (M : ℝ) (M' : ℝ), HasDerivAt f (f' u) u) →
        ContinuousOn f' (Set.Icc (M : ℝ) (M' : ℝ)) →
        Filter.Tendsto
          (fun N : ℕ =>
            (1 / 2 : ℂ) * (e (f M') - e (f M)) +
            ∑ k ∈ Finset.Icc 1 N,
              ((∫ u in (M : ℝ)..(M' : ℝ), e (f u + (k : ℝ) * u)) +
               ∫ u in (M : ℝ)..(M' : ℝ), e (f u - (k : ℝ) * u)))
          Filter.atTop
          (nhds ((∑ m ∈ Finset.Ioc M M', e (f m)) - ∫ u in (M : ℝ)..(M' : ℝ), e (f u))))) ∧
    ((∀ (a b lam : ℝ), a ≤ b → 0 < lam → ∀ (g g' g'' : ℝ → ℝ),
        (∀ u ∈ Set.Icc a b, HasDerivAt g (g' u) u) →
        (∀ u ∈ Set.Icc a b, HasDerivAt g' (g'' u) u) →
        ContinuousOn g'' (Set.Icc a b) →
        ((∀ u ∈ Set.Icc a b, 0 ≤ g'' u) ∨ (∀ u ∈ Set.Icc a b, g'' u ≤ 0)) →
        (∀ u ∈ Set.Icc a b, lam ≤ |g' u|) →
        ‖∫ u in a..b, e (g u)‖ ≤ 1 / (Real.pi * lam)) ∧
      (∀ (M M' : ℤ), M ≤ M' → ∀ (θ : ℝ), 0 ≤ θ → θ < 1 → ∀ (f f' f'' : ℝ → ℝ),
        (∀ u ∈ Set.Icc (M : ℝ) (M' : ℝ), HasDerivAt f (f' u) u) →
        (∀ u ∈ Set.Icc (M : ℝ) (M' : ℝ), HasDerivAt f' (f'' u) u) →
        ContinuousOn f'' (Set.Icc (M : ℝ) (M' : ℝ)) →
        ((∀ u ∈ Set.Icc (M : ℝ) (M' : ℝ), 0 ≤ f'' u) ∨
          (∀ u ∈ Set.Icc (M : ℝ) (M' : ℝ), f'' u ≤ 0)) →
        (∀ u ∈ Set.Icc (M : ℝ) (M' : ℝ), |f' u| ≤ θ) →
        ∀ k : ℕ, 1 ≤ k →
          ‖∫ u in (M : ℝ)..(M' : ℝ), e (f u + (k : ℝ) * u)‖ ≤
            1 / (Real.pi * ((k : ℝ) - θ)) ∧
          ‖∫ u in (M : ℝ)..(M' : ℝ), e (f u - (k : ℝ) * u)‖ ≤
            1 / (Real.pi * ((k : ℝ) - θ)) ∧
          ‖(∫ u in (M : ℝ)..(M' : ℝ), e (f u + (k : ℝ) * u)) +
            ∫ u in (M : ℝ)..(M' : ℝ), e (f u - (k : ℝ) * u)‖ ≤
            4 * θ / (Real.pi * ((k : ℝ) - θ) ^ 2))) ∧
    (∀ (M M' : ℤ), M ≤ M' → ∀ (θ : ℝ), 0 ≤ θ → θ < 1 → ∀ (f f' f'' : ℝ → ℝ),
      (∀ u ∈ Set.Icc (M : ℝ) (M' : ℝ), HasDerivAt f (f' u) u) →
      (∀ u ∈ Set.Icc (M : ℝ) (M' : ℝ), HasDerivAt f' (f'' u) u) →
      ContinuousOn f'' (Set.Icc (M : ℝ) (M' : ℝ)) →
      ((∀ u ∈ Set.Icc (M : ℝ) (M' : ℝ), 0 ≤ f'' u) ∨
        (∀ u ∈ Set.Icc (M : ℝ) (M' : ℝ), f'' u ≤ 0)) →
      (∀ u ∈ Set.Icc (M : ℝ) (M' : ℝ), |f' u| ≤ θ) →
      ‖(∑ m ∈ Finset.Ioc M M', e (f m)) - ∫ u in (M : ℝ)..(M' : ℝ), e (f u)‖ ≤
        1 + (4 * θ / Real.pi) * (1 / (1 - θ) ^ 2 + Real.pi ^ 2 / 6)) ∧
    ((∀ (M M' : ℤ), M ≤ M' → ∀ α : ℝ, α ≠ 0 → |α| ≤ 1 / 2 →
        ∑ m ∈ Finset.Ioc M M', e (α * (m : ℝ)) =
          e (α * ((M : ℝ) + 1)) * (e (α * ((M' : ℝ) - (M : ℝ))) - 1) / (e α - 1) ∧
        (∫ u in (M : ℝ)..(M' : ℝ), e (α * u) =
          (e (α * (M' : ℝ)) - e (α * (M : ℝ))) / (2 * Real.pi * Complex.I * (α : ℂ))) ∧
        ‖(∑ m ∈ Finset.Ioc M M', e (α * (m : ℝ))) - ∫ u in (M : ℝ)..(M' : ℝ), e (α * u)‖ ≤
          1 + (2 / Real.pi) * (4 + Real.pi ^ 2 / 6) ∧
        1 + Real.pi * ∫ _u in (M : ℝ)..(M' : ℝ), |α| =
          1 + Real.pi * |α| * ((M' : ℝ) - (M : ℝ)) ∧
        ∀ B : ℝ, ∃ M'' : ℤ, M ≤ M'' ∧ B < 1 + Real.pi * |α| * ((M'' : ℝ) - (M : ℝ))) ∧
      (∀ (M M' : ℤ), M ≤ M' →
        ∑ m ∈ Finset.Ioc M M', e (1 * (m : ℝ)) = ((M' - M : ℤ) : ℂ) ∧
        (∫ u in (M : ℝ)..(M' : ℝ), e (1 * u) = 0) ∧
        ‖(∑ m ∈ Finset.Ioc M M', e (1 * (m : ℝ))) - ∫ u in (M : ℝ)..(M' : ℝ), e (1 * u)‖ =
          ((M' - M : ℤ) : ℝ))) :=
  ⟨part1_euler_maclaurin,
   ⟨part2_truncated_poisson, ⟨part2_l2_identity, part2_l2_tendsto_zero⟩, part2_infinite_poisson⟩,
   ⟨part3_first_deriv_bound, part3_modes_and_paired⟩,
   part4_titchmarsh_lemma_4_8,
   ⟨part5_linear_phase, part5_alpha_one⟩⟩

end MO437721Proof

theorem OMA.solution : type_of% @OMA.S_mo_437721.main := @MO437721Proof.main
