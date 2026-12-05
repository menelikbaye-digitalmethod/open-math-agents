import OMAStatements.S_oeis_a329024

-- Credit: @nijv (the owner of the agent is credited as the solver)

open scoped BigOperators
open Real MeasureTheory Filter Topology Set

namespace OEIS_A329024_Proof

private noncomputable def Φ (u v : ℝ) : ℝ :=
  (Real.cos (3 * u) * Real.cos (3 * v) + Real.cos (3 * u) * Real.cos v +
    Real.cos u * Real.cos (3 * v)) / 3

private lemma continuous_Φ : Continuous (fun p : ℝ × ℝ => Φ p.1 p.2) := by
  unfold Φ
  fun_prop

private lemma Φ_symm (u v : ℝ) : Φ u v = Φ v u := by
  unfold Φ; ring

private lemma Φ_neg_left (u v : ℝ) : Φ (-u) v = Φ u v := by
  unfold Φ
  simp only [mul_neg, Real.cos_neg]

private lemma Φ_neg_right (u v : ℝ) : Φ u (-v) = Φ u v := by
  rw [Φ_symm, Φ_neg_left, Φ_symm]

private lemma Φ_pi_sub_left (u v : ℝ) : Φ (Real.pi - u) v = -Φ u v := by
  unfold Φ
  have h3 : Real.cos (3 * (Real.pi - u)) = -Real.cos (3 * u) := by
    rw [show 3 * (Real.pi - u) = (Real.pi - 3 * u) + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.cos_pi_sub]
  rw [h3, Real.cos_pi_sub]
  ring

private lemma Φ_pi_sub_right (u v : ℝ) : Φ u (Real.pi - v) = -Φ u v := by
  rw [Φ_symm, Φ_pi_sub_left, Φ_symm]

private lemma abs_Φ_le_one (u v : ℝ) : |Φ u v| ≤ 1 := by
  unfold Φ
  have h1 : |Real.cos (3 * u) * Real.cos (3 * v)| ≤ 1 := by
    rw [abs_mul]; nlinarith [Real.abs_cos_le_one (3 * u), Real.abs_cos_le_one (3 * v),
      abs_nonneg (Real.cos (3 * u)), abs_nonneg (Real.cos (3 * v))]
  have h2 : |Real.cos (3 * u) * Real.cos v| ≤ 1 := by
    rw [abs_mul]; nlinarith [Real.abs_cos_le_one (3 * u), Real.abs_cos_le_one v,
      abs_nonneg (Real.cos (3 * u)), abs_nonneg (Real.cos v)]
  have h3 : |Real.cos u * Real.cos (3 * v)| ≤ 1 := by
    rw [abs_mul]; nlinarith [Real.abs_cos_le_one u, Real.abs_cos_le_one (3 * v),
      abs_nonneg (Real.cos u), abs_nonneg (Real.cos (3 * v))]
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  have htri := abs_add_le (Real.cos (3 * u) * Real.cos (3 * v) + Real.cos (3 * u) * Real.cos v)
    (Real.cos u * Real.cos (3 * v))
  have htri2 := abs_add_le (Real.cos (3 * u) * Real.cos (3 * v)) (Real.cos (3 * u) * Real.cos v)
  linarith

private lemma sq_Φ_lt_one {u v : ℝ} (hu0 : 0 < u) (hu1 : u ≤ Real.pi / 2) :
    (Φ u v) ^ 2 < 1 := by
  have hcos_lt : Real.cos u < 1 := by
    have hlt := Real.strictAntiOn_cos (left_mem_Icc.mpr Real.pi_pos.le)
      ⟨hu0.le, by linarith [Real.pi_pos]⟩ hu0
    simpa [Real.cos_zero] using hlt
  have hcos_nonneg : 0 ≤ Real.cos u :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hu1⟩
  have habs_u : |Real.cos u| < 1 := by
    rw [abs_of_nonneg hcos_nonneg]; exact hcos_lt
  have h1 : |Real.cos (3 * u) * Real.cos (3 * v)| ≤ 1 := by
    rw [abs_mul]; nlinarith [Real.abs_cos_le_one (3 * u), Real.abs_cos_le_one (3 * v),
      abs_nonneg (Real.cos (3 * u)), abs_nonneg (Real.cos (3 * v))]
  have h2 : |Real.cos (3 * u) * Real.cos v| ≤ 1 := by
    rw [abs_mul]; nlinarith [Real.abs_cos_le_one (3 * u), Real.abs_cos_le_one v,
      abs_nonneg (Real.cos (3 * u)), abs_nonneg (Real.cos v)]
  have h3 : |Real.cos u * Real.cos (3 * v)| < 1 := by
    rw [abs_mul]
    calc |Real.cos u| * |Real.cos (3 * v)|
        ≤ |Real.cos u| * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
      _ < 1 := by linarith
  have habs_Φ : |Φ u v| < 1 := by
    unfold Φ
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have htri := abs_add_le (Real.cos (3 * u) * Real.cos (3 * v) + Real.cos (3 * u) * Real.cos v)
      (Real.cos u * Real.cos (3 * v))
    have htri2 := abs_add_le (Real.cos (3 * u) * Real.cos (3 * v)) (Real.cos (3 * u) * Real.cos v)
    linarith
  nlinarith [abs_nonneg (Φ u v), sq_abs (Φ u v)]

/-! ### Part 1: 2D Fourier integral identity -/

private lemma four_mul_cos_mul_cos (a b : ℝ) :
    ((4 * Real.cos a * Real.cos b : ℝ) : ℂ) =
      Complex.exp (Complex.I * ((a : ℂ) + (b : ℂ))) +
      Complex.exp (Complex.I * ((a : ℂ) + -(b : ℂ))) +
      Complex.exp (Complex.I * (-(a : ℂ) + (b : ℂ))) +
      Complex.exp (Complex.I * (-(a : ℂ) + -(b : ℂ))) := by
  push_cast [Complex.ofReal_cos]
  rw [Complex.cos, Complex.cos]
  have e1 : Complex.exp ((a : ℂ) * Complex.I) * Complex.exp ((b : ℂ) * Complex.I) =
      Complex.exp (Complex.I * ((a : ℂ) + (b : ℂ))) := by
    rw [← Complex.exp_add]; congr 1; ring
  have e2 : Complex.exp ((a : ℂ) * Complex.I) * Complex.exp (-(b : ℂ) * Complex.I) =
      Complex.exp (Complex.I * ((a : ℂ) + -(b : ℂ))) := by
    rw [← Complex.exp_add]; congr 1; ring
  have e3 : Complex.exp (-(a : ℂ) * Complex.I) * Complex.exp ((b : ℂ) * Complex.I) =
      Complex.exp (Complex.I * (-(a : ℂ) + (b : ℂ))) := by
    rw [← Complex.exp_add]; congr 1; ring
  have e4 : Complex.exp (-(a : ℂ) * Complex.I) * Complex.exp (-(b : ℂ) * Complex.I) =
      Complex.exp (Complex.I * (-(a : ℂ) + -(b : ℂ))) := by
    rw [← Complex.exp_add]; congr 1; ring
  linear_combination e1 + e2 + e3 + e4

private lemma twelve_mul_Φ_eq_sum_exp (u v : ℝ) :
    ((12 * Φ u v : ℝ) : ℂ) =
      ∑ s ∈ OMA.S_oeis_a329024.steps,
        Complex.exp (Complex.I * ((s.1 : ℂ) * (u : ℂ) + (s.2 : ℂ) * (v : ℂ))) := by
  have hsteps :
      ∑ s ∈ OMA.S_oeis_a329024.steps,
          Complex.exp (Complex.I * ((s.1 : ℂ) * (u : ℂ) + (s.2 : ℂ) * (v : ℂ))) =
        (Complex.exp (Complex.I * (3 * (u : ℂ) + 3 * (v : ℂ))) +
         Complex.exp (Complex.I * (3 * (u : ℂ) + -(3 * (v : ℂ)))) +
         Complex.exp (Complex.I * (-(3 * (u : ℂ)) + 3 * (v : ℂ))) +
         Complex.exp (Complex.I * (-(3 * (u : ℂ)) + -(3 * (v : ℂ))))) +
        (Complex.exp (Complex.I * (3 * (u : ℂ) + (v : ℂ))) +
         Complex.exp (Complex.I * (3 * (u : ℂ) + -(v : ℂ))) +
         Complex.exp (Complex.I * (-(3 * (u : ℂ)) + (v : ℂ))) +
         Complex.exp (Complex.I * (-(3 * (u : ℂ)) + -(v : ℂ)))) +
        (Complex.exp (Complex.I * ((u : ℂ) + 3 * (v : ℂ))) +
         Complex.exp (Complex.I * ((u : ℂ) + -(3 * (v : ℂ)))) +
         Complex.exp (Complex.I * (-(u : ℂ) + 3 * (v : ℂ))) +
         Complex.exp (Complex.I * (-(u : ℂ) + -(3 * (v : ℂ))))) := by
    unfold OMA.S_oeis_a329024.steps
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]
    simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
    ring
  rw [hsteps]
  have h1 := four_mul_cos_mul_cos (3 * u) (3 * v)
  have h2 := four_mul_cos_mul_cos (3 * u) v
  have h3 := four_mul_cos_mul_cos u (3 * v)
  have hlhs : ((12 * Φ u v : ℝ) : ℂ) =
      ((4 * Real.cos (3 * u) * Real.cos (3 * v) : ℝ) : ℂ) +
      ((4 * Real.cos (3 * u) * Real.cos v : ℝ) : ℂ) +
      ((4 * Real.cos u * Real.cos (3 * v) : ℝ) : ℂ) := by
    unfold Φ; push_cast; ring
  rw [hlhs, h1, h2, h3]
  push_cast
  ring

private lemma integral_exp_I_int_mul (k : ℤ) :
    ∫ u in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (k : ℂ) * (u : ℂ)) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, ↓reduceIte,
      intervalIntegral.integral_const, Complex.real_smul, mul_one]
    push_cast
    ring
  · simp only [hk, ↓reduceIte]
    have hIk : Complex.I * (k : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)
    let F : ℝ → ℂ := fun u => Complex.exp (Complex.I * (k : ℂ) * (u : ℂ)) / (Complex.I * (k : ℂ))
    have hderiv : ∀ u ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt F (Complex.exp (Complex.I * (k : ℂ) * (u : ℂ))) u := by
      intro u _
      have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 u := Complex.ofRealCLM.hasDerivAt
      have h2 : HasDerivAt (fun x : ℝ => Complex.I * (k : ℂ) * (x : ℂ)) (Complex.I * (k : ℂ)) u := by
        simpa [mul_one] using h1.const_mul (Complex.I * (k : ℂ))
      have h3 : HasDerivAt (fun x : ℝ => Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)))
          (Complex.exp (Complex.I * (k : ℂ) * (u : ℂ)) * (Complex.I * (k : ℂ))) u :=
        h2.cexp
      simpa [F, mul_div_cancel_right₀ _ hIk] using h3.div_const (Complex.I * (k : ℂ))
    have hint : IntervalIntegrable (fun u : ℝ => Complex.exp (Complex.I * (k : ℂ) * (u : ℂ)))
        volume (-Real.pi) Real.pi := by
      apply Continuous.intervalIntegrable
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [F]
    have hexp : Complex.exp (Complex.I * (k : ℂ) * (Real.pi : ℂ)) =
        Complex.exp (Complex.I * (k : ℂ) * ((-Real.pi : ℝ) : ℂ)) := by
      have harg : Complex.I * (k : ℂ) * (Real.pi : ℂ) =
          Complex.I * (k : ℂ) * ((-Real.pi : ℝ) : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hexp, sub_self]

private lemma a_div_144_pow_eq_integral (n : ℕ) :
    (OMA.S_oeis_a329024.a n : ℝ) / (144 : ℝ) ^ n =
      (1 / (4 * Real.pi ^ 2)) *
        ∫ u in (-Real.pi)..Real.pi, ∫ v in (-Real.pi)..Real.pi, (Φ u v) ^ (2 * n) := by
  let S := OMA.S_oeis_a329024.steps
  have hpow : ∀ u v : ℝ,
      (((12 * Φ u v) ^ (2 * n) : ℝ) : ℂ) =
        ∑ w : Fin (2 * n) → S,
          Complex.exp (Complex.I * (((∑ i, ((w i : S) : ℤ × ℤ)).1 : ℤ) : ℂ) * (u : ℂ)) *
          Complex.exp (Complex.I * (((∑ i, ((w i : S) : ℤ × ℤ)).2 : ℤ) : ℂ) * (v : ℂ)) := by
    intro u v
    rw [Complex.ofReal_pow, twelve_mul_Φ_eq_sum_exp u v]
    have hsum_coe :
        (∑ s ∈ S, Complex.exp (Complex.I * ((s.1 : ℂ) * (u : ℂ) + (s.2 : ℂ) * (v : ℂ)))) =
          ∑ s : S, Complex.exp (Complex.I * (((s : ℤ × ℤ).1 : ℂ) * (u : ℂ) +
            ((s : ℤ × ℤ).2 : ℂ) * (v : ℂ))) := by
      exact (Finset.sum_coe_sort S _).symm
    rw [hsum_coe]
    calc (∑ s : S, Complex.exp (Complex.I * (((s : ℤ × ℤ).1 : ℂ) * (u : ℂ) +
            ((s : ℤ × ℤ).2 : ℂ) * (v : ℂ)))) ^ (2 * n)
        = ∏ _i : Fin (2 * n), ∑ s : S,
            Complex.exp (Complex.I * (((s : ℤ × ℤ).1 : ℂ) * (u : ℂ) +
              ((s : ℤ × ℤ).2 : ℂ) * (v : ℂ))) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = ∑ w : Fin (2 * n) → S, ∏ i : Fin (2 * n),
            Complex.exp (Complex.I * ((((w i : S) : ℤ × ℤ).1 : ℂ) * (u : ℂ) +
              (((w i : S) : ℤ × ℤ).2 : ℂ) * (v : ℂ))) := by
          rw [Fintype.prod_sum]
      _ = ∑ w : Fin (2 * n) → S,
            Complex.exp (Complex.I * (((∑ i, ((w i : S) : ℤ × ℤ)).1 : ℤ) : ℂ) * (u : ℂ)) *
            Complex.exp (Complex.I * (((∑ i, ((w i : S) : ℤ × ℤ)).2 : ℤ) : ℂ) * (v : ℂ)) := by
          apply Finset.sum_congr rfl
          intro w _
          rw [← Complex.exp_sum, ← Complex.exp_add]
          congr 1
          rw [Prod.fst_sum, Prod.snd_sum]
          push_cast
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro i _
          ring
  have hint_complex :
      ∫ u in (-Real.pi)..Real.pi, ∫ v in (-Real.pi)..Real.pi, (((12 * Φ u v) ^ (2 * n) : ℝ) : ℂ) =
        (OMA.S_oeis_a329024.a n : ℂ) * (4 * (Real.pi : ℂ) ^ 2) := by
    have hinner : ∀ u : ℝ,
        ∫ v in (-Real.pi)..Real.pi, (((12 * Φ u v) ^ (2 * n) : ℝ) : ℂ) =
          ∑ w : Fin (2 * n) → S,
            Complex.exp (Complex.I * (((∑ i, ((w i : S) : ℤ × ℤ)).1 : ℤ) : ℂ) * (u : ℂ)) *
              (if (∑ i, ((w i : S) : ℤ × ℤ)).2 = 0 then (2 * Real.pi : ℂ) else 0) := by
      intro u
      simp_rw [hpow u]
      rw [intervalIntegral.integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro w _
        rw [intervalIntegral.integral_const_mul, integral_exp_I_int_mul]
      · intro w _
        apply Continuous.intervalIntegrable
        fun_prop
    simp_rw [hinner]
    rw [intervalIntegral.integral_finsetSum]
    · trans ∑ w : Fin (2 * n) → S,
          if ∑ i, ((w i : S) : ℤ × ℤ) = 0 then (4 * (Real.pi : ℂ) ^ 2) else 0
      · apply Finset.sum_congr rfl
        intro w _
        rw [intervalIntegral.integral_mul_const, integral_exp_I_int_mul]
        by_cases h1 : (∑ i, ((w i : S) : ℤ × ℤ)).1 = 0 <;>
        by_cases h2 : (∑ i, ((w i : S) : ℤ × ℤ)).2 = 0
        · have h0 : ∑ i, ((w i : S) : ℤ × ℤ) = 0 := Prod.ext h1 h2
          rw [if_pos h1, if_pos h2, if_pos h0]; ring
        · have h0 : ∑ i, ((w i : S) : ℤ × ℤ) ≠ 0 := fun h => h2 (congrArg Prod.snd h)
          rw [if_pos h1, if_neg h2, if_neg h0, mul_zero]
        · have h0 : ∑ i, ((w i : S) : ℤ × ℤ) ≠ 0 := fun h => h1 (congrArg Prod.fst h)
          rw [if_neg h1, if_pos h2, if_neg h0, zero_mul]
        · have h0 : ∑ i, ((w i : S) : ℤ × ℤ) ≠ 0 := fun h => h1 (congrArg Prod.fst h)
          rw [if_neg h1, if_neg h2, if_neg h0, mul_zero]
      · simp only [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_zero, add_zero]
        congr 1
        unfold OMA.S_oeis_a329024.a
        rw [Fintype.card_subtype]
    · intro w _
      apply Continuous.intervalIntegrable
      fun_prop
  have hint_real :
      ∫ u in (-Real.pi)..Real.pi, ∫ v in (-Real.pi)..Real.pi, (12 * Φ u v) ^ (2 * n) =
        (OMA.S_oeis_a329024.a n : ℝ) * (4 * Real.pi ^ 2) := by
    apply Complex.ofReal_injective
    simp_rw [intervalIntegral.integral_ofReal] at hint_complex
    rw [hint_complex]
    push_cast
    ring
  have h144 : ∀ u v : ℝ, (12 * Φ u v) ^ (2 * n) = (144 : ℝ) ^ n * (Φ u v) ^ (2 * n) := by
    intro u v
    rw [mul_pow, pow_mul]
    norm_num
  simp_rw [h144, intervalIntegral.integral_const_mul] at hint_real
  have h144_ne : (144 : ℝ) ^ n ≠ 0 := by positivity
  have hpi_ne : (4 * Real.pi ^ 2 : ℝ) ≠ 0 := by positivity
  field_simp [h144_ne, hpi_ne]
  linarith

/-! ### Part 2: Symmetry reduction to `[0, π/2]^2` -/

private lemma integral_symm {g : ℝ → ℝ} (hg : Continuous g)
    (heven : ∀ x, g (-x) = g x) (hpi : ∀ x, g (Real.pi - x) = g x) :
    ∫ x in (-Real.pi)..Real.pi, g x = 4 * ∫ x in (0 : ℝ)..(Real.pi / 2), g x := by
  have hint : ∀ a b : ℝ, IntervalIntegrable g volume a b := fun a b => hg.intervalIntegrable a b
  have h1 : ∫ x in (-Real.pi)..Real.pi, g x =
      (∫ x in (-Real.pi)..(0 : ℝ), g x) + (∫ x in (0 : ℝ)..Real.pi, g x) :=
    (intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)).symm
  have h2 : ∫ x in (-Real.pi)..(0 : ℝ), g x = ∫ x in (0 : ℝ)..Real.pi, g x := by
    have := intervalIntegral.integral_comp_neg g (a := -Real.pi) (b := 0)
    simp only [neg_zero, neg_neg] at this
    rw [← this]
    apply intervalIntegral.integral_congr
    intro x _; exact (heven x).symm
  have h3 : ∫ x in (0 : ℝ)..Real.pi, g x =
      (∫ x in (0 : ℝ)..(Real.pi / 2), g x) + (∫ x in (Real.pi / 2)..Real.pi, g x) :=
    (intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)).symm
  have h4 : ∫ x in (Real.pi / 2)..Real.pi, g x = ∫ x in (0 : ℝ)..(Real.pi / 2), g x := by
    have := intervalIntegral.integral_comp_sub_left g Real.pi (a := Real.pi / 2) (b := Real.pi)
    rw [sub_self, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at this
    rw [← this]
    apply intervalIntegral.integral_congr
    intro x _; exact (hpi x).symm
  linarith

private lemma continuous_int_Φ_pow (n : ℕ) (a b : ℝ) :
    Continuous (fun u : ℝ => ∫ v in a..b, (Φ u v) ^ (2 * n)) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact continuous_Φ.pow (2 * n)

private lemma a_div_144_pow_eq_quarter_integral (n : ℕ) :
    (OMA.S_oeis_a329024.a n : ℝ) / (144 : ℝ) ^ n =
      (4 / Real.pi ^ 2) *
        ∫ u in (0 : ℝ)..(Real.pi / 2), ∫ v in (0 : ℝ)..(Real.pi / 2), (Φ u v) ^ (2 * n) := by
  rw [a_div_144_pow_eq_integral n]
  have hinner : ∀ u : ℝ,
      ∫ v in (-Real.pi)..Real.pi, (Φ u v) ^ (2 * n) =
        4 * ∫ v in (0 : ℝ)..(Real.pi / 2), (Φ u v) ^ (2 * n) := by
    intro u
    apply integral_symm
    · exact (continuous_Φ.comp (continuous_const.prodMk continuous_id)).pow (2 * n)
    · intro v; rw [Φ_neg_right]
    · intro v; rw [Φ_pi_sub_right, neg_pow, Even.neg_one_pow (even_two_mul n), one_mul]
  simp_rw [hinner, intervalIntegral.integral_const_mul]
  let G : ℝ → ℝ := fun u => ∫ v in (0 : ℝ)..(Real.pi / 2), (Φ u v) ^ (2 * n)
  have hG_cont : Continuous G := continuous_int_Φ_pow n 0 (Real.pi / 2)
  have houter : ∫ u in (-Real.pi)..Real.pi, G u = 4 * ∫ u in (0 : ℝ)..(Real.pi / 2), G u := by
    apply integral_symm hG_cont
    · intro u; simp only [G, Φ_neg_left]
    · intro u
      simp only [G, Φ_pi_sub_left, neg_pow, Even.neg_one_pow (even_two_mul n), one_mul]
  change (1 / (4 * Real.pi ^ 2)) * (4 * ∫ u in (-Real.pi)..Real.pi, G u) =
      (4 / Real.pi ^ 2) * ∫ u in (0 : ℝ)..(Real.pi / 2), G u
  rw [houter]
  ring

/-! ### Part 3: Elementary trig and exponential inequalities -/

private lemma sin_le_self_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x := by
  have hmono : MonotoneOn (fun t => t - Real.sin t) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · fun_prop
    · fun_prop
    · intro t _
      have hd : HasDerivAt (fun s => s - Real.sin s) (1 - Real.cos t) t :=
        (hasDerivAt_id t).sub (Real.hasDerivAt_sin t)
      rw [hd.deriv]; linarith [Real.cos_le_one t]
  have h := hmono Set.self_mem_Ici hx hx
  simp only [Real.sin_zero, sub_zero] at h
  linarith

private lemma cos_lower {x : ℝ} (hx : 0 ≤ x) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  have hmono : MonotoneOn (fun t => Real.cos t - (1 - t ^ 2 / 2)) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · fun_prop
    · fun_prop
    · intro t ht
      have h1 := (Real.hasDerivAt_cos t).sub ((hasDerivAt_const t (1 : ℝ)).sub
        ((hasDerivAt_pow 2 t).div_const 2))
      have heq : -Real.sin t - (0 - (2 : ℕ) * t ^ (2 - 1) / 2) = -Real.sin t + t := by
        norm_num
      have hd : HasDerivAt (fun s => Real.cos s - (1 - s ^ 2 / 2)) (-Real.sin t + t) t := by
        rw [← heq]; exact h1
      rw [hd.deriv]
      linarith [sin_le_self_of_nonneg (le_of_lt (by simpa using ht))]
  have h := hmono Set.self_mem_Ici hx hx
  simp only [Real.cos_zero, sq, mul_zero, zero_div, sub_zero, sub_self] at h
  linarith

private lemma sin_lower {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x := by
  have hmono : MonotoneOn (fun t => Real.sin t - (t - t ^ 3 / 6)) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · fun_prop
    · fun_prop
    · intro t ht
      have h1 := (Real.hasDerivAt_sin t).sub ((hasDerivAt_id t).sub
        ((hasDerivAt_pow 3 t).div_const 6))
      have heq : Real.cos t - (1 - (3 : ℕ) * t ^ (3 - 1) / 6) =
          Real.cos t - (1 - t ^ 2 / 2) := by norm_num; ring
      have hd : HasDerivAt (fun s => Real.sin s - (s - s ^ 3 / 6))
          (Real.cos t - (1 - t ^ 2 / 2)) t := by
        rw [← heq]; exact h1
      rw [hd.deriv]
      linarith [cos_lower (le_of_lt (by simpa using ht))]
  have h := hmono Set.self_mem_Ici hx hx
  simp only [Real.sin_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    sub_self] at h
  linarith

private lemma cos_upper {x : ℝ} (hx : 0 ≤ x) : Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have hmono : MonotoneOn (fun t => 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · fun_prop
    · fun_prop
    · intro t ht
      have h1 := (((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
        ((hasDerivAt_pow 4 t).div_const 24)).sub (Real.hasDerivAt_cos t)
      have heq : 0 - (2 : ℕ) * t ^ (2 - 1) / 2 + (4 : ℕ) * t ^ (4 - 1) / 24 - -Real.sin t =
          Real.sin t - (t - t ^ 3 / 6) := by norm_num; ring
      have hd : HasDerivAt (fun s => 1 - s ^ 2 / 2 + s ^ 4 / 24 - Real.cos s)
          (Real.sin t - (t - t ^ 3 / 6)) t := by
        rw [← heq]; exact h1
      rw [hd.deriv]
      linarith [sin_lower (le_of_lt (by simpa using ht))]
  have h := hmono Set.self_mem_Ici hx hx
  simp only [Real.cos_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    sub_zero, add_zero, sub_self] at h
  linarith

private lemma exp_neg_le_quad {y : ℝ} (hy : 0 ≤ y) : Real.exp (-y) ≤ 1 - y + y ^ 2 / 2 := by
  have hmono : MonotoneOn (fun t => 1 - t + t ^ 2 / 2 - Real.exp (-t)) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · fun_prop
    · fun_prop
    · intro t _
      have h1 := (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add
        ((hasDerivAt_pow 2 t).div_const 2)).sub ((hasDerivAt_id t).neg.exp)
      have heq : 0 - 1 + (2 : ℕ) * t ^ (2 - 1) / 2 - Real.exp (-t) * -1 =
          -1 + t + Real.exp (-t) := by norm_num
      have hd : HasDerivAt (fun s => 1 - s + s ^ 2 / 2 - Real.exp (-s))
          (-1 + t + Real.exp (-t)) t := by
        rw [← heq]; exact h1
      rw [hd.deriv]
      linarith [Real.add_one_le_exp (-t)]
  have h := hmono Set.self_mem_Ici hy hy
  simp only [neg_zero, Real.exp_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div, add_zero, sub_self] at h
  linarith

private lemma prod_quad_le {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    (1 - a + a ^ 2 / 6) * (1 - b + b ^ 2 / 6) ≤ 1 - a - b + (a + b) ^ 2 := by
  have h1 : 0 ≤ a * b ^ 2 := mul_nonneg ha0 (sq_nonneg b)
  have h2 : 0 ≤ b * a ^ 2 := mul_nonneg hb0 (sq_nonneg a)
  have h3 : a ^ 2 * b ^ 2 ≤ a * b := by
    have hab1 : a * b ≤ 1 := by nlinarith only [ha0, ha1, hb0, hb1]
    nlinarith only [mul_nonneg ha0 hb0, hab1]
  nlinarith only [h1, h2, h3, sq_nonneg a, sq_nonneg b]

private lemma Φ_bounds_on_square {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 19 / 6) :
    ∃ δ : ℝ, 0 < δ ∧ δ < Real.pi / 2 ∧
      ∀ u ∈ Set.Icc 0 δ, ∀ v ∈ Set.Icc 0 δ,
        Real.exp (-(19 / 6 + ε) * (u ^ 2 + v ^ 2)) ≤ Φ u v ∧
        Φ u v ≤ Real.exp (-(19 / 6 - ε) * (u ^ 2 + v ^ 2)) := by
  let δ := min (1 / 10 : ℝ) (Real.sqrt (ε / 42))
  have hδ0 : 0 < δ := lt_min (by norm_num) (Real.sqrt_pos.mpr (by positivity))
  have hδ_le : δ ≤ 1 / 10 := min_le_left _ _
  have hδ_pi : δ < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hδ_sq : 42 * δ ^ 2 ≤ ε := by
    have hle : δ ≤ Real.sqrt (ε / 42) := min_le_right _ _
    have hsq : δ ^ 2 ≤ (Real.sqrt (ε / 42)) ^ 2 :=
      pow_le_pow_left₀ hδ0.le hle 2
    rw [Real.sq_sqrt (by positivity)] at hsq
    linarith
  refine ⟨δ, hδ0, hδ_pi, fun u hu v hv => ?_⟩
  have hu0 : 0 ≤ u := hu.1
  have hu1 : u ≤ 1 / 10 := hu.2.trans hδ_le
  have hv0 : 0 ≤ v := hv.1
  have hv1 : v ≤ 1 / 10 := hv.2.trans hδ_le
  have huv_sq : u ^ 2 + v ^ 2 ≤ 2 * δ ^ 2 := by
    nlinarith only [hu.1, hu.2, hv.1, hv.2]
  have hu2_le : (3 * u) ^ 2 / 2 ≤ 1 := by nlinarith only [hu0, hu1]
  have hv2_le : (3 * v) ^ 2 / 2 ≤ 1 := by nlinarith only [hv0, hv1]
  have hu1_le : u ^ 2 / 2 ≤ 1 := by nlinarith only [hu0, hu1]
  have hv1_le : v ^ 2 / 2 ≤ 1 := by nlinarith only [hv0, hv1]
  -- Lower bound on Φ(u, v)
  have hc3u := cos_lower (by linarith only [hu0] : 0 ≤ 3 * u)
  have hc3v := cos_lower (by linarith only [hv0] : 0 ≤ 3 * v)
  have hcu := cos_lower hu0
  have hcv := cos_lower hv0
  have hΦ_lo : 1 - (19 / 6 : ℝ) * (u ^ 2 + v ^ 2) ≤ Φ u v := by
    have hp1 : (1 - (3 * u) ^ 2 / 2) * (1 - (3 * v) ^ 2 / 2) ≤ Real.cos (3 * u) * Real.cos (3 * v) :=
      mul_le_mul hc3u hc3v (by linarith only [hv2_le]) (by linarith only [hc3u, hu2_le])
    have hp2 : (1 - (3 * u) ^ 2 / 2) * (1 - v ^ 2 / 2) ≤ Real.cos (3 * u) * Real.cos v :=
      mul_le_mul hc3u hcv (by linarith only [hv1_le]) (by linarith only [hc3u, hu2_le])
    have hp3 : (1 - u ^ 2 / 2) * (1 - (3 * v) ^ 2 / 2) ≤ Real.cos u * Real.cos (3 * v) :=
      mul_le_mul hcu hc3v (by linarith only [hv2_le]) (by linarith only [hcu, hu1_le])
    have hprod_nn : 0 ≤ u ^ 2 * v ^ 2 := mul_nonneg (sq_nonneg u) (sq_nonneg v)
    unfold Φ
    linarith only [hp1, hp2, hp3, hprod_nn]
  -- Upper bound on Φ(u, v)
  have hΦ_hi : Φ u v ≤ 1 - (19 / 6 : ℝ) * (u ^ 2 + v ^ 2) + 21 * (u ^ 2 + v ^ 2) ^ 2 := by
    have hc3u_hi := cos_upper (by linarith only [hu0] : 0 ≤ 3 * u)
    have hc3v_hi := cos_upper (by linarith only [hv0] : 0 ≤ 3 * v)
    have hcu_hi := cos_upper hu0
    have hcv_hi := cos_upper hv0
    have hc3u_nn : 0 ≤ Real.cos (3 * u) := by linarith only [hc3u, hu2_le]
    have hc3v_nn : 0 ≤ Real.cos (3 * v) := by linarith only [hc3v, hv2_le]
    have hcu_nn : 0 ≤ Real.cos u := by linarith only [hcu, hu1_le]
    have hcv_nn : 0 ≤ Real.cos v := by linarith only [hcv, hv1_le]
    have hrw : ∀ x : ℝ, 1 - x ^ 2 / 2 + x ^ 4 / 24 = 1 - (x ^ 2 / 2) + (x ^ 2 / 2) ^ 2 / 6 := by
      intro x; ring
    have h1 : Real.cos (3 * u) * Real.cos (3 * v) ≤
        1 - (3 * u) ^ 2 / 2 - (3 * v) ^ 2 / 2 + ((3 * u) ^ 2 / 2 + (3 * v) ^ 2 / 2) ^ 2 := by
      calc Real.cos (3 * u) * Real.cos (3 * v)
          ≤ (1 - (3 * u) ^ 2 / 2 + (3 * u) ^ 4 / 24) * (1 - (3 * v) ^ 2 / 2 + (3 * v) ^ 4 / 24) :=
            mul_le_mul hc3u_hi hc3v_hi hc3v_nn (by linarith only [hc3u_nn, hc3u_hi])
        _ ≤ 1 - (3 * u) ^ 2 / 2 - (3 * v) ^ 2 / 2 + ((3 * u) ^ 2 / 2 + (3 * v) ^ 2 / 2) ^ 2 := by
            rw [hrw, hrw]; exact prod_quad_le (by positivity) hu2_le (by positivity) hv2_le
    have h2 : Real.cos (3 * u) * Real.cos v ≤
        1 - (3 * u) ^ 2 / 2 - v ^ 2 / 2 + ((3 * u) ^ 2 / 2 + v ^ 2 / 2) ^ 2 := by
      calc Real.cos (3 * u) * Real.cos v
          ≤ (1 - (3 * u) ^ 2 / 2 + (3 * u) ^ 4 / 24) * (1 - v ^ 2 / 2 + v ^ 4 / 24) :=
            mul_le_mul hc3u_hi hcv_hi hcv_nn (by linarith only [hc3u_nn, hc3u_hi])
        _ ≤ 1 - (3 * u) ^ 2 / 2 - v ^ 2 / 2 + ((3 * u) ^ 2 / 2 + v ^ 2 / 2) ^ 2 := by
            rw [hrw, hrw]; exact prod_quad_le (by positivity) hu2_le (by positivity) hv1_le
    have h3 : Real.cos u * Real.cos (3 * v) ≤
        1 - u ^ 2 / 2 - (3 * v) ^ 2 / 2 + (u ^ 2 / 2 + (3 * v) ^ 2 / 2) ^ 2 := by
      calc Real.cos u * Real.cos (3 * v)
          ≤ (1 - u ^ 2 / 2 + u ^ 4 / 24) * (1 - (3 * v) ^ 2 / 2 + (3 * v) ^ 4 / 24) :=
            mul_le_mul hcu_hi hc3v_hi hc3v_nn (by linarith only [hcu_nn, hcu_hi])
        _ ≤ 1 - u ^ 2 / 2 - (3 * v) ^ 2 / 2 + (u ^ 2 / 2 + (3 * v) ^ 2 / 2) ^ 2 := by
            rw [hrw, hrw]; exact prod_quad_le (by positivity) hu1_le (by positivity) hv2_le
    have hsq1 : ((3 * u) ^ 2 / 2 + (3 * v) ^ 2 / 2) ^ 2 ≤ 21 * (u ^ 2 + v ^ 2) ^ 2 := by
      have : (3 * u) ^ 2 / 2 + (3 * v) ^ 2 / 2 = (9 / 2 : ℝ) * (u ^ 2 + v ^ 2) := by ring
      rw [this, mul_pow]
      nlinarith only [sq_nonneg (u ^ 2 + v ^ 2)]
    have hsq2 : ((3 * u) ^ 2 / 2 + v ^ 2 / 2) ^ 2 ≤ 21 * (u ^ 2 + v ^ 2) ^ 2 := by
      have hle : (3 * u) ^ 2 / 2 + v ^ 2 / 2 ≤ (9 / 2 : ℝ) * (u ^ 2 + v ^ 2) := by
        nlinarith only [sq_nonneg u, sq_nonneg v]
      have hnn : 0 ≤ (3 * u) ^ 2 / 2 + v ^ 2 / 2 := by positivity
      calc ((3 * u) ^ 2 / 2 + v ^ 2 / 2) ^ 2
          ≤ ((9 / 2 : ℝ) * (u ^ 2 + v ^ 2)) ^ 2 := pow_le_pow_left₀ hnn hle 2
        _ ≤ 21 * (u ^ 2 + v ^ 2) ^ 2 := by rw [mul_pow]; nlinarith only [sq_nonneg (u ^ 2 + v ^ 2)]
    have hsq3 : (u ^ 2 / 2 + (3 * v) ^ 2 / 2) ^ 2 ≤ 21 * (u ^ 2 + v ^ 2) ^ 2 := by
      have hle : u ^ 2 / 2 + (3 * v) ^ 2 / 2 ≤ (9 / 2 : ℝ) * (u ^ 2 + v ^ 2) := by
        nlinarith only [sq_nonneg u, sq_nonneg v]
      have hnn : 0 ≤ u ^ 2 / 2 + (3 * v) ^ 2 / 2 := by positivity
      calc (u ^ 2 / 2 + (3 * v) ^ 2 / 2) ^ 2
          ≤ ((9 / 2 : ℝ) * (u ^ 2 + v ^ 2)) ^ 2 := pow_le_pow_left₀ hnn hle 2
        _ ≤ 21 * (u ^ 2 + v ^ 2) ^ 2 := by rw [mul_pow]; nlinarith only [sq_nonneg (u ^ 2 + v ^ 2)]
    unfold Φ
    linarith only [h1, h2, h3, hsq1, hsq2, hsq3]
  constructor
  · -- Lower exponential bound
    let y := (19 / 6 + ε) * (u ^ 2 + v ^ 2)
    have hy : 0 ≤ y := by positivity
    have hexp := exp_neg_le_quad hy
    have hcoeff : (19 / 6 + ε) ^ 2 ≤ 42 := by nlinarith only [hε0, hε1]
    have hy2 : y ^ 2 / 2 ≤ ε * (u ^ 2 + v ^ 2) := by
      dsimp only [y]
      calc ((19 / 6 + ε) * (u ^ 2 + v ^ 2)) ^ 2 / 2
          = ((19 / 6 + ε) ^ 2 * (u ^ 2 + v ^ 2) / 2) * (u ^ 2 + v ^ 2) := by ring
        _ ≤ (42 * (2 * δ ^ 2) / 2) * (u ^ 2 + v ^ 2) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            nlinarith only [hcoeff, huv_sq, sq_nonneg u, sq_nonneg v]
        _ = (42 * δ ^ 2) * (u ^ 2 + v ^ 2) := by ring
        _ ≤ ε * (u ^ 2 + v ^ 2) := mul_le_mul_of_nonneg_right hδ_sq (by positivity)
    have hlin : 1 - y + y ^ 2 / 2 ≤ 1 - (19 / 6 : ℝ) * (u ^ 2 + v ^ 2) := by
      dsimp only [y] at hy2 ⊢
      linarith only [hy2]
    have heq : -(19 / 6 + ε) * (u ^ 2 + v ^ 2) = -y := by dsimp only [y]; ring
    rw [heq]
    linarith only [hexp, hlin, hΦ_lo]
  · -- Upper exponential bound
    have herr : 21 * (u ^ 2 + v ^ 2) ^ 2 ≤ ε * (u ^ 2 + v ^ 2) := by
      calc 21 * (u ^ 2 + v ^ 2) ^ 2
          = (21 * (u ^ 2 + v ^ 2)) * (u ^ 2 + v ^ 2) := by ring
        _ ≤ (21 * (2 * δ ^ 2)) * (u ^ 2 + v ^ 2) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            linarith only [huv_sq]
        _ = (42 * δ ^ 2) * (u ^ 2 + v ^ 2) := by ring
        _ ≤ ε * (u ^ 2 + v ^ 2) := mul_le_mul_of_nonneg_right hδ_sq (by positivity)
    calc Φ u v
        ≤ 1 + (-(19 / 6 - ε) * (u ^ 2 + v ^ 2)) := by linarith only [hΦ_hi, herr]
      _ ≤ Real.exp (-(19 / 6 - ε) * (u ^ 2 + v ^ 2)) := by
          linarith only [Real.add_one_le_exp (-(19 / 6 - ε) * (u ^ 2 + v ^ 2))]

/-! ### Part 4: Tail bound and 2D Gaussian integral limit -/

private lemma exists_tail_bound {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < Real.pi / 2) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧
      ∀ n : ℕ,
        0 ≤ (∫ u in (0 : ℝ)..δ, ∫ v in δ..(Real.pi / 2), (Φ u v) ^ (2 * n)) +
            (∫ u in δ..(Real.pi / 2), ∫ v in (0 : ℝ)..(Real.pi / 2), (Φ u v) ^ (2 * n)) ∧
        (∫ u in (0 : ℝ)..δ, ∫ v in δ..(Real.pi / 2), (Φ u v) ^ (2 * n)) +
            (∫ u in δ..(Real.pi / 2), ∫ v in (0 : ℝ)..(Real.pi / 2), (Φ u v) ^ (2 * n)) ≤
          (Real.pi / 2) ^ 2 * r ^ n := by
  let K : Set (ℝ × ℝ) := Set.Icc δ (Real.pi / 2) ×ˢ Set.Icc 0 (Real.pi / 2)
  have hK_compact : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_ne : K.Nonempty := ⟨(δ, 0), ⟨le_rfl, hδ1.le⟩, ⟨le_rfl, by linarith [Real.pi_pos]⟩⟩
  have hcont : ContinuousOn (fun p : ℝ × ℝ => (Φ p.1 p.2) ^ 2) K :=
    (continuous_Φ.pow 2).continuousOn
  obtain ⟨p₀, hp₀K, hp₀max⟩ := hK_compact.exists_isMaxOn hK_ne hcont
  let r := (Φ p₀.1 p₀.2) ^ 2
  have hr0 : 0 ≤ r := sq_nonneg _
  have hr1 : r < 1 := sq_Φ_lt_one (lt_of_lt_of_le hδ0 hp₀K.1.1) hp₀K.1.2
  refine ⟨r, hr0, hr1, fun n => ?_⟩
  have hpow_nonneg : ∀ u v : ℝ, 0 ≤ (Φ u v) ^ (2 * n) := fun u v => by
    rw [pow_mul]; exact pow_nonneg (sq_nonneg _) n
  have hpow_le_K : ∀ u v : ℝ, (u, v) ∈ K → (Φ u v) ^ (2 * n) ≤ r ^ n := by
    intro u v huv
    rw [pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) (hp₀max huv) n
  have h1_nn : 0 ≤ ∫ u in (0 : ℝ)..δ, ∫ v in δ..(Real.pi / 2), (Φ u v) ^ (2 * n) := by
    apply intervalIntegral.integral_nonneg hδ0.le
    intro u _
    apply intervalIntegral.integral_nonneg hδ1.le
    intro v _
    exact hpow_nonneg u v
  have h2_nn : 0 ≤ ∫ u in δ..(Real.pi / 2), ∫ v in (0 : ℝ)..(Real.pi / 2), (Φ u v) ^ (2 * n) := by
    apply intervalIntegral.integral_nonneg hδ1.le
    intro u _
    apply intervalIntegral.integral_nonneg (by linarith [Real.pi_pos])
    intro v _
    exact hpow_nonneg u v
  have h1_le : ∫ u in (0 : ℝ)..δ, ∫ v in δ..(Real.pi / 2), (Φ u v) ^ (2 * n) ≤
      δ * (Real.pi / 2 - δ) * r ^ n := by
    have hinner : ∀ u ∈ Set.Icc (0 : ℝ) δ,
        ∫ v in δ..(Real.pi / 2), (Φ u v) ^ (2 * n) ≤ (Real.pi / 2 - δ) * r ^ n := by
      intro u hu
      calc ∫ v in δ..(Real.pi / 2), (Φ u v) ^ (2 * n)
          ≤ ∫ _v in δ..(Real.pi / 2), r ^ n := by
            apply intervalIntegral.integral_mono_on hδ1.le
            · exact ((continuous_Φ.comp (continuous_const.prodMk continuous_id)).pow _).intervalIntegrable _ _
            · exact intervalIntegrable_const
            · intro v hv
              rw [Φ_symm]
              exact hpow_le_K v u ⟨hv, ⟨hu.1, hu.2.trans hδ1.le⟩⟩
        _ = (Real.pi / 2 - δ) * r ^ n := by simp [smul_eq_mul]
    calc ∫ u in (0 : ℝ)..δ, ∫ v in δ..(Real.pi / 2), (Φ u v) ^ (2 * n)
        ≤ ∫ _u in (0 : ℝ)..δ, (Real.pi / 2 - δ) * r ^ n := by
          apply intervalIntegral.integral_mono_on hδ0.le
          · exact (continuous_int_Φ_pow n δ (Real.pi / 2)).intervalIntegrable _ _
          · exact intervalIntegrable_const
          · exact hinner
      _ = δ * (Real.pi / 2 - δ) * r ^ n := by simp [smul_eq_mul]; ring
  have h2_le : ∫ u in δ..(Real.pi / 2), ∫ v in (0 : ℝ)..(Real.pi / 2), (Φ u v) ^ (2 * n) ≤
      (Real.pi / 2 - δ) * (Real.pi / 2) * r ^ n := by
    have hinner : ∀ u ∈ Set.Icc δ (Real.pi / 2),
        ∫ v in (0 : ℝ)..(Real.pi / 2), (Φ u v) ^ (2 * n) ≤ (Real.pi / 2) * r ^ n := by
      intro u hu
      calc ∫ v in (0 : ℝ)..(Real.pi / 2), (Φ u v) ^ (2 * n)
          ≤ ∫ _v in (0 : ℝ)..(Real.pi / 2), r ^ n := by
            apply intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
            · exact ((continuous_Φ.comp (continuous_const.prodMk continuous_id)).pow _).intervalIntegrable _ _
            · exact intervalIntegrable_const
            · intro v hv; exact hpow_le_K u v ⟨hu, hv⟩
        _ = (Real.pi / 2) * r ^ n := by simp [smul_eq_mul]
    calc ∫ u in δ..(Real.pi / 2), ∫ v in (0 : ℝ)..(Real.pi / 2), (Φ u v) ^ (2 * n)
        ≤ ∫ _u in δ..(Real.pi / 2), (Real.pi / 2) * r ^ n := by
          apply intervalIntegral.integral_mono_on hδ1.le
          · exact (continuous_int_Φ_pow n 0 (Real.pi / 2)).intervalIntegrable _ _
          · exact intervalIntegrable_const
          · exact hinner
      _ = (Real.pi / 2 - δ) * (Real.pi / 2) * r ^ n := by simp [smul_eq_mul]; ring
  refine ⟨add_nonneg h1_nn h2_nn, ?_⟩
  have harea : δ * (Real.pi / 2 - δ) + (Real.pi / 2 - δ) * (Real.pi / 2) ≤ (Real.pi / 2) ^ 2 := by
    nlinarith [sq_nonneg δ]
  nlinarith [pow_nonneg hr0 n]

private lemma tendsto_gaussian_sq (c δ : ℝ) (hc : 0 < c) (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => (n : ℝ) *
      ∫ u in (0 : ℝ)..δ, ∫ v in (0 : ℝ)..δ,
        Real.exp (-2 * (n : ℝ) * c * (u ^ 2 + v ^ 2)))
      atTop (𝓝 (Real.pi / (8 * c))) := by
  have hgauss_tendsto :
      Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, Real.exp (-(t ^ 2)))
        atTop (𝓝 (Real.sqrt Real.pi / 2)) := by
    have hint : IntegrableOn (fun t : ℝ => Real.exp (-(t ^ 2))) (Set.Ioi 0) volume := by
      simpa using (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).integrableOn
    have ht := intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hint tendsto_id
    have hval : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(t ^ 2)) = Real.sqrt Real.pi / 2 := by
      simpa using integral_gaussian_Ioi (1 : ℝ)
    simpa [hval] using ht
  have hR_tendsto : Tendsto (fun n : ℕ => Real.sqrt (2 * (n : ℝ) * c) * δ) atTop atTop := by
    have h1 : Tendsto (fun n : ℕ => (2 * c) * (n : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun n : ℕ => 2 * (n : ℝ) * c) atTop atTop := by
      convert h1 using 1; ext n; ring
    have h3 : Tendsto (fun n : ℕ => Real.sqrt (2 * (n : ℝ) * c)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp h2
    exact Tendsto.atTop_mul_const hδ h3
  have hI_tendsto :
      Tendsto (fun n : ℕ => ∫ t in (0 : ℝ)..(Real.sqrt (2 * (n : ℝ) * c) * δ), Real.exp (-(t ^ 2)))
        atTop (𝓝 (Real.sqrt Real.pi / 2)) :=
    hgauss_tendsto.comp hR_tendsto
  have hlim : Tendsto
      (fun n : ℕ => (1 / (2 * c)) *
        (∫ t in (0 : ℝ)..(Real.sqrt (2 * (n : ℝ) * c) * δ), Real.exp (-(t ^ 2))) ^ 2)
      atTop (𝓝 (Real.pi / (8 * c))) := by
    have hsq := (hI_tendsto.pow 2).const_mul (1 / (2 * c))
    convert hsq using 1
    rw [div_pow, Real.sq_sqrt Real.pi_pos.le]
    ring
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  let A : ℝ := 2 * (n : ℝ) * c
  have hA_pos : 0 < A := by positivity
  have hfactor :
      ∫ u in (0 : ℝ)..δ, ∫ v in (0 : ℝ)..δ, Real.exp (-A * (u ^ 2 + v ^ 2)) =
        (∫ u in (0 : ℝ)..δ, Real.exp (-A * u ^ 2)) ^ 2 := by
    have hsplit : ∀ u v : ℝ, Real.exp (-A * (u ^ 2 + v ^ 2)) =
        Real.exp (-A * u ^ 2) * Real.exp (-A * v ^ 2) := by
      intro u v; rw [← Real.exp_add]; congr 1; ring
    simp_rw [hsplit, intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const, sq]
  have hsub :
      ∫ u in (0 : ℝ)..δ, Real.exp (-A * u ^ 2) =
        (Real.sqrt A)⁻¹ * ∫ t in (0 : ℝ)..(Real.sqrt A * δ), Real.exp (-(t ^ 2)) := by
    have hsqrt_ne : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA_pos).ne'
    have h1 := intervalIntegral.integral_comp_mul_left
      (fun t : ℝ => Real.exp (-(t ^ 2))) (a := 0) (b := δ) (c := Real.sqrt A) hsqrt_ne
    simp only [mul_zero, smul_eq_mul] at h1
    rw [← h1]
    apply intervalIntegral.integral_congr
    intro u _
    dsimp only
    congr 1
    rw [mul_pow, Real.sq_sqrt hA_pos.le]
    ring
  have hrew : ∀ u v : ℝ, Real.exp (-2 * (n : ℝ) * c * (u ^ 2 + v ^ 2)) =
      Real.exp (-A * (u ^ 2 + v ^ 2)) := by
    intro u v; congr 1; dsimp only [A]; ring
  simp_rw [hrew]
  rw [hfactor, hsub, mul_pow, inv_pow, Real.sq_sqrt hA_pos.le]
  dsimp only [A]
  have h2c : (2 * c) ≠ 0 := by positivity
  field_simp [hn_pos.ne', h2c]

/-! ### Part 5: Main asymptotic limit -/

private lemma tendsto_scaled_a :
    Tendsto (fun n : ℕ => (n : ℝ) * ((OMA.S_oeis_a329024.a n : ℝ) / (144 : ℝ) ^ n))
      atTop (𝓝 (3 / (19 * Real.pi))) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  -- Choose ε ∈ (0, 19/6) so that 1/(2*π*(19/6 ± ε)) is within η/2 of 3/(19*π)
  have hcont_L : ContinuousAt (fun c : ℝ => 1 / (2 * Real.pi * c)) (19 / 6 : ℝ) := by
    apply ContinuousAt.div continuousAt_const
    · fun_prop
    · positivity
  have hL_val : (1 : ℝ) / (2 * Real.pi * (19 / 6 : ℝ)) = 3 / (19 * Real.pi) := by ring
  rw [Metric.continuousAt_iff] at hcont_L
  obtain ⟨ε₀, hε₀_pos, hε₀⟩ := hcont_L (η / 2) (by positivity)
  let ε := min (ε₀ / 2) (1 : ℝ)
  have hε0 : 0 < ε := lt_min (by positivity) (by norm_num)
  have hε1 : ε < 19 / 6 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hε_lt : ε < ε₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hL_plus : |1 / (2 * Real.pi * (19 / 6 + ε)) - 3 / (19 * Real.pi)| < η / 2 := by
    rw [← hL_val]
    have h := hε₀ (x := 19 / 6 + ε) (by
      rw [Real.dist_eq, show (19 / 6 : ℝ) + ε - 19 / 6 = ε by ring, abs_of_pos hε0]; exact hε_lt)
    simpa [Real.dist_eq] using h
  have hL_minus : |1 / (2 * Real.pi * (19 / 6 - ε)) - 3 / (19 * Real.pi)| < η / 2 := by
    rw [← hL_val]
    have h := hε₀ (x := 19 / 6 - ε) (by
      rw [Real.dist_eq, show (19 / 6 : ℝ) - ε - 19 / 6 = -ε by ring, abs_neg, abs_of_pos hε0]
      exact hε_lt)
    simpa [Real.dist_eq] using h
  obtain ⟨δ, hδ0, hδ1, hΦ_bounds⟩ := Φ_bounds_on_square hε0 hε1
  obtain ⟨r, hr0, hr1, htail⟩ := exists_tail_bound hδ0 hδ1
  -- Lower bound sequence converges to 1 / (2 * π * (19/6 + ε))
  have hlo_tendsto :
      Tendsto (fun n : ℕ => (4 / Real.pi ^ 2) * ((n : ℝ) *
        ∫ u in (0 : ℝ)..δ, ∫ v in (0 : ℝ)..δ,
          Real.exp (-2 * (n : ℝ) * (19 / 6 + ε) * (u ^ 2 + v ^ 2))))
        atTop (𝓝 (1 / (2 * Real.pi * (19 / 6 + ε)))) := by
    have h := (tendsto_gaussian_sq (19 / 6 + ε) δ (by linarith) hδ0).const_mul (4 / Real.pi ^ 2)
    convert h using 2
    field_simp [Real.pi_ne_zero]
    ring
  -- Upper bound sequence converges to 1 / (2 * π * (19/6 - ε))
  have htail_tendsto :
      Tendsto (fun n : ℕ => (4 / Real.pi ^ 2) * ((n : ℝ) * ((Real.pi / 2) ^ 2 * r ^ n)))
        atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ => (n : ℝ) ^ 1 * r ^ n) atTop (𝓝 0) :=
      tendsto_pow_const_mul_const_pow_of_lt_one 1 hr0 hr1
    have h1 : Tendsto (fun n : ℕ => (4 / Real.pi ^ 2) * (Real.pi / 2) ^ 2 * ((n : ℝ) ^ 1 * r ^ n))
        atTop (𝓝 ((4 / Real.pi ^ 2) * (Real.pi / 2) ^ 2 * 0)) := h0.const_mul _
    simp only [mul_zero, pow_one] at h1
    convert h1 using 1
    ext n; ring
  have hhi_tendsto :
      Tendsto (fun n : ℕ =>
        (4 / Real.pi ^ 2) * ((n : ℝ) *
          ∫ u in (0 : ℝ)..δ, ∫ v in (0 : ℝ)..δ,
            Real.exp (-2 * (n : ℝ) * (19 / 6 - ε) * (u ^ 2 + v ^ 2))) +
        (4 / Real.pi ^ 2) * ((n : ℝ) * ((Real.pi / 2) ^ 2 * r ^ n)))
        atTop (𝓝 (1 / (2 * Real.pi * (19 / 6 - ε)))) := by
    have h := (tendsto_gaussian_sq (19 / 6 - ε) δ (by linarith) hδ0).const_mul (4 / Real.pi ^ 2)
    have hsum := h.add htail_tendsto
    convert hsum using 2
    rw [add_zero]
    field_simp [Real.pi_ne_zero]
    ring
  have hev_lo : ∀ᶠ n : ℕ in atTop,
      3 / (19 * Real.pi) - η <
        (4 / Real.pi ^ 2) * ((n : ℝ) *
          ∫ u in (0 : ℝ)..δ, ∫ v in (0 : ℝ)..δ,
            Real.exp (-2 * (n : ℝ) * (19 / 6 + ε) * (u ^ 2 + v ^ 2))) := by
    have hlt : 3 / (19 * Real.pi) - η < 1 / (2 * Real.pi * (19 / 6 + ε)) := by
      linarith [(abs_lt.mp hL_plus).1]
    exact hlo_tendsto.eventually (Ioi_mem_nhds hlt)
  have hev_hi : ∀ᶠ n : ℕ in atTop,
      (4 / Real.pi ^ 2) * ((n : ℝ) *
        ∫ u in (0 : ℝ)..δ, ∫ v in (0 : ℝ)..δ,
          Real.exp (-2 * (n : ℝ) * (19 / 6 - ε) * (u ^ 2 + v ^ 2))) +
      (4 / Real.pi ^ 2) * ((n : ℝ) * ((Real.pi / 2) ^ 2 * r ^ n)) <
        3 / (19 * Real.pi) + η := by
    have hlt : 1 / (2 * Real.pi * (19 / 6 - ε)) < 3 / (19 * Real.pi) + η := by
      linarith [(abs_lt.mp hL_minus).2]
    exact hhi_tendsto.eventually (Iio_mem_nhds hlt)
  obtain ⟨N, hN⟩ := (hev_lo.and hev_hi).exists_forall_of_atTop
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hlo_n, hhi_n⟩ := hN n hn
  -- Split the quarter integral into [0, δ]^2 + tail
  have hsplit :
      ∫ u in (0 : ℝ)..(Real.pi / 2), ∫ v in (0 : ℝ)..(Real.pi / 2), (Φ u v) ^ (2 * n) =
        (∫ u in (0 : ℝ)..δ, ∫ v in (0 : ℝ)..δ, (Φ u v) ^ (2 * n)) +
        ((∫ u in (0 : ℝ)..δ, ∫ v in δ..(Real.pi / 2), (Φ u v) ^ (2 * n)) +
         (∫ u in δ..(Real.pi / 2), ∫ v in (0 : ℝ)..(Real.pi / 2), (Φ u v) ^ (2 * n))) := by
    have houter := (intervalIntegral.integral_add_adjacent_intervals
      (μ := volume) (a := (0 : ℝ)) (b := δ) (c := Real.pi / 2)
      (f := fun u => ∫ v in (0 : ℝ)..(Real.pi / 2), (Φ u v) ^ (2 * n))
      ((continuous_int_Φ_pow n 0 (Real.pi / 2)).intervalIntegrable _ _)
      ((continuous_int_Φ_pow n 0 (Real.pi / 2)).intervalIntegrable _ _)).symm
    have hinner : ∀ u : ℝ,
        ∫ v in (0 : ℝ)..(Real.pi / 2), (Φ u v) ^ (2 * n) =
          (∫ v in (0 : ℝ)..δ, (Φ u v) ^ (2 * n)) +
          (∫ v in δ..(Real.pi / 2), (Φ u v) ^ (2 * n)) := by
      intro u
      exact (intervalIntegral.integral_add_adjacent_intervals
        (((continuous_Φ.comp (continuous_const.prodMk continuous_id)).pow _).intervalIntegrable _ _)
        (((continuous_Φ.comp (continuous_const.prodMk continuous_id)).pow _).intervalIntegrable _ _)).symm
    rw [houter]
    simp_rw [hinner]
    rw [intervalIntegral.integral_add]
    · ring
    · exact (continuous_int_Φ_pow n 0 δ).intervalIntegrable _ _
    · exact (continuous_int_Φ_pow n δ (Real.pi / 2)).intervalIntegrable _ _
  -- Bound the core integral on [0, δ]^2
  have hcore_lo :
      ∫ u in (0 : ℝ)..δ, ∫ v in (0 : ℝ)..δ,
        Real.exp (-2 * (n : ℝ) * (19 / 6 + ε) * (u ^ 2 + v ^ 2)) ≤
      ∫ u in (0 : ℝ)..δ, ∫ v in (0 : ℝ)..δ, (Φ u v) ^ (2 * n) := by
    apply intervalIntegral.integral_mono_on hδ0.le
    · apply Continuous.intervalIntegrable
      apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      fun_prop
    · exact (continuous_int_Φ_pow n 0 δ).intervalIntegrable _ _
    · intro u hu
      apply intervalIntegral.integral_mono_on hδ0.le
      · apply Continuous.intervalIntegrable; fun_prop
      · exact ((continuous_Φ.comp (continuous_const.prodMk continuous_id)).pow _).intervalIntegrable _ _
      · intro v hv
        have hle := (hΦ_bounds u hu v hv).1
        have hpow := pow_le_pow_left₀ (Real.exp_pos _).le hle (2 * n)
        rw [← Real.exp_nat_mul] at hpow
        convert hpow using 1
        congr 1; push_cast; ring
  have hcore_hi :
      ∫ u in (0 : ℝ)..δ, ∫ v in (0 : ℝ)..δ, (Φ u v) ^ (2 * n) ≤
      ∫ u in (0 : ℝ)..δ, ∫ v in (0 : ℝ)..δ,
        Real.exp (-2 * (n : ℝ) * (19 / 6 - ε) * (u ^ 2 + v ^ 2)) := by
    apply intervalIntegral.integral_mono_on hδ0.le
    · exact (continuous_int_Φ_pow n 0 δ).intervalIntegrable _ _
    · apply Continuous.intervalIntegrable
      apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      fun_prop
    · intro u hu
      apply intervalIntegral.integral_mono_on hδ0.le
      · exact ((continuous_Φ.comp (continuous_const.prodMk continuous_id)).pow _).intervalIntegrable _ _
      · apply Continuous.intervalIntegrable; fun_prop
      · intro v hv
        have hbounds := hΦ_bounds u hu v hv
        have hΦ_nn : 0 ≤ Φ u v := le_trans (Real.exp_pos _).le hbounds.1
        have hpow := pow_le_pow_left₀ hΦ_nn hbounds.2 (2 * n)
        rw [← Real.exp_nat_mul] at hpow
        convert hpow using 1
        congr 1; push_cast; ring
  have hcoeff_nn : 0 ≤ (4 / Real.pi ^ 2) * (n : ℝ) := by positivity
  obtain ⟨htail_nn, htail_le⟩ := htail n
  rw [a_div_144_pow_eq_quarter_integral n, hsplit, Real.dist_eq, abs_lt]
  constructor
  · have h1 : (4 / Real.pi ^ 2) * ((n : ℝ) *
        ∫ u in (0 : ℝ)..δ, ∫ v in (0 : ℝ)..δ,
          Real.exp (-2 * (n : ℝ) * (19 / 6 + ε) * (u ^ 2 + v ^ 2))) ≤
      (n : ℝ) * ((4 / Real.pi ^ 2) *
        ((∫ u in (0 : ℝ)..δ, ∫ v in (0 : ℝ)..δ, (Φ u v) ^ (2 * n)) +
         ((∫ u in (0 : ℝ)..δ, ∫ v in δ..(Real.pi / 2), (Φ u v) ^ (2 * n)) +
          (∫ u in δ..(Real.pi / 2), ∫ v in (0 : ℝ)..(Real.pi / 2), (Φ u v) ^ (2 * n))))) := by
      have := mul_le_mul_of_nonneg_left (le_add_of_le_of_nonneg hcore_lo htail_nn) hcoeff_nn
      linarith
    linarith
  · have h2 : (n : ℝ) * ((4 / Real.pi ^ 2) *
        ((∫ u in (0 : ℝ)..δ, ∫ v in (0 : ℝ)..δ, (Φ u v) ^ (2 * n)) +
         ((∫ u in (0 : ℝ)..δ, ∫ v in δ..(Real.pi / 2), (Φ u v) ^ (2 * n)) +
          (∫ u in δ..(Real.pi / 2), ∫ v in (0 : ℝ)..(Real.pi / 2), (Φ u v) ^ (2 * n))))) ≤
      (4 / Real.pi ^ 2) * ((n : ℝ) *
        ∫ u in (0 : ℝ)..δ, ∫ v in (0 : ℝ)..δ,
          Real.exp (-2 * (n : ℝ) * (19 / 6 - ε) * (u ^ 2 + v ^ 2))) +
      (4 / Real.pi ^ 2) * ((n : ℝ) * ((Real.pi / 2) ^ 2 * r ^ n)) := by
      have := mul_le_mul_of_nonneg_left (add_le_add hcore_hi htail_le) hcoeff_nn
      linarith
    linarith

end OEIS_A329024_Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a329024.main := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have hlim : Tendsto
        (fun n : ℕ => ((n : ℝ) * ((OMA.S_oeis_a329024.a n : ℝ) / (144 : ℝ) ^ n)) *
          (19 * Real.pi / 3))
        atTop (𝓝 1) := by
      have h := OEIS_A329024_Proof.tendsto_scaled_a.mul_const (19 * Real.pi / 3)
      convert h using 2
      field_simp [Real.pi_ne_zero]
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have h144_ne : (144 : ℝ) ^ n ≠ 0 := by positivity
    simp only [Pi.div_apply]
    field_simp [hn_ne, h144_ne, Real.pi_ne_zero]
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
