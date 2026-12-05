import OMAStatements.S_mo_162821
import Mathlib

open MeasureTheory Filter Topology Real Complex
open scoped BigOperators

namespace MO162821

open Classical

private noncomputable abbrev J (n : ℕ) (r : ℝ) : ℝ := OMA.S_mo_162821.besselJ n r

/-! ### Section 1: Elementary trigonometric integrals and Bessel integral representation -/

private lemma integral_cexp_int_mul (m : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hm
  · subst hm
    simp
  · have hm' : Complex.I * (m : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (m : ℂ) * (t : ℂ)) / (Complex.I * (m : ℂ)))
          (Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) θ := by
      intro θ _
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 θ := Complex.ofRealCLM.hasDerivAt
      have h2 : HasDerivAt (fun t : ℝ => Complex.I * (m : ℂ) * (t : ℂ)) (Complex.I * (m : ℂ)) θ := by
        simpa using h1.const_mul (Complex.I * (m : ℂ))
      have h3 : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (m : ℂ) * (t : ℂ)))
          (Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) * (Complex.I * (m : ℂ))) θ :=
        h2.cexp
      have h4 := h3.div_const (Complex.I * (m : ℂ))
      simpa [mul_div_cancel_right₀ _ hm'] using h4
    have hcont : Continuous (fun t : ℝ => Complex.exp (Complex.I * (m : ℂ) * (t : ℂ))) := by
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
    have hexp : Complex.exp (Complex.I * (m : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      have : Complex.I * (m : ℂ) * ((2 * Real.pi : ℝ) : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    rw [hexp]
    simp

private lemma neg_I_mul_sin_eq (θ : ℝ) :
    -Complex.I * (Real.sin θ : ℂ) =
      (Complex.exp (-Complex.I * (θ : ℂ)) - Complex.exp (Complex.I * (θ : ℂ))) / 2 := by
  rw [Complex.ofReal_sin, Complex.sin]
  have h1 : -Complex.I * (θ : ℂ) = -(θ : ℂ) * Complex.I := by ring
  have h2 : Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I := by ring
  rw [h1, h2]
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination -(Complex.exp (-(θ : ℂ) * Complex.I) - Complex.exp ((θ : ℂ) * Complex.I)) / 2 * hI

private lemma integral_cexp_mul_neg_I_sin_pow (n m : ℕ) :
    (1 / (2 * Real.pi : ℂ)) *
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) * (-Complex.I * (Real.sin θ : ℂ)) ^ m =
      if ∃ k : ℕ, m = n + 2 * k then
        let k := (m - n) / 2
        ((-1 : ℂ) ^ k * (Nat.choose m k : ℂ)) / (2 : ℂ) ^ m
      else 0 := by
  have hexpand : ∀ θ : ℝ,
      Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) * (-Complex.I * (Real.sin θ : ℂ)) ^ m =
        (1 / (2 : ℂ) ^ m) * ∑ j ∈ Finset.range (m + 1),
          ((-1 : ℂ) ^ j * (Nat.choose m j : ℂ)) *
            Complex.exp (Complex.I * (((n : ℤ) + 2 * (j : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := by
    intro θ
    rw [neg_I_mul_sin_eq, div_pow, sub_eq_add_neg, add_comm, add_pow]
    have hmul : Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) *
        ((∑ j ∈ Finset.range (m + 1),
          (-Complex.exp (Complex.I * (θ : ℂ))) ^ j *
          Complex.exp (-Complex.I * (θ : ℂ)) ^ (m - j) * (Nat.choose m j : ℂ)) / (2 : ℂ) ^ m) =
        (1 / (2 : ℂ) ^ m) * ∑ j ∈ Finset.range (m + 1),
          Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) *
          ((-Complex.exp (Complex.I * (θ : ℂ))) ^ j *
          Complex.exp (-Complex.I * (θ : ℂ)) ^ (m - j) * (Nat.choose m j : ℂ)) := by
      rw [← Finset.mul_sum]; ring
    rw [hmul]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [neg_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    have hcomb : Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) *
        ((-1 : ℂ) ^ j * Complex.exp ((j : ℂ) * (Complex.I * (θ : ℂ))) *
          Complex.exp (((m - j : ℕ) : ℂ) * (-Complex.I * (θ : ℂ))) * (Nat.choose m j : ℂ)) =
        (-1 : ℂ) ^ j * (Nat.choose m j : ℂ) *
          (Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) *
            Complex.exp ((j : ℂ) * (Complex.I * (θ : ℂ))) *
            Complex.exp (((m - j : ℕ) : ℂ) * (-Complex.I * (θ : ℂ)))) := by ring
    rw [hcomb, ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    have hcast : ((m - j : ℕ) : ℂ) = (m : ℂ) - (j : ℂ) := Nat.cast_sub hjm
    rw [hcast]
    push_cast
    ring
  simp_rw [hexpand]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul, integral_cexp_int_mul]
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
      exact_mod_cast (mul_ne_zero two_ne_zero Real.pi_ne_zero)
    have hstep : (1 / (2 * Real.pi : ℂ)) * ((1 / (2 : ℂ) ^ m) *
        ∑ j ∈ Finset.range (m + 1),
          (-1 : ℂ) ^ j * (Nat.choose m j : ℂ) *
            if (n : ℤ) + 2 * (j : ℤ) - (m : ℤ) = 0 then (2 * Real.pi : ℂ) else 0) =
        (1 / (2 : ℂ) ^ m) * ∑ j ∈ Finset.range (m + 1),
          if (n : ℤ) + 2 * (j : ℤ) - (m : ℤ) = 0 then (-1 : ℂ) ^ j * (Nat.choose m j : ℂ) else 0 := by
      have : ∑ j ∈ Finset.range (m + 1),
          (-1 : ℂ) ^ j * (Nat.choose m j : ℂ) *
            (if (n : ℤ) + 2 * (j : ℤ) - (m : ℤ) = 0 then (2 * Real.pi : ℂ) else 0) =
          (2 * Real.pi : ℂ) * ∑ j ∈ Finset.range (m + 1),
            if (n : ℤ) + 2 * (j : ℤ) - (m : ℤ) = 0 then (-1 : ℂ) ^ j * (Nat.choose m j : ℂ) else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> ring
      rw [this]
      field_simp [hpi]
    rw [hstep]
    split_ifs with hex
    · rcases hex with ⟨k, rfl⟩
      have hk_mem : k ∈ Finset.range (n + 2 * k + 1) := by
        rw [Finset.mem_range]; omega
      have huniq : ∀ j ∈ Finset.range (n + 2 * k + 1),
          ((n : ℤ) + 2 * (j : ℤ) - ((n + 2 * k : ℕ) : ℤ) = 0) ↔ j = k := by
        intro j _; omega
      have hsum : ∑ j ∈ Finset.range (n + 2 * k + 1),
          (if (n : ℤ) + 2 * (j : ℤ) - ((n + 2 * k : ℕ) : ℤ) = 0 then
            (-1 : ℂ) ^ j * (Nat.choose (n + 2 * k) j : ℂ) else 0) =
          (-1 : ℂ) ^ k * (Nat.choose (n + 2 * k) k : ℂ) := by
        rw [Finset.sum_eq_single k]
        · rw [if_pos ((huniq k hk_mem).mpr rfl)]
        · intro j hj hjk
          rw [if_neg (mt (huniq j hj).mp hjk)]
        · intro h; exact absurd hk_mem h
      rw [hsum]
      have hdiv : (n + 2 * k - n) / 2 = k := by omega
      simp only [hdiv]
      ring
    · have hzero : ∀ j ∈ Finset.range (m + 1),
          (n : ℤ) + 2 * (j : ℤ) - (m : ℤ) ≠ 0 := by
        intro j _ h0
        apply hex
        exact ⟨j, by omega⟩
      have hsum : ∑ j ∈ Finset.range (m + 1),
          (if (n : ℤ) + 2 * (j : ℤ) - (m : ℤ) = 0 then
            (-1 : ℂ) ^ j * (Nat.choose m j : ℂ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun j hj => by simp [hzero j hj]
      rw [hsum, mul_zero]
  · intro j _
    exact (Continuous.intervalIntegrable (by fun_prop) _ _)

private lemma besselJ_eq_cexp_integral (n : ℕ) (r : ℝ) :
    (J n r : ℂ) = (1 / (2 * Real.pi : ℂ)) *
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * ((n : ℂ) * (θ : ℂ) - (r : ℂ) * (Real.sin θ : ℂ))) := by
  let term : ℕ → ℝ → ℂ := fun m θ =>
    Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) *
      ((-Complex.I * (r : ℂ) * (Real.sin θ : ℂ)) ^ m / (m.factorial : ℂ))
  have hsum_pt : ∀ θ : ℝ,
      HasSum (fun m => term m θ)
        (Complex.exp (Complex.I * ((n : ℂ) * (θ : ℂ) - (r : ℂ) * (Real.sin θ : ℂ)))) := by
    intro θ
    have h1 : Complex.I * ((n : ℂ) * (θ : ℂ) - (r : ℂ) * (Real.sin θ : ℂ)) =
        Complex.I * (n : ℂ) * (θ : ℂ) + (-Complex.I * (r : ℂ) * (Real.sin θ : ℂ)) := by ring
    rw [h1, Complex.exp_add]
    have hexp : HasSum (fun m : ℕ => (-Complex.I * (r : ℂ) * (Real.sin θ : ℂ)) ^ m / (m.factorial : ℂ))
        (Complex.exp (-Complex.I * (r : ℂ) * (Real.sin θ : ℂ))) := by
      simpa [Complex.exp_eq_exp_ℂ] using
        NormedSpace.expSeries_div_hasSum_exp (x := (-Complex.I * (r : ℂ) * (Real.sin θ : ℂ)))
    simpa [term] using hexp.mul_left (Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)))
  have hbound : ∀ m θ, ‖term m θ‖ ≤ |r| ^ m / (m.factorial : ℝ) := by
    intro m θ
    simp only [term]
    rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast]
    have hnorm1 : ‖Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ))‖ = 1 := by
      have : Complex.I * (n : ℂ) * (θ : ℂ) = (((n : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    have hnorm2 : ‖-Complex.I * (r : ℂ) * (Real.sin θ : ℂ)‖ ≤ |r| := by
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]
      calc |r| * |Real.sin θ| ≤ |r| * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_sin_le_one θ) (abs_nonneg r)
        _ = |r| := mul_one _
    rw [hnorm1, one_mul]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hnorm2 m) (Nat.cast_nonneg _)
  have hsumm_bound : Summable (fun m : ℕ => |r| ^ m / (m.factorial : ℝ)) :=
    Real.summable_pow_div_factorial |r|
  have hint_swap :
      HasSum (fun m => ∫ θ in (0 : ℝ)..(2 * Real.pi), term m θ)
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (Complex.I * ((n : ℂ) * (θ : ℂ) - (r : ℂ) * (Real.sin θ : ℂ)))) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun m _ => |r| ^ m / (m.factorial : ℝ)) ?_ ?_ ?_ ?_ ?_
    · intro m
      exact (Continuous.intervalIntegrable (by fun_prop) _ _).aestronglyMeasurable
    · intro m
      filter_upwards with θ _
      exact hbound m θ
    · filter_upwards with _ _
      exact hsumm_bound
    · exact intervalIntegrable_const
    · filter_upwards with θ _
      exact hsum_pt θ
  have hint_scaled := hint_swap.mul_left (1 / (2 * Real.pi : ℂ))
  have hterm_eq : ∀ m : ℕ,
      (1 / (2 * Real.pi : ℂ)) * (∫ θ in (0 : ℝ)..(2 * Real.pi), term m θ) =
        if ∃ k : ℕ, m = n + 2 * k then
          let k := (m - n) / 2
          ((-1 : ℂ) ^ k * ((r / 2 : ℝ) : ℂ) ^ (n + 2 * k)) /
            ((k.factorial : ℂ) * ((n + k).factorial : ℂ))
        else 0 := by
    intro m
    have hfactor : ∀ θ : ℝ, term m θ =
        ((r : ℂ) ^ m / (m.factorial : ℂ)) *
          (Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) * (-Complex.I * (Real.sin θ : ℂ)) ^ m) := by
      intro θ
      simp only [term]
      have : -Complex.I * (r : ℂ) * (Real.sin θ : ℂ) = (r : ℂ) * (-Complex.I * (Real.sin θ : ℂ)) := by ring
      rw [this, mul_pow]
      ring
    simp_rw [hfactor]
    rw [intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm (1 / (2 * Real.pi : ℂ)), mul_assoc]
    rw [integral_cexp_mul_neg_I_sin_pow]
    split_ifs with hex
    · rcases hex with ⟨k, rfl⟩
      have hdiv : (n + 2 * k - n) / 2 = k := by omega
      simp only [hdiv]
      have hch : (Nat.choose (n + 2 * k) k : ℂ) * (k.factorial : ℂ) * ((n + k).factorial : ℂ) =
          ((n + 2 * k).factorial : ℂ) := by
        have hnat := Nat.choose_mul_factorial_mul_factorial (show k ≤ n + 2 * k by omega)
        have hsub : n + 2 * k - k = n + k := by omega
        rw [hsub] at hnat
        exact_mod_cast hnat
      have hch_ne : (Nat.choose (n + 2 * k) k : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
      have hfac2 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hfac3 : ((n + k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h2 : (2 : ℂ) ^ (n + 2 * k) ≠ 0 := pow_ne_zero _ two_ne_zero
      push_cast
      rw [div_pow, ← hch]
      field_simp [hch_ne, hfac2, hfac3, h2]
    · simp
  have hsum_J' : HasSum (fun k : ℕ =>
      (((-1 : ℝ) ^ k * (r / 2) ^ (n + 2 * k) / ((k.factorial : ℝ) * ((n + k).factorial : ℝ)) : ℝ) : ℂ))
      ((1 / (2 * Real.pi : ℂ)) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (Complex.I * ((n : ℂ) * (θ : ℂ) - (r : ℂ) * (Real.sin θ : ℂ)))) := by
    have hinj : Function.Injective (fun k : ℕ => n + 2 * k) := by
      intro a b h
      dsimp only at h
      omega
    have hcomp : (fun k : ℕ =>
        (((-1 : ℝ) ^ k * (r / 2) ^ (n + 2 * k) / ((k.factorial : ℝ) * ((n + k).factorial : ℝ)) : ℝ) : ℂ)) =
        (fun m => (1 / (2 * Real.pi : ℂ)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), term m θ) ∘
          (fun k : ℕ => n + 2 * k) := by
      ext k
      simp only [Function.comp_apply, hterm_eq]
      have hex : ∃ k' : ℕ, n + 2 * k = n + 2 * k' := ⟨k, rfl⟩
      simp only [hex, ↓reduceIte]
      have hdiv : (n + 2 * k - n) / 2 = k := by omega
      simp only [hdiv]
      push_cast; rfl
    rw [hcomp, hinj.hasSum_iff]
    · exact hint_scaled
    · intro m hm
      rw [hterm_eq m]
      have hnot : ¬ ∃ k : ℕ, m = n + 2 * k := by
        rintro ⟨k, rfl⟩
        exact hm ⟨k, rfl⟩
      simp [hnot]
  have htsum : (J n r : ℂ) = ∑' k : ℕ,
      (((-1 : ℝ) ^ k * (r / 2) ^ (n + 2 * k) / ((k.factorial : ℝ) * ((n + k).factorial : ℝ)) : ℝ) : ℂ) := by
    rw [show J n r = ∑' k : ℕ, (-1 : ℝ) ^ k * (r / 2) ^ (n + 2 * k) /
      ((k.factorial : ℝ) * ((n + k).factorial : ℝ)) from rfl]
    exact Complex.ofReal_tsum _
  rw [htsum, hsum_J'.tsum_eq]

private lemma besselJ_eq_cos_integral_two_pi (n : ℕ) (r : ℝ) :
    J n r = (1 / (2 * Real.pi)) *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (n * θ - r * Real.sin θ) := by
  have h := congrArg Complex.re (besselJ_eq_cexp_integral n r)
  simp only [Complex.ofReal_re] at h
  rw [h]
  have hre : ((1 / (2 * Real.pi : ℂ)) *
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * ((n : ℂ) * (θ : ℂ) - (r : ℂ) * (Real.sin θ : ℂ)))).re =
      (1 / (2 * Real.pi)) *
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (Complex.I * ((n : ℂ) * (θ : ℂ) - (r : ℂ) * (Real.sin θ : ℂ)))).re := by
    have : (1 / (2 * Real.pi : ℂ)) = (((1 / (2 * Real.pi)) : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.re_ofReal_mul]
  rw [hre]
  congr 1
  have hcont : Continuous (fun θ : ℝ =>
      Complex.exp (Complex.I * ((n : ℂ) * (θ : ℂ) - (r : ℂ) * (Real.sin θ : ℂ)))) := by fun_prop
  rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm (hcont.intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  change (Complex.exp (Complex.I * ((n : ℂ) * (θ : ℂ) - (r : ℂ) * (Real.sin θ : ℂ)))).re = _
  have : Complex.I * ((n : ℂ) * (θ : ℂ) - (r : ℂ) * (Real.sin θ : ℂ)) =
      (((n : ℝ) * θ - r * Real.sin θ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.exp_ofReal_mul_I_re]

private lemma besselJ_eq_cos_integral_pi (n : ℕ) (r : ℝ) :
    J n r = (1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, Real.cos (n * θ - r * Real.sin θ) := by
  rw [besselJ_eq_cos_integral_two_pi]
  have hcont : Continuous (fun θ : ℝ => Real.cos (n * θ - r * Real.sin θ)) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := Real.pi)
    (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  have hsym : ∫ θ in Real.pi..(2 * Real.pi), Real.cos (n * θ - r * Real.sin θ) =
      ∫ θ in (0 : ℝ)..Real.pi, Real.cos (n * θ - r * Real.sin θ) := by
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun θ : ℝ => Real.cos (n * θ - r * Real.sin θ)) (2 * Real.pi) (a := 0) (b := Real.pi)
    have ha : 2 * Real.pi - Real.pi = Real.pi := by ring
    have hb : 2 * Real.pi - 0 = 2 * Real.pi := by ring
    rw [ha, hb] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [Real.sin_two_pi_sub]
    have harg : (n : ℝ) * (2 * Real.pi - θ) - r * -Real.sin θ =
        -((n : ℝ) * θ - r * Real.sin θ) + (n : ℕ) * (2 * Real.pi) := by ring
    rw [harg, Real.cos_add_nat_mul_two_pi, Real.cos_neg]
  rw [hsym]
  ring

private lemma abs_besselJ_le_one (n : ℕ) (r : ℝ) : |J n r| ≤ 1 := by
  rw [besselJ_eq_cos_integral_pi, abs_mul, abs_of_pos (one_div_pos.mpr Real.pi_pos)]
  have hle : |∫ θ in (0 : ℝ)..Real.pi, Real.cos (n * θ - r * Real.sin θ)| ≤ Real.pi := by
    calc |∫ θ in (0 : ℝ)..Real.pi, Real.cos (n * θ - r * Real.sin θ)|
        ≤ ∫ θ in (0 : ℝ)..Real.pi, |Real.cos (n * θ - r * Real.sin θ)| :=
          intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le
      _ ≤ ∫ _ in (0 : ℝ)..Real.pi, (1 : ℝ) := by
          refine intervalIntegral.integral_mono_on Real.pi_pos.le ?_ intervalIntegrable_const ?_
          · exact (Continuous.intervalIntegrable (by fun_prop) _ _)
          · intro θ _; exact Real.abs_cos_le_one _
      _ = Real.pi := by simp
  calc (1 / Real.pi) * |∫ θ in (0 : ℝ)..Real.pi, Real.cos (n * θ - r * Real.sin θ)|
      ≤ (1 / Real.pi) * Real.pi := mul_le_mul_of_nonneg_left hle (by positivity)
    _ = 1 := one_div_mul_cancel Real.pi_ne_zero

/-! ### Section 2: Uniform `O(1/√r)` decay bound for `J n r` -/

private lemma ibp_cos_sin_bound (u u' : ℝ → ℝ) (M M' r δ : ℝ)
    (hr : 0 < r) (hδ0 : 0 < δ) (hδ1 : δ ≤ Real.pi / 4)
    (hderiv : ∀ θ ∈ Set.uIcc 0 (Real.pi / 2 - δ), HasDerivAt u (u' θ) θ)
    (hu'_cont : ContinuousOn u' (Set.uIcc 0 (Real.pi / 2 - δ)))
    (hM : ∀ θ ∈ Set.Icc 0 (Real.pi / 2 - δ), |u θ| ≤ M)
    (hM' : ∀ θ ∈ Set.Icc 0 (Real.pi / 2 - δ), |u' θ| ≤ M')
    (hM0 : 0 ≤ M) (hM'0 : 0 ≤ M') :
    |∫ θ in (0 : ℝ)..(Real.pi / 2 - δ), u θ * Real.cos (r * Real.sin θ)| ≤
      (2 * M + M' * (Real.pi / 2)) / (r * Real.sin δ) ∧
    |∫ θ in (0 : ℝ)..(Real.pi / 2 - δ), u θ * Real.sin (r * Real.sin θ)| ≤
      (2 * M + M' * (Real.pi / 2)) / (r * Real.sin δ) := by
  have hb_nonneg : 0 ≤ Real.pi / 2 - δ := by linarith [Real.pi_pos]
  have hcos_pos : ∀ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2 - δ), Real.sin δ ≤ Real.cos θ := by
    intro θ hθ
    rw [← Real.cos_pi_div_two_sub]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, Real.pi_pos]) hθ.2
  have hsinδ_pos : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith [Real.pi_pos])
  have hcos_ne : ∀ θ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2 - δ), Real.cos θ ≠ 0 := by
    intro θ hθ
    rw [Set.uIcc_of_le hb_nonneg] at hθ
    linarith [hcos_pos θ hθ]
  have hu_cont : ContinuousOn u (Set.uIcc 0 (Real.pi / 2 - δ)) :=
    fun θ hθ => (hderiv θ hθ).continuousAt.continuousWithinAt
  have hq_deriv : ∀ θ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2 - δ),
      HasDerivAt (fun t => u t / (r * Real.cos t))
        ((u' θ * Real.cos θ + u θ * Real.sin θ) / (r * Real.cos θ ^ 2)) θ := by
    intro θ hθ
    have hrcos : HasDerivAt (fun t => r * Real.cos t) (r * (-Real.sin θ)) θ :=
      (Real.hasDerivAt_cos θ).const_mul r
    have hrcos_ne : r * Real.cos θ ≠ 0 := mul_ne_zero hr.ne' (hcos_ne θ hθ)
    have hdiv := (hderiv θ hθ).div hrcos hrcos_ne
    have hval : (u' θ * (r * Real.cos θ) - u θ * (r * -Real.sin θ)) / (r * Real.cos θ) ^ 2 =
        (u' θ * Real.cos θ + u θ * Real.sin θ) / (r * Real.cos θ ^ 2) := by
      field_simp [hr.ne', hcos_ne θ hθ]
      ring
    rwa [hval] at hdiv
  have hq'_cont : ContinuousOn
      (fun θ => (u' θ * Real.cos θ + u θ * Real.sin θ) / (r * Real.cos θ ^ 2))
      (Set.uIcc 0 (Real.pi / 2 - δ)) := by
    refine ContinuousOn.div ?_ ?_ ?_
    · exact (hu'_cont.mul Real.continuous_cos.continuousOn).add
        (hu_cont.mul Real.continuous_sin.continuousOn)
    · exact continuousOn_const.mul (Real.continuous_cos.continuousOn.pow 2)
    · intro θ hθ; exact mul_ne_zero hr.ne' (pow_ne_zero 2 (hcos_ne θ hθ))
  have hint_q' : ∫ θ in (0 : ℝ)..(Real.pi / 2 - δ),
      |(u' θ * Real.cos θ + u θ * Real.sin θ) / (r * Real.cos θ ^ 2)| ≤
      (M + M' * (Real.pi / 2)) / (r * Real.sin δ) - M / r := by
    have hpt : ∀ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2 - δ),
        |(u' θ * Real.cos θ + u θ * Real.sin θ) / (r * Real.cos θ ^ 2)| ≤
          M' / (r * Real.sin δ) + (M / r) * (Real.sin θ / Real.cos θ ^ 2) := by
      intro θ hθ
      have hcp : 0 < Real.cos θ := lt_of_lt_of_le hsinδ_pos (hcos_pos θ hθ)
      have hsp : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
      rw [abs_div, abs_of_pos (mul_pos hr (sq_pos_of_pos hcp))]
      calc |u' θ * Real.cos θ + u θ * Real.sin θ| / (r * Real.cos θ ^ 2)
          ≤ (|u' θ * Real.cos θ| + |u θ * Real.sin θ|) / (r * Real.cos θ ^ 2) :=
            div_le_div_of_nonneg_right (abs_add_le _ _) (by positivity)
        _ = |u' θ| / (r * Real.cos θ) + (|u θ| / r) * (Real.sin θ / Real.cos θ ^ 2) := by
            rw [abs_mul, abs_mul, abs_of_pos hcp, abs_of_nonneg hsp]
            field_simp [hr.ne', hcp.ne']
        _ ≤ M' / (r * Real.sin δ) + (M / r) * (Real.sin θ / Real.cos θ ^ 2) := by
            apply add_le_add
            · calc |u' θ| / (r * Real.cos θ) ≤ M' / (r * Real.cos θ) :=
                    div_le_div_of_nonneg_right (hM' θ hθ) (by positivity)
                _ ≤ M' / (r * Real.sin δ) :=
                    div_le_div_of_nonneg_left hM'0 (mul_pos hr hsinδ_pos)
                      (mul_le_mul_of_nonneg_left (hcos_pos θ hθ) hr.le)
            · exact mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right (hM θ hθ) hr.le) (by positivity)
    have hsec_c : ContinuousOn (fun θ => Real.sin θ / Real.cos θ ^ 2)
        (Set.uIcc 0 (Real.pi / 2 - δ)) :=
      Real.continuous_sin.continuousOn.div (Real.continuous_cos.continuousOn.pow 2)
        (fun θ hθ => pow_ne_zero 2 (hcos_ne θ hθ))
    have hsec_i : IntervalIntegrable (fun θ => (M / r) * (Real.sin θ / Real.cos θ ^ 2))
        volume 0 (Real.pi / 2 - δ) :=
      (hsec_c.intervalIntegrable).const_mul (M / r)
    have hrhs_int : IntervalIntegrable
        (fun θ => M' / (r * Real.sin δ) + (M / r) * (Real.sin θ / Real.cos θ ^ 2))
        volume 0 (Real.pi / 2 - δ) :=
      IntervalIntegrable.add intervalIntegrable_const hsec_i
    have hsec_int : ∫ θ in (0 : ℝ)..(Real.pi / 2 - δ), Real.sin θ / Real.cos θ ^ 2 =
        1 / Real.sin δ - 1 := by
      have hsec_d : ∀ θ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2 - δ),
          HasDerivAt (fun t => 1 / Real.cos t) (Real.sin θ / Real.cos θ ^ 2) θ := by
        intro θ hθ
        have h1 := (hasDerivAt_const θ (1 : ℝ)).div (Real.hasDerivAt_cos θ) (hcos_ne θ hθ)
        have h2 : (0 * Real.cos θ - 1 * -Real.sin θ) / Real.cos θ ^ 2 =
            Real.sin θ / Real.cos θ ^ 2 := by ring
        rwa [h2] at h1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hsec_d hsec_c.intervalIntegrable]
      rw [Real.cos_pi_div_two_sub, Real.cos_zero, div_one]
    calc ∫ θ in (0 : ℝ)..(Real.pi / 2 - δ),
          |(u' θ * Real.cos θ + u θ * Real.sin θ) / (r * Real.cos θ ^ 2)|
        ≤ ∫ θ in (0 : ℝ)..(Real.pi / 2 - δ),
          (M' / (r * Real.sin δ) + (M / r) * (Real.sin θ / Real.cos θ ^ 2)) :=
          intervalIntegral.integral_mono_on hb_nonneg hq'_cont.abs.intervalIntegrable hrhs_int hpt
      _ = (Real.pi / 2 - δ) * (M' / (r * Real.sin δ)) + (M / r) * (1 / Real.sin δ - 1) := by
          rw [intervalIntegral.integral_add intervalIntegrable_const hsec_i]
          rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero,
            intervalIntegral.integral_const_mul, hsec_int]
      _ ≤ (Real.pi / 2) * (M' / (r * Real.sin δ)) + (M / r) * (1 / Real.sin δ - 1) := by
          have : (Real.pi / 2 - δ) * (M' / (r * Real.sin δ)) ≤
              (Real.pi / 2) * (M' / (r * Real.sin δ)) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          linarith
      _ = (M + M' * (Real.pi / 2)) / (r * Real.sin δ) - M / r := by
          field_simp [hr.ne', hsinδ_pos.ne']
          ring
  constructor
  · have hrewrite : ∀ θ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2 - δ),
        u θ * Real.cos (r * Real.sin θ) =
          (u θ / (r * Real.cos θ)) * (Real.cos (r * Real.sin θ) * (r * Real.cos θ)) := by
      intro θ hθ
      field_simp [hr.ne', hcos_ne θ hθ]
    have hsin_d : ∀ θ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2 - δ),
        HasDerivAt (fun t => Real.sin (r * Real.sin t))
          (Real.cos (r * Real.sin θ) * (r * Real.cos θ)) θ := by
      intro θ _
      exact ((Real.hasDerivAt_sin θ).const_mul r).sin
    rw [intervalIntegral.integral_congr hrewrite]
    rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul hq_deriv hsin_d
      hq'_cont.intervalIntegrable (Continuous.intervalIntegrable (by fun_prop) _ _)]
    rw [Real.sin_zero, mul_zero, Real.sin_zero, mul_zero, sub_zero]
    have hbdry : |u (Real.pi / 2 - δ) / (r * Real.cos (Real.pi / 2 - δ)) *
        Real.sin (r * Real.sin (Real.pi / 2 - δ))| ≤ M / (r * Real.sin δ) := by
      rw [abs_mul, abs_div, Real.cos_pi_div_two_sub, abs_of_pos (mul_pos hr hsinδ_pos)]
      calc |u (Real.pi / 2 - δ)| / (r * Real.sin δ) * |Real.sin (r * Real.sin (Real.pi / 2 - δ))|
          ≤ M / (r * Real.sin δ) * 1 := by
            refine mul_le_mul (div_le_div_of_nonneg_right (hM _ ⟨hb_nonneg, le_rfl⟩) (by positivity))
              (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
        _ = M / (r * Real.sin δ) := mul_one _
    have hrem : |∫ θ in (0 : ℝ)..(Real.pi / 2 - δ),
        (u' θ * Real.cos θ + u θ * Real.sin θ) / (r * Real.cos θ ^ 2) *
          Real.sin (r * Real.sin θ)| ≤
        (M + M' * (Real.pi / 2)) / (r * Real.sin δ) - M / r := by
      calc |∫ θ in (0 : ℝ)..(Real.pi / 2 - δ),
            (u' θ * Real.cos θ + u θ * Real.sin θ) / (r * Real.cos θ ^ 2) *
              Real.sin (r * Real.sin θ)|
          ≤ ∫ θ in (0 : ℝ)..(Real.pi / 2 - δ),
            |(u' θ * Real.cos θ + u θ * Real.sin θ) / (r * Real.cos θ ^ 2) *
              Real.sin (r * Real.sin θ)| :=
            intervalIntegral.abs_integral_le_integral_abs hb_nonneg
        _ ≤ ∫ θ in (0 : ℝ)..(Real.pi / 2 - δ),
            |(u' θ * Real.cos θ + u θ * Real.sin θ) / (r * Real.cos θ ^ 2)| := by
            refine intervalIntegral.integral_mono_on hb_nonneg
              ((hq'_cont.mul (by fun_prop)).abs.intervalIntegrable)
              hq'_cont.abs.intervalIntegrable fun θ _ => ?_
            rw [abs_mul]
            exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
        _ ≤ (M + M' * (Real.pi / 2)) / (r * Real.sin δ) - M / r := hint_q'
    have hMr : 0 ≤ M / r := div_nonneg hM0 hr.le
    calc |u (Real.pi / 2 - δ) / (r * Real.cos (Real.pi / 2 - δ)) *
          Real.sin (r * Real.sin (Real.pi / 2 - δ)) -
          ∫ θ in (0 : ℝ)..(Real.pi / 2 - δ),
            (u' θ * Real.cos θ + u θ * Real.sin θ) / (r * Real.cos θ ^ 2) *
              Real.sin (r * Real.sin θ)|
        ≤ |u (Real.pi / 2 - δ) / (r * Real.cos (Real.pi / 2 - δ)) *
            Real.sin (r * Real.sin (Real.pi / 2 - δ))| +
          |∫ θ in (0 : ℝ)..(Real.pi / 2 - δ),
            (u' θ * Real.cos θ + u θ * Real.sin θ) / (r * Real.cos θ ^ 2) *
              Real.sin (r * Real.sin θ)| := abs_sub _ _
      _ ≤ M / (r * Real.sin δ) + ((M + M' * (Real.pi / 2)) / (r * Real.sin δ) - M / r) :=
          add_le_add hbdry hrem
      _ ≤ (2 * M + M' * (Real.pi / 2)) / (r * Real.sin δ) := by
          have : M / (r * Real.sin δ) + (M + M' * (Real.pi / 2)) / (r * Real.sin δ) =
              (2 * M + M' * (Real.pi / 2)) / (r * Real.sin δ) := by ring
          linarith
  · have hrewrite : ∀ θ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2 - δ),
        u θ * Real.sin (r * Real.sin θ) =
          -((u θ / (r * Real.cos θ)) * (-Real.sin (r * Real.sin θ) * (r * Real.cos θ))) := by
      intro θ hθ
      field_simp [hr.ne', hcos_ne θ hθ]
    have hcos_d : ∀ θ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2 - δ),
        HasDerivAt (fun t => Real.cos (r * Real.sin t))
          (-Real.sin (r * Real.sin θ) * (r * Real.cos θ)) θ := by
      intro θ _
      exact ((Real.hasDerivAt_sin θ).const_mul r).cos
    rw [intervalIntegral.integral_congr hrewrite, intervalIntegral.integral_neg, abs_neg]
    rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul hq_deriv hcos_d
      hq'_cont.intervalIntegrable (Continuous.intervalIntegrable (by fun_prop) _ _)]
    have hbdry1 : |u (Real.pi / 2 - δ) / (r * Real.cos (Real.pi / 2 - δ)) *
        Real.cos (r * Real.sin (Real.pi / 2 - δ))| ≤ M / (r * Real.sin δ) := by
      rw [abs_mul, abs_div, Real.cos_pi_div_two_sub, abs_of_pos (mul_pos hr hsinδ_pos)]
      calc |u (Real.pi / 2 - δ)| / (r * Real.sin δ) * |Real.cos (r * Real.sin (Real.pi / 2 - δ))|
          ≤ M / (r * Real.sin δ) * 1 :=
            mul_le_mul (div_le_div_of_nonneg_right (hM _ ⟨hb_nonneg, le_rfl⟩) (by positivity))
              (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
        _ = M / (r * Real.sin δ) := mul_one _
    have hbdry0 : |u 0 / (r * Real.cos 0) * Real.cos (r * Real.sin 0)| ≤ M / r := by
      rw [Real.cos_zero, mul_one, Real.sin_zero, mul_zero, Real.cos_zero, mul_one,
        abs_div, abs_of_pos hr]
      exact div_le_div_of_nonneg_right (hM 0 ⟨le_rfl, hb_nonneg⟩) hr.le
    have hrem : |∫ θ in (0 : ℝ)..(Real.pi / 2 - δ),
        (u' θ * Real.cos θ + u θ * Real.sin θ) / (r * Real.cos θ ^ 2) *
          Real.cos (r * Real.sin θ)| ≤
        (M + M' * (Real.pi / 2)) / (r * Real.sin δ) - M / r := by
      calc |∫ θ in (0 : ℝ)..(Real.pi / 2 - δ),
            (u' θ * Real.cos θ + u θ * Real.sin θ) / (r * Real.cos θ ^ 2) *
              Real.cos (r * Real.sin θ)|
          ≤ ∫ θ in (0 : ℝ)..(Real.pi / 2 - δ),
            |(u' θ * Real.cos θ + u θ * Real.sin θ) / (r * Real.cos θ ^ 2) *
              Real.cos (r * Real.sin θ)| :=
            intervalIntegral.abs_integral_le_integral_abs hb_nonneg
        _ ≤ ∫ θ in (0 : ℝ)..(Real.pi / 2 - δ),
            |(u' θ * Real.cos θ + u θ * Real.sin θ) / (r * Real.cos θ ^ 2)| := by
            refine intervalIntegral.integral_mono_on hb_nonneg
              ((hq'_cont.mul (by fun_prop)).abs.intervalIntegrable)
              hq'_cont.abs.intervalIntegrable fun θ _ => ?_
            rw [abs_mul]
            exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
        _ ≤ (M + M' * (Real.pi / 2)) / (r * Real.sin δ) - M / r := hint_q'
    calc |u (Real.pi / 2 - δ) / (r * Real.cos (Real.pi / 2 - δ)) *
          Real.cos (r * Real.sin (Real.pi / 2 - δ)) -
          u 0 / (r * Real.cos 0) * Real.cos (r * Real.sin 0) -
          ∫ θ in (0 : ℝ)..(Real.pi / 2 - δ),
            (u' θ * Real.cos θ + u θ * Real.sin θ) / (r * Real.cos θ ^ 2) *
              Real.cos (r * Real.sin θ)|
        ≤ |u (Real.pi / 2 - δ) / (r * Real.cos (Real.pi / 2 - δ)) *
            Real.cos (r * Real.sin (Real.pi / 2 - δ)) -
            u 0 / (r * Real.cos 0) * Real.cos (r * Real.sin 0)| +
          |∫ θ in (0 : ℝ)..(Real.pi / 2 - δ),
            (u' θ * Real.cos θ + u θ * Real.sin θ) / (r * Real.cos θ ^ 2) *
              Real.cos (r * Real.sin θ)| := abs_sub _ _
      _ ≤ (|u (Real.pi / 2 - δ) / (r * Real.cos (Real.pi / 2 - δ)) *
            Real.cos (r * Real.sin (Real.pi / 2 - δ))| +
            |u 0 / (r * Real.cos 0) * Real.cos (r * Real.sin 0)|) +
          |∫ θ in (0 : ℝ)..(Real.pi / 2 - δ),
            (u' θ * Real.cos θ + u θ * Real.sin θ) / (r * Real.cos θ ^ 2) *
              Real.cos (r * Real.sin θ)| :=
          add_le_add (abs_sub _ _) le_rfl
      _ ≤ (M / (r * Real.sin δ) + M / r) +
          ((M + M' * (Real.pi / 2)) / (r * Real.sin δ) - M / r) :=
          add_le_add (add_le_add hbdry1 hbdry0) hrem
      _ = (2 * M + M' * (Real.pi / 2)) / (r * Real.sin δ) := by ring

private lemma abs_besselJ_le_div_sqrt (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 1 ≤ r → |J n r| ≤ C / Real.sqrt r := by
  refine ⟨2 + 4 * (2 + (n : ℝ) * (Real.pi / 2)), by positivity, fun r hr => ?_⟩
  by_cases hr4 : r < 4
  · have hsq : Real.sqrt r ≤ 2 := by
      calc Real.sqrt r ≤ Real.sqrt 4 := Real.sqrt_le_sqrt hr4.le
        _ = 2 := by norm_num
    have hsq_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr (by linarith)
    calc |J n r| ≤ 1 := abs_besselJ_le_one n r
      _ ≤ 2 / Real.sqrt r := (le_div_iff₀ hsq_pos).mpr (by linarith)
      _ ≤ (2 + 4 * (2 + (n : ℝ) * (Real.pi / 2))) / Real.sqrt r :=
          div_le_div_of_nonneg_right (by linarith [show 0 ≤ 4 * (2 + (n : ℝ) * (Real.pi / 2)) by positivity]) hsq_pos.le
  · push Not at hr4
    have hr_pos : 0 < r := by linarith
    set δ : ℝ := 1 / Real.sqrt r
    have hδ0 : 0 < δ := by positivity
    have hδ_le : δ ≤ 1 / 2 := by
      have h2 : (2 : ℝ) ≤ Real.sqrt r := by
        calc (2 : ℝ) = Real.sqrt 4 := by norm_num
          _ ≤ Real.sqrt r := Real.sqrt_le_sqrt hr4
      exact div_le_div_of_nonneg_left zero_le_one zero_lt_two h2
    have hδ_pi4 : δ ≤ Real.pi / 4 := by linarith [Real.pi_gt_three]
    have hsinδ : 2 / Real.pi * δ ≤ Real.sin δ :=
      Real.mul_le_sin hδ0.le (by linarith [Real.pi_pos])
    have hrδ : r * δ = Real.sqrt r := by
      simp only [δ]
      rw [mul_one_div, Real.div_sqrt]
    have hrsin : (2 / Real.pi) * Real.sqrt r ≤ r * Real.sin δ := by
      calc (2 / Real.pi) * Real.sqrt r = r * ((2 / Real.pi) * δ) := by rw [← hrδ]; ring
        _ ≤ r * Real.sin δ := mul_le_mul_of_nonneg_left hsinδ hr_pos.le
    rw [besselJ_eq_cos_integral_pi]
    let f : ℝ → ℝ := fun θ => Real.cos (n * θ - r * Real.sin θ)
    have hf_int : ∀ a b, IntervalIntegrable f volume a b :=
      fun a b => Continuous.intervalIntegrable (by fun_prop) _ _
    have hsplit : ∫ θ in (0 : ℝ)..Real.pi, f θ =
        (∫ θ in (0 : ℝ)..(Real.pi / 2 - δ), f θ) +
        (∫ θ in (Real.pi / 2 - δ)..(Real.pi / 2 + δ), f θ) +
        (∫ θ in (Real.pi / 2 + δ)..Real.pi, f θ) := by
      rw [intervalIntegral.integral_add_adjacent_intervals (hf_int _ _) (hf_int _ _),
        intervalIntegral.integral_add_adjacent_intervals (hf_int _ _) (hf_int _ _)]
    have hmid : |∫ θ in (Real.pi / 2 - δ)..(Real.pi / 2 + δ), f θ| ≤ 2 * δ := by
      calc |∫ θ in (Real.pi / 2 - δ)..(Real.pi / 2 + δ), f θ|
          ≤ ∫ θ in (Real.pi / 2 - δ)..(Real.pi / 2 + δ), |f θ| :=
            intervalIntegral.abs_integral_le_integral_abs (by linarith)
        _ ≤ ∫ _ in (Real.pi / 2 - δ)..(Real.pi / 2 + δ), (1 : ℝ) :=
            intervalIntegral.integral_mono_on (by linarith) (Continuous.intervalIntegrable (by fun_prop) _ _)
              intervalIntegrable_const (fun θ _ => Real.abs_cos_le_one _)
        _ = 2 * δ := by simp; ring
    have hcs_bound := ibp_cos_sin_bound (fun θ => Real.cos (n * θ))
      (fun θ => -((n : ℝ) * Real.sin (n * θ))) 1 n r δ hr_pos hδ0 hδ_pi4
      (fun θ _ => by
        have h1 : HasDerivAt (fun t : ℝ => (n : ℝ) * t) (n : ℝ) θ := by
          simpa using (hasDerivAt_id θ).const_mul (n : ℝ)
        convert h1.cos using 1; ring)
      (by fun_prop) (fun θ _ => Real.abs_cos_le_one _)
      (fun θ _ => by
        rw [abs_neg, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
        exact mul_le_of_le_one_right (Nat.cast_nonneg n) (Real.abs_sin_le_one _))
      zero_le_one (Nat.cast_nonneg n)
    have hss_bound := ibp_cos_sin_bound (fun θ => Real.sin (n * θ))
      (fun θ => (n : ℝ) * Real.cos (n * θ)) 1 n r δ hr_pos hδ0 hδ_pi4
      (fun θ _ => by
        have h1 : HasDerivAt (fun t : ℝ => (n : ℝ) * t) (n : ℝ) θ := by
          simpa using (hasDerivAt_id θ).const_mul (n : ℝ)
        convert h1.sin using 1; ring)
      (by fun_prop) (fun θ _ => Real.abs_sin_le_one _)
      (fun θ _ => by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
        exact mul_le_of_le_one_right (Nat.cast_nonneg n) (Real.abs_cos_le_one _))
      zero_le_one (Nat.cast_nonneg n)
    have hleft : |∫ θ in (0 : ℝ)..(Real.pi / 2 - δ), f θ| ≤
        2 * (2 + (n : ℝ) * (Real.pi / 2)) / (r * Real.sin δ) := by
      have hdecomp : ∀ θ : ℝ, f θ =
          Real.cos (n * θ) * Real.cos (r * Real.sin θ) +
          Real.sin (n * θ) * Real.sin (r * Real.sin θ) := fun θ => Real.cos_sub _ _
      simp_rw [hdecomp]
      rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      calc |(∫ θ in (0 : ℝ)..(Real.pi / 2 - δ), Real.cos (n * θ) * Real.cos (r * Real.sin θ)) +
            (∫ θ in (0 : ℝ)..(Real.pi / 2 - δ), Real.sin (n * θ) * Real.sin (r * Real.sin θ))|
          ≤ |∫ θ in (0 : ℝ)..(Real.pi / 2 - δ), Real.cos (n * θ) * Real.cos (r * Real.sin θ)| +
            |∫ θ in (0 : ℝ)..(Real.pi / 2 - δ), Real.sin (n * θ) * Real.sin (r * Real.sin θ)| :=
            abs_add_le _ _
        _ ≤ (2 * 1 + (n : ℝ) * (Real.pi / 2)) / (r * Real.sin δ) +
            (2 * 1 + (n : ℝ) * (Real.pi / 2)) / (r * Real.sin δ) :=
            add_le_add hcs_bound.1 hss_bound.2
        _ = 2 * (2 + (n : ℝ) * (Real.pi / 2)) / (r * Real.sin δ) := by ring
    have hright : |∫ θ in (Real.pi / 2 + δ)..Real.pi, f θ| ≤
        2 * (2 + (n : ℝ) * (Real.pi / 2)) / (r * Real.sin δ) := by
      have hsub := intervalIntegral.integral_comp_sub_left f Real.pi (a := 0) (b := Real.pi / 2 - δ)
      have ha : Real.pi - (Real.pi / 2 - δ) = Real.pi / 2 + δ := by ring
      have hb : Real.pi - 0 = Real.pi := by ring
      rw [ha, hb] at hsub
      rw [← hsub]
      have hcongr2 : ∀ t : ℝ, f (Real.pi - t) =
          (-1 : ℝ) ^ n * Real.cos (n * t + r * Real.sin t) := by
        intro t
        simp only [f, Real.sin_pi_sub]
        have : (n : ℝ) * (Real.pi - t) - r * Real.sin t =
            -((n : ℝ) * t + r * Real.sin t) + (n : ℕ) * Real.pi := by ring
        rw [this, Real.cos_add_nat_mul_pi, Real.cos_neg]
      simp_rw [hcongr2]
      rw [intervalIntegral.integral_const_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      have hdecomp : ∀ t : ℝ, Real.cos (n * t + r * Real.sin t) =
          Real.cos (n * t) * Real.cos (r * Real.sin t) -
          Real.sin (n * t) * Real.sin (r * Real.sin t) := fun t => Real.cos_add _ _
      simp_rw [hdecomp]
      rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      calc |(∫ t in (0 : ℝ)..(Real.pi / 2 - δ), Real.cos (n * t) * Real.cos (r * Real.sin t)) -
            (∫ t in (0 : ℝ)..(Real.pi / 2 - δ), Real.sin (n * t) * Real.sin (r * Real.sin t))|
          ≤ |∫ t in (0 : ℝ)..(Real.pi / 2 - δ), Real.cos (n * t) * Real.cos (r * Real.sin t)| +
            |∫ t in (0 : ℝ)..(Real.pi / 2 - δ), Real.sin (n * t) * Real.sin (r * Real.sin t)| :=
            abs_sub _ _
        _ ≤ (2 * 1 + (n : ℝ) * (Real.pi / 2)) / (r * Real.sin δ) +
            (2 * 1 + (n : ℝ) * (Real.pi / 2)) / (r * Real.sin δ) :=
            add_le_add hcs_bound.1 hss_bound.2
        _ = 2 * (2 + (n : ℝ) * (Real.pi / 2)) / (r * Real.sin δ) := by ring
    have htot : |∫ θ in (0 : ℝ)..Real.pi, f θ| ≤
        2 * δ + 4 * (2 + (n : ℝ) * (Real.pi / 2)) / (r * Real.sin δ) := by
      rw [hsplit]
      calc |((∫ θ in (0 : ℝ)..(Real.pi / 2 - δ), f θ) +
            (∫ θ in (Real.pi / 2 - δ)..(Real.pi / 2 + δ), f θ)) +
            (∫ θ in (Real.pi / 2 + δ)..Real.pi, f θ)|
          ≤ |(∫ θ in (0 : ℝ)..(Real.pi / 2 - δ), f θ) +
              (∫ θ in (Real.pi / 2 - δ)..(Real.pi / 2 + δ), f θ)| +
            |∫ θ in (Real.pi / 2 + δ)..Real.pi, f θ| := abs_add_le _ _
        _ ≤ (|∫ θ in (0 : ℝ)..(Real.pi / 2 - δ), f θ| +
              |∫ θ in (Real.pi / 2 - δ)..(Real.pi / 2 + δ), f θ|) +
            |∫ θ in (Real.pi / 2 + δ)..Real.pi, f θ| := add_le_add (abs_add_le _ _) le_rfl
        _ ≤ (2 * (2 + (n : ℝ) * (Real.pi / 2)) / (r * Real.sin δ) + 2 * δ) +
            2 * (2 + (n : ℝ) * (Real.pi / 2)) / (r * Real.sin δ) :=
            add_le_add (add_le_add hleft hmid) hright
        _ = 2 * δ + 4 * (2 + (n : ℝ) * (Real.pi / 2)) / (r * Real.sin δ) := by ring
    have hsq_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr_pos
    have hpi_ge_one : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
    rw [abs_mul, abs_of_pos (one_div_pos.mpr Real.pi_pos)]
    have hpart1 : (1 / Real.pi) * (2 * δ) ≤ 2 / Real.sqrt r := by
      have : (1 / Real.pi) * (2 * δ) = (2 / Real.pi) / Real.sqrt r := by
        simp only [δ]; ring
      rw [this]
      refine div_le_div_of_nonneg_right ?_ hsq_pos.le
      exact div_le_self zero_le_two hpi_ge_one
    have hpart2 : (1 / Real.pi) * (4 * (2 + (n : ℝ) * (Real.pi / 2)) / (r * Real.sin δ)) ≤
        4 * (2 + (n : ℝ) * (Real.pi / 2)) / Real.sqrt r := by
      have hdiv : 4 * (2 + (n : ℝ) * (Real.pi / 2)) / (r * Real.sin δ) ≤
          4 * (2 + (n : ℝ) * (Real.pi / 2)) / ((2 / Real.pi) * Real.sqrt r) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hrsin
      calc (1 / Real.pi) * (4 * (2 + (n : ℝ) * (Real.pi / 2)) / (r * Real.sin δ))
          ≤ (1 / Real.pi) * (4 * (2 + (n : ℝ) * (Real.pi / 2)) / ((2 / Real.pi) * Real.sqrt r)) :=
            mul_le_mul_of_nonneg_left hdiv (by positivity)
        _ = 2 * (2 + (n : ℝ) * (Real.pi / 2)) / Real.sqrt r := by
            field_simp [Real.pi_ne_zero, hsq_pos.ne']; ring
        _ ≤ 4 * (2 + (n : ℝ) * (Real.pi / 2)) / Real.sqrt r := by
            refine div_le_div_of_nonneg_right ?_ hsq_pos.le
            nlinarith [Real.pi_pos]
    calc (1 / Real.pi) * |∫ θ in (0 : ℝ)..Real.pi, f θ|
        ≤ (1 / Real.pi) * (2 * δ + 4 * (2 + (n : ℝ) * (Real.pi / 2)) / (r * Real.sin δ)) :=
          mul_le_mul_of_nonneg_left htot (by positivity)
      _ = (1 / Real.pi) * (2 * δ) +
          (1 / Real.pi) * (4 * (2 + (n : ℝ) * (Real.pi / 2)) / (r * Real.sin δ)) := mul_add _ _ _
      _ ≤ 2 / Real.sqrt r + 4 * (2 + (n : ℝ) * (Real.pi / 2)) / Real.sqrt r :=
          add_le_add hpart1 hpart2
      _ = (2 + 4 * (2 + (n : ℝ) * (Real.pi / 2))) / Real.sqrt r := by ring

private lemma continuous_besselJ (m : ℕ) : Continuous (J m) := by
  have h_eq : J m = fun r => (1 / Real.pi) *
      ∫ θ in (0 : ℝ)..Real.pi, Real.cos (m * θ - r * Real.sin θ) := by
    ext r; exact besselJ_eq_cos_integral_pi m r
  rw [h_eq]
  refine continuous_const.mul ?_
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (by fun_prop) 0 Real.pi

private lemma integrable_besselJ_sq_mul_sq (n : ℕ) :
    IntegrableOn (fun r : ℝ => J n r ^ 2 * J 0 r ^ 2) (Set.Ioi 0) volume := by
  rcases abs_besselJ_le_div_sqrt n with ⟨Cn, hCn, hbn⟩
  rcases abs_besselJ_le_div_sqrt 0 with ⟨C0, hC0, hb0⟩
  have hcont : Continuous (fun r : ℝ => J n r ^ 2 * J 0 r ^ 2) :=
    ((continuous_besselJ n).pow 2).mul ((continuous_besselJ 0).pow 2)
  have hdom : IntegrableOn (fun r : ℝ => if r ≤ 1 then (1 : ℝ) else (Cn ^ 2 * C0 ^ 2) / r ^ 2)
      (Set.Ioi 0) volume := by
    have h1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioc 0 1) volume :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    have h2 : IntegrableOn (fun r : ℝ => (Cn ^ 2 * C0 ^ 2) / r ^ 2) (Set.Ioi 1) volume := by
      have hp := integrableOn_Ioi_rpow_of_lt (show (-2 : ℝ) < -1 by norm_num) (show (0 : ℝ) < 1 by norm_num)
      have hsm : IntegrableOn (fun r : ℝ => (Cn ^ 2 * C0 ^ 2) * r ^ (-2 : ℝ)) (Set.Ioi 1) volume :=
        hp.const_mul (Cn ^ 2 * C0 ^ 2)
      refine hsm.congr_fun (fun r hr => ?_) measurableSet_Ioi
      have hrp : 0 < r := lt_trans zero_lt_one hr
      dsimp only
      rw [div_eq_mul_inv, Real.rpow_neg hrp.le, Real.rpow_two]
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := by
      ext r; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]; constructor
      · intro hr; by_cases h : r ≤ 1
        · exact Or.inl ⟨hr, h⟩
        · exact Or.inr (lt_of_not_ge h)
      · rintro (⟨hr, _⟩ | hr)
        · exact hr
        · linarith
    rw [hunion]
    refine IntegrableOn.union ?_ ?_
    · refine h1.congr_fun (fun r hr => by simp [hr.2]) measurableSet_Ioc
    · refine h2.congr_fun (fun r hr => ?_) measurableSet_Ioi
      have hgt : ¬ r ≤ 1 := not_le.mpr (Set.mem_Ioi.mp hr)
      simp [hgt]
  refine hdom.mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  by_cases hr1 : r ≤ 1
  · simp only [hr1, ↓reduceIte]
    have h1 : J n r ^ 2 ≤ 1 := by
      rw [← sq_abs]; nlinarith [abs_besselJ_le_one n r, abs_nonneg (J n r)]
    have h2 : J 0 r ^ 2 ≤ 1 := by
      rw [← sq_abs]; nlinarith [abs_besselJ_le_one 0 r, abs_nonneg (J 0 r)]
    nlinarith [sq_nonneg (J n r), sq_nonneg (J 0 r)]
  · simp only [hr1, ↓reduceIte]
    have hr1' : 1 ≤ r := le_of_not_ge hr1
    have h1 : J n r ^ 2 ≤ Cn ^ 2 / r := by
      have hb := hbn r hr1'
      have hsq := sq_le_sq₀ (abs_nonneg (J n r)) (by positivity : 0 ≤ Cn / Real.sqrt r) |>.mpr hb
      rw [sq_abs, div_pow, Real.sq_sqrt (by linarith)] at hsq
      exact hsq
    have h2 : J 0 r ^ 2 ≤ C0 ^ 2 / r := by
      have hb := hb0 r hr1'
      have hsq := sq_le_sq₀ (abs_nonneg (J 0 r)) (by positivity : 0 ≤ C0 / Real.sqrt r) |>.mpr hb
      rw [sq_abs, div_pow, Real.sq_sqrt (by linarith)] at hsq
      exact hsq
    calc J n r ^ 2 * J 0 r ^ 2 ≤ (Cn ^ 2 / r) * (C0 ^ 2 / r) :=
          mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
      _ = Cn ^ 2 * C0 ^ 2 / r ^ 2 := by ring

/-! ### Section 3: Neumann's square-Bessel identity -/

private lemma besselJ_zero_eq_cos_cos (a : ℝ) :
    J 0 a = (1 / (2 * Real.pi)) * ∫ u in (0 : ℝ)..(2 * Real.pi), Real.cos (a * Real.cos u) := by
  rw [besselJ_eq_cos_integral_two_pi]
  congr 1
  simp only [Nat.cast_zero, zero_mul, zero_sub, Real.cos_neg]
  have hper : Function.Periodic (fun u : ℝ => Real.cos (a * Real.sin u)) (2 * Real.pi) := by
    intro u; simp [Real.sin_add_two_pi]
  have hshift := hper.intervalIntegral_add_eq (Real.pi / 2) 0
  rw [zero_add] at hshift
  rw [← hshift]
  have hsub := intervalIntegral.integral_comp_add_right
    (fun u : ℝ => Real.cos (a * Real.sin u)) (Real.pi / 2) (a := 0) (b := 2 * Real.pi)
  rw [zero_add, add_comm (2 * Real.pi)] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr fun u _ => ?_
  simp [Real.sin_add_pi_div_two]

private lemma besselJ_zero_eq_cexp_cos (a : ℝ) :
    (J 0 a : ℂ) = (1 / (2 * Real.pi : ℂ)) *
      ∫ u in (0 : ℝ)..(2 * Real.pi), Complex.exp (-Complex.I * (a : ℂ) * (Real.cos u : ℂ)) := by
  rw [besselJ_eq_cexp_integral 0 a]
  congr 1
  have hcongr0 : ∀ θ : ℝ,
      Complex.exp (Complex.I * ((0 : ℕ) * (θ : ℂ) - (a : ℂ) * (Real.sin θ : ℂ))) =
        Complex.exp (-Complex.I * (a : ℂ) * (Real.sin θ : ℂ)) := by
    intro θ; congr 1; simp; ring
  simp_rw [hcongr0]
  have hper : Function.Periodic
      (fun u : ℝ => Complex.exp (-Complex.I * (a : ℂ) * (Real.sin u : ℂ))) (2 * Real.pi) := by
    intro u; simp [Real.sin_add_two_pi]
  have hshift := hper.intervalIntegral_add_eq (Real.pi / 2) 0
  rw [zero_add] at hshift
  rw [← hshift]
  have hsub := intervalIntegral.integral_comp_add_right
    (fun u : ℝ => Complex.exp (-Complex.I * (a : ℂ) * (Real.sin u : ℂ)))
    (Real.pi / 2) (a := 0) (b := 2 * Real.pi)
  rw [zero_add, add_comm (2 * Real.pi)] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr fun u _ => ?_
  simp [Real.sin_add_pi_div_two]

private lemma intervalIntegral_swap_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) (f : ℝ → ℝ → E)
    (hf : Continuous (Function.uncurry f)) :
    (∫ x in a..b, ∫ y in c..d, f x y) = ∫ y in c..d, ∫ x in a..b, f x y := by
  simp_rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  have hint : Integrable (Function.uncurry f)
      ((volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioc c d))) := by
    have hcomp : IsCompact (Set.Icc a b ×ˢ Set.Icc c d) := isCompact_Icc.prod isCompact_Icc
    have h1 := hf.continuousOn.integrableOn_compact (μ := volume.prod volume) hcomp
    rw [Measure.prod_restrict]
    exact h1.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  exact MeasureTheory.integral_integral_swap hint

private lemma besselJ_sq_eq_neumann (n : ℕ) (r : ℝ) :
    J n r ^ 2 = (2 / Real.pi) *
      ∫ φ in (0 : ℝ)..(Real.pi / 2), Real.cos (2 * n * φ) * J 0 (2 * r * Real.sin φ) := by
  have hJ_conj : (J n r : ℂ) = (1 / (2 * Real.pi : ℂ)) *
      ∫ β in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (-Complex.I * ((n : ℂ) * (β : ℂ) - (r : ℂ) * (Real.sin β : ℂ))) := by
    have h := congrArg (starRingEnd ℂ) (besselJ_eq_cexp_integral n r)
    simp only [Complex.conj_ofReal, map_mul, map_div₀, map_one, map_ofNat] at h
    rw [h]
    congr 1
    have hcont : Continuous (fun β : ℝ =>
        Complex.exp (Complex.I * ((n : ℂ) * (β : ℂ) - (r : ℂ) * (Real.sin β : ℂ)))) := by fun_prop
    change Complex.conjCLE.toContinuousLinearMap _ = _
    rw [← Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm (hcont.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun β _ => ?_
    change starRingEnd ℂ (Complex.exp _) = _
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_I, map_sub, map_natCast, Complex.conj_ofReal]
  have hsq : ((J n r : ℂ) ^ 2) = (1 / (2 * Real.pi : ℂ)) ^ 2 *
      ∫ α in (0 : ℝ)..(2 * Real.pi), ∫ β in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * ((n : ℂ) * ((α - β : ℝ) : ℂ) -
          (r : ℂ) * ((Real.sin α - Real.sin β : ℝ) : ℂ))) := by
    rw [sq]
    nth_rw 1 [besselJ_eq_cexp_integral n r]
    nth_rw 1 [hJ_conj]
    have hprod : ((1 / (2 * Real.pi : ℂ)) * ∫ α in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (Complex.I * ((n : ℂ) * (α : ℂ) - (r : ℂ) * (Real.sin α : ℂ)))) *
        ((1 / (2 * Real.pi : ℂ)) * ∫ β in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (-Complex.I * ((n : ℂ) * (β : ℂ) - (r : ℂ) * (Real.sin β : ℂ)))) =
        (1 / (2 * Real.pi : ℂ)) ^ 2 *
          ((∫ α in (0 : ℝ)..(2 * Real.pi),
            Complex.exp (Complex.I * ((n : ℂ) * (α : ℂ) - (r : ℂ) * (Real.sin α : ℂ)))) *
          (∫ β in (0 : ℝ)..(2 * Real.pi),
            Complex.exp (-Complex.I * ((n : ℂ) * (β : ℂ) - (r : ℂ) * (Real.sin β : ℂ))))) := by ring
    rw [hprod]
    congr 1
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun α _ => ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun β _ => ?_
    rw [← Complex.exp_add]
    congr 1
    push_cast; ring
  have hshift :
      ∫ α in (0 : ℝ)..(2 * Real.pi), ∫ β in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * ((n : ℂ) * ((α - β : ℝ) : ℂ) -
          (r : ℂ) * ((Real.sin α - Real.sin β : ℝ) : ℂ))) =
      ∫ γ in (0 : ℝ)..(2 * Real.pi), ∫ β in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * ((n : ℂ) * (γ : ℂ) -
          (r : ℂ) * ((Real.sin (β + γ) - Real.sin β : ℝ) : ℂ))) := by
    rw [intervalIntegral_swap_continuous 0 (2 * Real.pi) 0 (2 * Real.pi)
      (by positivity) (by positivity) _ (by fun_prop)]
    have hinner : ∀ β : ℝ,
        ∫ α in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (Complex.I * ((n : ℂ) * ((α - β : ℝ) : ℂ) -
            (r : ℂ) * ((Real.sin α - Real.sin β : ℝ) : ℂ))) =
        ∫ γ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (Complex.I * ((n : ℂ) * (γ : ℂ) -
            (r : ℂ) * ((Real.sin (β + γ) - Real.sin β : ℝ) : ℂ))) := by
      intro β
      have hper : Function.Periodic (fun α : ℝ =>
          Complex.exp (Complex.I * ((n : ℂ) * ((α - β : ℝ) : ℂ) -
            (r : ℂ) * ((Real.sin α - Real.sin β : ℝ) : ℂ)))) (2 * Real.pi) := by
        intro α
        dsimp only
        have h1 : ((α + 2 * Real.pi - β : ℝ) : ℂ) = ((α - β : ℝ) : ℂ) + (2 * Real.pi : ℂ) := by
          push_cast; ring
        rw [Real.sin_add_two_pi, h1]
        have h2 : Complex.I * ((n : ℂ) * (((α - β : ℝ) : ℂ) + (2 * Real.pi : ℂ)) -
            (r : ℂ) * ((Real.sin α - Real.sin β : ℝ) : ℂ)) =
            Complex.I * ((n : ℂ) * ((α - β : ℝ) : ℂ) -
              (r : ℂ) * ((Real.sin α - Real.sin β : ℝ) : ℂ)) +
              (n : ℂ) * (2 * Real.pi * Complex.I) := by ring
        rw [h2, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
      have hsh := hper.intervalIntegral_add_eq β 0
      rw [zero_add] at hsh
      rw [← hsh]
      have hsub := intervalIntegral.integral_comp_add_left
        (fun α : ℝ => Complex.exp (Complex.I * ((n : ℂ) * ((α - β : ℝ) : ℂ) -
          (r : ℂ) * ((Real.sin α - Real.sin β : ℝ) : ℂ)))) β (a := 0) (b := 2 * Real.pi)
      rw [add_zero] at hsub
      rw [← hsub]
      refine intervalIntegral.integral_congr fun γ _ => ?_
      simp [add_sub_cancel_left]
    simp_rw [hinner]
    exact intervalIntegral_swap_continuous 0 (2 * Real.pi) 0 (2 * Real.pi)
      (by positivity) (by positivity) _ (by fun_prop)
  have hbeta : ∀ γ : ℝ,
      (1 / (2 * Real.pi : ℂ)) * ∫ β in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * ((n : ℂ) * (γ : ℂ) -
          (r : ℂ) * ((Real.sin (β + γ) - Real.sin β : ℝ) : ℂ))) =
      Complex.exp (Complex.I * (n : ℂ) * (γ : ℂ)) * (J 0 (2 * r * Real.sin (γ / 2)) : ℂ) := by
    intro γ
    have htrig : ∀ β : ℝ, Real.sin (β + γ) - Real.sin β =
        2 * Real.sin (γ / 2) * Real.cos (β + γ / 2) := by
      intro β
      have h1 := Real.sin_sub_sin (β + γ) β
      have h2 : (β + γ - β) / 2 = γ / 2 := by ring
      have h3 : (β + γ + β) / 2 = β + γ / 2 := by ring
      rw [h2, h3] at h1
      linarith
    have hfac : ∀ β : ℝ,
        Complex.exp (Complex.I * ((n : ℂ) * (γ : ℂ) -
          (r : ℂ) * ((Real.sin (β + γ) - Real.sin β : ℝ) : ℂ))) =
        Complex.exp (Complex.I * (n : ℂ) * (γ : ℂ)) *
          Complex.exp (-Complex.I * ((2 * r * Real.sin (γ / 2) : ℝ) : ℂ) * (Real.cos (β + γ / 2) : ℂ)) := by
      intro β
      rw [htrig, ← Complex.exp_add]
      congr 1; push_cast; ring
    simp_rw [hfac]
    rw [intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm (1 / (2 * Real.pi : ℂ)), mul_assoc]
    congr 1
    rw [besselJ_zero_eq_cexp_cos]
    congr 1
    have hper : Function.Periodic (fun u : ℝ =>
        Complex.exp (-Complex.I * ((2 * r * Real.sin (γ / 2) : ℝ) : ℂ) * (Real.cos u : ℂ))) (2 * Real.pi) := by
      intro u; simp [Real.cos_add_two_pi]
    have hsub := intervalIntegral.integral_comp_add_right
      (fun u : ℝ => Complex.exp (-Complex.I * ((2 * r * Real.sin (γ / 2) : ℝ) : ℂ) * (Real.cos u : ℂ)))
      (γ / 2) (a := 0) (b := 2 * Real.pi)
    rw [zero_add, add_comm (2 * Real.pi)] at hsub
    have hsh := hper.intervalIntegral_add_eq (γ / 2) 0
    rw [zero_add] at hsh
    rw [hsub, hsh]
  rw [hshift] at hsq
  have hgamma : ((J n r : ℂ) ^ 2) = (1 / (2 * Real.pi : ℂ)) *
      ∫ γ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * (n : ℂ) * (γ : ℂ)) * (J 0 (2 * r * Real.sin (γ / 2)) : ℂ) := by
    rw [hsq, sq, mul_assoc]
    congr 1
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun γ _ => hbeta γ
  have hre := congrArg Complex.re hgamma
  have hre_lhs : (((J n r : ℂ) ^ 2)).re = J n r ^ 2 := by
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hre_lhs] at hre
  rw [hre]
  have hcont_g : Continuous (fun γ : ℝ =>
      Complex.exp (Complex.I * (n : ℂ) * (γ : ℂ)) * (J 0 (2 * r * Real.sin (γ / 2)) : ℂ)) :=
    (by fun_prop : Continuous fun γ : ℝ => Complex.exp (Complex.I * (n : ℂ) * (γ : ℂ))).mul
      (Complex.continuous_ofReal.comp ((continuous_besselJ 0).comp (by fun_prop)))
  have hre_rhs : ((1 / (2 * Real.pi : ℂ)) *
      ∫ γ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * (n : ℂ) * (γ : ℂ)) * (J 0 (2 * r * Real.sin (γ / 2)) : ℂ)).re =
      (1 / (2 * Real.pi)) *
        ∫ γ in (0 : ℝ)..(2 * Real.pi), Real.cos (n * γ) * J 0 (2 * r * Real.sin (γ / 2)) := by
    have : (1 / (2 * Real.pi : ℂ)) = (((1 / (2 * Real.pi)) : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.re_ofReal_mul]
    congr 1
    rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm (hcont_g.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun γ _ => ?_
    change (Complex.exp (Complex.I * (n : ℂ) * (γ : ℂ)) * (J 0 (2 * r * Real.sin (γ / 2)) : ℂ)).re = _
    rw [Complex.re_mul_ofReal]
    have : Complex.I * (n : ℂ) * (γ : ℂ) = (((n : ℝ) * γ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.exp_ofReal_mul_I_re]
  rw [hre_rhs]
  have hsub2 := intervalIntegral.integral_comp_mul_left
    (fun γ : ℝ => Real.cos (n * γ) * J 0 (2 * r * Real.sin (γ / 2)))
    (show (2 : ℝ) ≠ 0 by norm_num) (a := 0) (b := Real.pi)
  simp only [mul_zero, smul_eq_mul] at hsub2
  have hpi_eq : (1 / (2 * Real.pi)) *
      ∫ γ in (0 : ℝ)..(2 * Real.pi), Real.cos (n * γ) * J 0 (2 * r * Real.sin (γ / 2)) =
      (1 / Real.pi) *
        ∫ φ in (0 : ℝ)..Real.pi, Real.cos (2 * n * φ) * J 0 (2 * r * Real.sin φ) := by
    have h2' : ∫ γ in (0 : ℝ)..(2 * Real.pi), Real.cos (n * γ) * J 0 (2 * r * Real.sin (γ / 2)) =
        2 * ∫ φ in (0 : ℝ)..Real.pi, Real.cos (2 * n * φ) * J 0 (2 * r * Real.sin φ) := by
      have := congrArg (fun x => 2 * x) hsub2
      simp only [← mul_assoc, mul_inv_cancel₀ (show (2 : ℝ) ≠ 0 by norm_num), one_mul] at this
      rw [← this]
      congr 1
      refine intervalIntegral.integral_congr fun φ _ => ?_
      have h1 : (n : ℝ) * 2 * φ = 2 * (n : ℝ) * φ := by ring
      have h2 : 2 * φ / 2 = φ := by ring
      rw [h1, h2]
    rw [h2']; ring
  rw [hpi_eq]
  have hcont_phi : Continuous (fun φ : ℝ => Real.cos (2 * n * φ) * J 0 (2 * r * Real.sin φ)) :=
    (by fun_prop : Continuous fun φ : ℝ => Real.cos (2 * n * φ)).mul
      ((continuous_besselJ 0).comp (by fun_prop))
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := Real.pi / 2)
    (hcont_phi.intervalIntegrable _ _) (hcont_phi.intervalIntegrable _ _)]
  have hfold : ∫ φ in (Real.pi / 2)..Real.pi, Real.cos (2 * n * φ) * J 0 (2 * r * Real.sin φ) =
      ∫ φ in (0 : ℝ)..(Real.pi / 2), Real.cos (2 * n * φ) * J 0 (2 * r * Real.sin φ) := by
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun φ : ℝ => Real.cos (2 * n * φ) * J 0 (2 * r * Real.sin φ)) Real.pi (a := 0) (b := Real.pi / 2)
    have ha : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
    have hb : Real.pi - 0 = Real.pi := by ring
    rw [ha, hb] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr fun φ _ => ?_
    rw [Real.sin_pi_sub]
    have hcos : Real.cos (2 * (n : ℝ) * (Real.pi - φ)) = Real.cos (2 * (n : ℝ) * φ) := by
      have : 2 * (n : ℝ) * (Real.pi - φ) = -(2 * (n : ℝ) * φ) + (n : ℕ) * (2 * Real.pi) := by ring
      rw [this, Real.cos_add_nat_mul_two_pi, Real.cos_neg]
    rw [hcos]
  rw [hfold]
  ring

/-! ### Section 4: Cosine-transform kernel `g n t` and exact positive integral for `g 0 t` -/

private lemma besselJ_zero_eq_cos_cos_half (a : ℝ) :
    J 0 a = (2 / Real.pi) * ∫ u in (0 : ℝ)..(Real.pi / 2), Real.cos (a * Real.cos u) := by
  rw [besselJ_zero_eq_cos_cos]
  have hcont : Continuous (fun u : ℝ => Real.cos (a * Real.cos u)) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := Real.pi)
    (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  have hfold1 : ∫ u in Real.pi..(2 * Real.pi), Real.cos (a * Real.cos u) =
      ∫ u in (0 : ℝ)..Real.pi, Real.cos (a * Real.cos u) := by
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun u : ℝ => Real.cos (a * Real.cos u)) (2 * Real.pi) (a := 0) (b := Real.pi)
    have ha : 2 * Real.pi - Real.pi = Real.pi := by ring
    have hb : 2 * Real.pi - 0 = 2 * Real.pi := by ring
    rw [ha, hb] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr fun u _ => ?_
    rw [Real.cos_two_pi_sub]
  rw [hfold1]
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := Real.pi / 2)
    (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  have hfold2 : ∫ u in (Real.pi / 2)..Real.pi, Real.cos (a * Real.cos u) =
      ∫ u in (0 : ℝ)..(Real.pi / 2), Real.cos (a * Real.cos u) := by
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun u : ℝ => Real.cos (a * Real.cos u)) Real.pi (a := 0) (b := Real.pi / 2)
    have ha : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
    have hb : Real.pi - 0 = Real.pi := by ring
    rw [ha, hb] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr fun u _ => ?_
    rw [Real.cos_pi_sub, mul_neg, Real.cos_neg]
  rw [hfold2]
  ring

private lemma setIntegral_subset_indicator {A B : Set ℝ} (hA : MeasurableSet A) (hAB : A ⊆ B)
    (f : ℝ → ℝ) :
    ∫ x in A, f x = ∫ x in B, Set.indicator A f x := by
  rw [MeasureTheory.integral_indicator hA, Measure.restrict_restrict hA, Set.inter_eq_left.mpr hAB]

private lemma measurePreserving_shear (c : ℝ) :
    MeasurePreserving (fun q : ℝ × ℝ => (q.1 + c * q.2, q.2))
      (volume.prod volume) (volume.prod volume) := by
  refine ⟨by fun_prop, ?_⟩
  ext s hs
  rw [Measure.map_apply (by fun_prop) hs]
  have h1 := Measure.prod_apply_symm (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (hs.preimage (by fun_prop : Measurable fun q : ℝ × ℝ => (q.1 + c * q.2, q.2)))
  have h2 := Measure.prod_apply_symm (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) hs
  rw [h1, h2]
  refine MeasureTheory.lintegral_congr fun u => ?_
  have hset : (fun x : ℝ => (x, u)) ⁻¹' ((fun q : ℝ × ℝ => (q.1 + c * q.2, q.2)) ⁻¹' s) =
      (fun x : ℝ => x + c * u) ⁻¹' ((fun x : ℝ => (x, u)) ⁻¹' s) := by ext x; rfl
  rw [hset]
  exact MeasureTheory.measure_preimage_add_right volume (c * u) _

private noncomputable def g (n : ℕ) (t : ℝ) : ℝ :=
  if t ∈ Set.Ioo (0 : ℝ) 2 then
    (2 / Real.pi) * ∫ φ in Set.Ioo (Real.arcsin (t / 2)) (Real.pi / 2),
      Real.cos (2 * n * φ) / Real.sqrt (4 * Real.sin φ ^ 2 - t ^ 2)
  else 0

private noncomputable def psiMap (t y : ℝ) : ℝ :=
  Real.arccos (y * Real.sqrt (1 - (t / 2) ^ 2) / Real.sqrt (1 + y ^ 2))

private lemma psiMap_props {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 2) :
    let s := t / 2
    (∀ y ∈ Set.Ioi (0 : ℝ),
      psiMap t y ∈ Set.Ioo (Real.arcsin s) (Real.pi / 2)) ∧
    (∀ y ∈ Set.Ioi (0 : ℝ),
      Real.sqrt (4 * Real.sin (psiMap t y) ^ 2 - t ^ 2) =
        2 * Real.sqrt (1 - s ^ 2) / Real.sqrt (1 + y ^ 2)) ∧
    (∀ y ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (psiMap t)
        (-(Real.sqrt (1 - s ^ 2) / ((1 + y ^ 2) * Real.sqrt (1 + s ^ 2 * y ^ 2))))
        (Set.Ioi 0) y) ∧
    Set.InjOn (psiMap t) (Set.Ioi 0) ∧
    psiMap t '' Set.Ioi 0 = Set.Ioo (Real.arcsin s) (Real.pi / 2) := by
  intro s
  have hs0 : 0 < s := by simp only [s]; linarith [ht.1]
  have hs1 : s < 1 := by simp only [s]; linarith [ht.2]
  have h1ms : 0 < 1 - s ^ 2 := by nlinarith
  have hsq1ms : 0 < Real.sqrt (1 - s ^ 2) := Real.sqrt_pos.mpr h1ms
  let a : ℝ → ℝ := fun y => y * Real.sqrt (1 - s ^ 2) / Real.sqrt (1 + y ^ 2)
  have ha_bounds : ∀ y ∈ Set.Ioi (0 : ℝ), 0 < a y ∧ a y < Real.sqrt (1 - s ^ 2) := by
    intro y hy
    have hy0 : 0 < y := hy
    have h1y : 0 < 1 + y ^ 2 := by positivity
    have hsq1y : 0 < Real.sqrt (1 + y ^ 2) := Real.sqrt_pos.mpr h1y
    constructor
    · simp only [a]; positivity
    · simp only [a]
      rw [div_lt_iff₀ hsq1y]
      have hylt : y < Real.sqrt (1 + y ^ 2) := by
        nlinarith [Real.sq_sqrt h1y.le, Real.sqrt_nonneg (1 + y ^ 2)]
      nlinarith
  have ha_lt_one : ∀ y ∈ Set.Ioi (0 : ℝ), a y < 1 := by
    intro y hy
    have hlt := (ha_bounds y hy).2
    have hsq_le : Real.sqrt (1 - s ^ 2) ≤ 1 := by
      calc Real.sqrt (1 - s ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by nlinarith)
        _ = 1 := by norm_num
    linarith
  have h1ma2 : ∀ y ∈ Set.Ioi (0 : ℝ),
      1 - a y ^ 2 = (1 + s ^ 2 * y ^ 2) / (1 + y ^ 2) := by
    intro y hy
    have h1y : 0 < 1 + y ^ 2 := by positivity
    simp only [a]
    rw [div_pow, mul_pow, Real.sq_sqrt h1ms.le, Real.sq_sqrt h1y.le]
    field_simp [h1y.ne']
    ring
  have hsin_psi : ∀ y ∈ Set.Ioi (0 : ℝ),
      Real.sin (psiMap t y) = Real.sqrt (1 + s ^ 2 * y ^ 2) / Real.sqrt (1 + y ^ 2) := by
    intro y hy
    have h1y : 0 < 1 + y ^ 2 := by positivity
    have h1sy : 0 < 1 + s ^ 2 * y ^ 2 := by positivity
    simp only [psiMap]
    rw [Real.sin_arccos]
    change Real.sqrt (1 - a y ^ 2) = _
    rw [h1ma2 y hy, Real.sqrt_div h1sy.le]
  have hmem : ∀ y ∈ Set.Ioi (0 : ℝ), psiMap t y ∈ Set.Ioo (Real.arcsin s) (Real.pi / 2) := by
    intro y hy
    have hlt1 := (ha_bounds y hy).2
    have ha0 := (ha_bounds y hy).1
    have ha1 := ha_lt_one y hy
    constructor
    · have harcsin : Real.arcsin s = Real.arccos (Real.sqrt (1 - s ^ 2)) := by
        rw [← Real.cos_arcsin]
        symm
        exact Real.arccos_cos (Real.arcsin_nonneg.mpr hs0.le)
          (le_trans (Real.arcsin_le_pi_div_two s) (by linarith [Real.pi_pos]))
      rw [harcsin]
      exact Real.arccos_lt_arccos (by linarith) hlt1 (by linarith [Real.sqrt_le_sqrt (show 1 - s ^ 2 ≤ 1 by nlinarith), Real.sqrt_one])
    · have hpi2 : Real.pi / 2 = Real.arccos 0 := Real.arccos_zero.symm
      rw [hpi2]
      exact Real.arccos_lt_arccos (by linarith) ha0 ha1.le
  have hdenom : ∀ y ∈ Set.Ioi (0 : ℝ),
      Real.sqrt (4 * Real.sin (psiMap t y) ^ 2 - t ^ 2) =
        2 * Real.sqrt (1 - s ^ 2) / Real.sqrt (1 + y ^ 2) := by
    intro y hy
    have h1y : 0 < 1 + y ^ 2 := by positivity
    have h1sy : 0 < 1 + s ^ 2 * y ^ 2 := by positivity
    rw [hsin_psi y hy, div_pow, Real.sq_sqrt h1sy.le, Real.sq_sqrt h1y.le]
    have hval : 4 * ((1 + s ^ 2 * y ^ 2) / (1 + y ^ 2)) - t ^ 2 =
        (4 * (1 - s ^ 2)) / (1 + y ^ 2) := by
      have ht2 : t = 2 * s := by simp only [s]; ring
      rw [ht2]
      field_simp [h1y.ne']
      ring
    rw [hval, Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    have h4 : Real.sqrt 4 = 2 := by norm_num
    rw [h4]
  have hderiv : ∀ y ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (psiMap t)
        (-(Real.sqrt (1 - s ^ 2) / ((1 + y ^ 2) * Real.sqrt (1 + s ^ 2 * y ^ 2))))
        (Set.Ioi 0) y := by
    intro y hy
    have h1y : 0 < 1 + y ^ 2 := by positivity
    have h1sy : 0 < 1 + s ^ 2 * y ^ 2 := by positivity
    have hsq1y : 0 < Real.sqrt (1 + y ^ 2) := Real.sqrt_pos.mpr h1y
    have hsq1sy : 0 < Real.sqrt (1 + s ^ 2 * y ^ 2) := Real.sqrt_pos.mpr h1sy
    have ha0 := (ha_bounds y hy).1
    have ha1 := ha_lt_one y hy
    have hda : HasDerivAt a (Real.sqrt (1 - s ^ 2) / ((1 + y ^ 2) * Real.sqrt (1 + y ^ 2))) y := by
      have hnum : HasDerivAt (fun x : ℝ => x * Real.sqrt (1 - s ^ 2)) (Real.sqrt (1 - s ^ 2)) y := by
        simpa using (hasDerivAt_id y).mul_const (Real.sqrt (1 - s ^ 2))
      have h1x2 : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * y) y :=
        ((hasDerivAt_const y (1 : ℝ)).add (hasDerivAt_pow 2 y)).congr_deriv (by ring)
      have hden : HasDerivAt (fun x : ℝ => Real.sqrt (1 + x ^ 2))
          ((1 / (2 * Real.sqrt (1 + y ^ 2))) * (2 * y)) y :=
        (Real.hasDerivAt_sqrt h1y.ne').comp y h1x2
      have hq := hnum.div hden hsq1y.ne'
      refine hq.congr_deriv ?_
      have hsq2 : Real.sqrt (1 + y ^ 2) ^ 2 = 1 + y ^ 2 := Real.sq_sqrt h1y.le
      rw [hsq2]
      field_simp [hsq1y.ne', h1y.ne']
      nlinarith [hsq2]
    have harc := (Real.hasDerivAt_arccos (by linarith : a y ≠ -1) ha1.ne).comp y hda
    refine harc.hasDerivWithinAt.congr_deriv ?_
    rw [h1ma2 y hy, Real.sqrt_div h1sy.le]
    field_simp [hsq1y.ne', hsq1sy.ne', h1y.ne']
  have ha_strictMono : StrictMonoOn a (Set.Ioi 0) := by
    intro x hx y hy hxy
    have hx0 : 0 < x := hx
    have hy0 : 0 < y := hy
    have h1x : 0 < 1 + x ^ 2 := by positivity
    have h1y : 0 < 1 + y ^ 2 := by positivity
    have ha_sq : ∀ z : ℝ, 0 < 1 + z ^ 2 → a z ^ 2 = (1 - s ^ 2) * z ^ 2 / (1 + z ^ 2) := by
      intro z hz
      simp only [a]
      rw [div_pow, mul_pow, Real.sq_sqrt h1ms.le, Real.sq_sqrt hz.le]
      ring
    have hsq_lt : a x ^ 2 < a y ^ 2 := by
      rw [ha_sq x h1x, ha_sq y h1y, div_lt_div_iff₀ h1x h1y]
      have hxy2 : x ^ 2 < y ^ 2 := by nlinarith
      nlinarith
    nlinarith [ha_bounds x hx, ha_bounds y hy]
  have hinj : Set.InjOn (psiMap t) (Set.Ioi 0) := by
    intro x hx y hy hxy
    have hcos := congrArg Real.cos hxy
    simp only [psiMap] at hcos
    rw [Real.cos_arccos (by linarith [(ha_bounds x hx).1]) (ha_lt_one x hx).le,
      Real.cos_arccos (by linarith [(ha_bounds y hy).1]) (ha_lt_one y hy).le] at hcos
    exact ha_strictMono.injOn hx hy hcos
  have himg : psiMap t '' Set.Ioi 0 = Set.Ioo (Real.arcsin s) (Real.pi / 2) := by
    ext φ
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hmem y hy
    · intro hφ
      have hφ0 : 0 < φ := lt_trans (Real.arcsin_pos.mpr hs0) hφ.1
      have hcos_pos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ.2⟩
      have hsin_gt : s < Real.sin φ := by
        rw [← Real.sin_arcsin (by linarith) hs1.le]
        exact Real.sin_lt_sin_of_lt_of_le_pi_div_two
          (by linarith [Real.arcsin_pos.mpr hs0, Real.pi_pos]) hφ.2.le hφ.1
      have hsin2_gt : 0 < Real.sin φ ^ 2 - s ^ 2 := by nlinarith
      let y := Real.cos φ / Real.sqrt (Real.sin φ ^ 2 - s ^ 2)
      have hy0 : 0 < y := div_pos hcos_pos (Real.sqrt_pos.mpr hsin2_gt)
      refine ⟨y, hy0, ?_⟩
      have h1y : 1 + y ^ 2 = (1 - s ^ 2) / (Real.sin φ ^ 2 - s ^ 2) := by
        simp only [y]
        rw [div_pow, Real.sq_sqrt hsin2_gt.le]
        have hsc : Real.sin φ ^ 2 + Real.cos φ ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
        field_simp [hsin2_gt.ne']
        linarith
      have hay : a y = Real.cos φ := by
        simp only [a]
        rw [h1y, Real.sqrt_div h1ms.le]
        simp only [y]
        have hsqd : 0 < Real.sqrt (Real.sin φ ^ 2 - s ^ 2) := Real.sqrt_pos.mpr hsin2_gt
        field_simp [hsq1ms.ne', hsqd.ne']
      simp only [psiMap]
      change Real.arccos (a y) = φ
      rw [hay, Real.arccos_cos hφ0.le (by linarith [hφ.2, Real.pi_pos])]
  exact ⟨hmem, hdenom, hderiv, hinj, himg⟩

private lemma integral_Ioo_arcsin_div_sqrt_eq_Ioi {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 2)
    (h : ℝ → ℝ) :
    ∫ φ in Set.Ioo (Real.arcsin (t / 2)) (Real.pi / 2),
        h φ / Real.sqrt (4 * Real.sin φ ^ 2 - t ^ 2) =
      (1 / 2) * ∫ y in Set.Ioi (0 : ℝ),
        h (psiMap t y) / Real.sqrt ((1 + y ^ 2) * (1 + (t / 2) ^ 2 * y ^ 2)) := by
  rcases psiMap_props ht with ⟨_, hdenom, hderiv, hinj, himg⟩
  have hs1 : t / 2 < 1 := by linarith [ht.2]
  have hs0 : 0 < t / 2 := by linarith [ht.1]
  have h1ms : 0 < 1 - (t / 2) ^ 2 := by nlinarith
  have hsq1ms : 0 < Real.sqrt (1 - (t / 2) ^ 2) := Real.sqrt_pos.mpr h1ms
  rw [← himg]
  rw [MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj]
  rw [← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  have hy0 : 0 < y := hy
  have h1y : 0 < 1 + y ^ 2 := by positivity
  have h1sy : 0 < 1 + (t / 2) ^ 2 * y ^ 2 := by positivity
  have hsq1y : 0 < Real.sqrt (1 + y ^ 2) := Real.sqrt_pos.mpr h1y
  have hsq1sy : 0 < Real.sqrt (1 + (t / 2) ^ 2 * y ^ 2) := Real.sqrt_pos.mpr h1sy
  rw [smul_eq_mul, abs_neg, abs_of_pos (by positivity), hdenom y hy, Real.sqrt_mul h1y.le]
  set S : ℝ := Real.sqrt (1 - (t / 2) ^ 2)
  have hsq_eq : Real.sqrt (1 + y ^ 2) ^ 2 = 1 + y ^ 2 := Real.sq_sqrt h1y.le
  field_simp [hsq1ms.ne', hsq1y.ne', hsq1sy.ne', h1y.ne']
  rw [hsq_eq]; ring

private lemma g_eq_integral_Ioi (n : ℕ) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 2) :
    g n t = (1 / Real.pi) * ∫ y in Set.Ioi (0 : ℝ),
      Real.cos (2 * n * psiMap t y) / Real.sqrt ((1 + y ^ 2) * (1 + (t / 2) ^ 2 * y ^ 2)) := by
  simp only [g, ht, ↓reduceIte]
  rw [integral_Ioo_arcsin_div_sqrt_eq_Ioi ht]
  ring

private lemma g_zero_eq_integral_Ioi {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 2) :
    g 0 t = (1 / Real.pi) * ∫ y in Set.Ioi (0 : ℝ),
      1 / Real.sqrt ((1 + y ^ 2) * (1 + (t / 2) ^ 2 * y ^ 2)) := by
  rw [g_eq_integral_Ioi 0 ht]
  simp

private lemma integrableOn_g_zero_y {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 2) :
    IntegrableOn (fun y : ℝ => 1 / Real.sqrt ((1 + y ^ 2) * (1 + (t / 2) ^ 2 * y ^ 2)))
      (Set.Ioi 0) volume := by
  have hs0 : 0 < t / 2 := by linarith [ht.1]
  have hcont : ContinuousOn (fun y : ℝ => 1 / Real.sqrt ((1 + y ^ 2) * (1 + (t / 2) ^ 2 * y ^ 2)))
      (Set.Ioi 0) := by
    refine ContinuousOn.div continuousOn_const ?_ ?_
    · exact Continuous.continuousOn (by fun_prop)
    · intro y _; positivity
  have hdom : IntegrableOn (fun y : ℝ => if y ≤ 1 then (1 : ℝ) else (2 / t) / y ^ 2)
      (Set.Ioi 0) volume := by
    have h1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioc 0 1) volume :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    have h2 : IntegrableOn (fun y : ℝ => (2 / t) / y ^ 2) (Set.Ioi 1) volume := by
      have hp := integrableOn_Ioi_rpow_of_lt (show (-2 : ℝ) < -1 by norm_num) (show (0 : ℝ) < 1 by norm_num)
      refine IntegrableOn.congr_fun (hp.const_mul (2 / t)) (fun y hy => ?_) measurableSet_Ioi
      have hyp : 0 < y := lt_trans zero_lt_one hy
      rw [div_eq_mul_inv, Real.rpow_neg hyp.le, Real.rpow_two]; ring
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := by
      ext y; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]; constructor
      · intro hy; by_cases h : y ≤ 1
        · exact Or.inl ⟨hy, h⟩
        · exact Or.inr (lt_of_not_ge h)
      · rintro (⟨hy, _⟩ | hy)
        · exact hy
        · linarith
    rw [hunion]
    refine IntegrableOn.union ?_ ?_
    · exact h1.congr_fun (fun y hy => by simp [hy.2]) measurableSet_Ioc
    · exact h2.congr_fun (fun y hy => by simp [not_le.mpr (Set.mem_Ioi.mp hy)]) measurableSet_Ioi
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hy0 : 0 < y := hy
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  by_cases hy1 : y ≤ 1
  · simp only [hy1, ↓reduceIte]
    have hge1 : (1 : ℝ) ≤ Real.sqrt ((1 + y ^ 2) * (1 + (t / 2) ^ 2 * y ^ 2)) := by
      rw [← Real.sqrt_one]
      have h1 : 1 ≤ 1 + y ^ 2 := by nlinarith [sq_nonneg y]
      have h2 : 1 ≤ 1 + (t / 2) ^ 2 * y ^ 2 := by nlinarith [mul_nonneg (sq_nonneg (t / 2)) (sq_nonneg y)]
      exact Real.sqrt_le_sqrt (by nlinarith)
    exact div_le_one_of_le₀ hge1 (by positivity)
  · simp only [hy1, ↓reduceIte]
    have hge : (t / 2) * y ^ 2 ≤ Real.sqrt ((1 + y ^ 2) * (1 + (t / 2) ^ 2 * y ^ 2)) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ (t / 2) * y ^ 2)]
      have h1 : y ^ 2 ≤ 1 + y ^ 2 := by linarith
      have h2 : (t / 2) ^ 2 * y ^ 2 ≤ 1 + (t / 2) ^ 2 * y ^ 2 := by linarith
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg y, sq_nonneg (t / 2), mul_nonneg (sq_nonneg (t / 2)) (sq_nonneg y)])
    calc 1 / Real.sqrt ((1 + y ^ 2) * (1 + (t / 2) ^ 2 * y ^ 2))
        ≤ 1 / ((t / 2) * y ^ 2) := one_div_le_one_div_of_le (by positivity) hge
      _ = (2 / t) / y ^ 2 := by field_simp [ht.1.ne', hy0.ne']

private lemma g_zero_nonneg (t : ℝ) : 0 ≤ g 0 t := by
  by_cases ht : t ∈ Set.Ioo (0 : ℝ) 2
  · rw [g_zero_eq_integral_Ioi ht]
    refine mul_nonneg (by positivity) ?_
    exact MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun y _ => by positivity
  · simp [g, ht]

private lemma abs_g_le_g_zero (n : ℕ) (t : ℝ) : |g n t| ≤ g 0 t := by
  by_cases ht : t ∈ Set.Ioo (0 : ℝ) 2
  · rw [g_eq_integral_Ioi n ht, g_zero_eq_integral_Ioi ht, abs_mul,
      abs_of_pos (one_div_pos.mpr Real.pi_pos)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 : ‖∫ y in Set.Ioi (0 : ℝ),
        Real.cos (2 * n * psiMap t y) / Real.sqrt ((1 + y ^ 2) * (1 + (t / 2) ^ 2 * y ^ 2))‖ ≤
        ∫ y in Set.Ioi (0 : ℝ),
        ‖Real.cos (2 * n * psiMap t y) / Real.sqrt ((1 + y ^ 2) * (1 + (t / 2) ^ 2 * y ^ 2))‖ :=
      MeasureTheory.norm_integral_le_integral_norm _
    rw [Real.norm_eq_abs] at h1
    refine le_trans h1 ?_
    have hint_n : IntegrableOn (fun y : ℝ =>
        ‖Real.cos (2 * n * psiMap t y) / Real.sqrt ((1 + y ^ 2) * (1 + (t / 2) ^ 2 * y ^ 2))‖)
        (Set.Ioi 0) volume := by
      have hc : ContinuousOn (fun y : ℝ =>
          Real.cos (2 * n * psiMap t y) / Real.sqrt ((1 + y ^ 2) * (1 + (t / 2) ^ 2 * y ^ 2)))
          (Set.Ioi 0) := by
        refine ContinuousOn.div ?_ ?_ ?_
        · exact (Real.continuous_cos.comp (continuous_const.mul
            (Real.continuous_arccos.comp (Continuous.div (by fun_prop) (by fun_prop)
              (fun y => (Real.sqrt_pos.mpr (by positivity)).ne'))))).continuousOn
        · exact Continuous.continuousOn (by fun_prop)
        · intro y _; exact (Real.sqrt_pos.mpr (by positivity)).ne'
      refine (integrableOn_g_zero_y ht).mono' (hc.norm.aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y _
      rw [norm_norm, Real.norm_eq_abs, abs_div, abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
      exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (Real.sqrt_nonneg _)
    refine MeasureTheory.setIntegral_mono_on hint_n (integrableOn_g_zero_y ht) measurableSet_Ioi fun y _ => ?_
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
    exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (Real.sqrt_nonneg _)
  · simp [g, ht]

private lemma g_zero_le_log_bound {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 2) :
    g 0 t ≤ (2 + Real.log (2 / t)) / Real.pi := by
  rw [g_zero_eq_integral_Ioi ht]
  have ht0 : 0 < t := ht.1
  have h2t : 1 < 2 / t := (one_lt_div ht0).mpr ht.2
  have hunion1 : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := by
    ext y; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]; constructor
    · intro hy; by_cases h : y ≤ 1
      · exact Or.inl ⟨hy, h⟩
      · exact Or.inr (lt_of_not_ge h)
    · rintro (⟨hy, _⟩ | hy); exact hy; linarith
  have hunion2 : Set.Ioi (1 : ℝ) = Set.Ioc 1 (2 / t) ∪ Set.Ioi (2 / t) := by
    ext y; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]; constructor
    · intro hy; by_cases h : y ≤ 2 / t
      · exact Or.inl ⟨hy, h⟩
      · exact Or.inr (lt_of_not_ge h)
    · rintro (⟨hy, _⟩ | hy); exact hy; linarith
  have hint := integrableOn_g_zero_y ht
  have hsplit : ∫ y in Set.Ioi (0 : ℝ), 1 / Real.sqrt ((1 + y ^ 2) * (1 + (t / 2) ^ 2 * y ^ 2)) =
      (∫ y in Set.Ioc (0 : ℝ) 1, 1 / Real.sqrt ((1 + y ^ 2) * (1 + (t / 2) ^ 2 * y ^ 2))) +
      (∫ y in Set.Ioc (1 : ℝ) (2 / t), 1 / Real.sqrt ((1 + y ^ 2) * (1 + (t / 2) ^ 2 * y ^ 2))) +
      (∫ y in Set.Ioi (2 / t), 1 / Real.sqrt ((1 + y ^ 2) * (1 + (t / 2) ^ 2 * y ^ 2))) := by
    have hdisj1 : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioi 1) :=
      Set.disjoint_left.mpr fun y hy1 hy2 => not_lt_of_ge hy1.2 hy2
    have hdisj2 : Disjoint (Set.Ioc (1 : ℝ) (2 / t)) (Set.Ioi (2 / t)) :=
      Set.disjoint_left.mpr fun y hy1 hy2 => not_lt_of_ge hy1.2 hy2
    rw [hunion1, MeasureTheory.setIntegral_union hdisj1 measurableSet_Ioi
      (hint.mono_set (fun y hy => hy.1))
      (hint.mono_set (Set.Ioi_subset_Ioi zero_le_one))]
    rw [hunion2, MeasureTheory.setIntegral_union hdisj2 measurableSet_Ioi
      (hint.mono_set (fun y (hy : y ∈ Set.Ioc 1 (2 / t)) => lt_trans zero_lt_one hy.1))
      (hint.mono_set (fun y (hy : y ∈ Set.Ioi (2 / t)) => lt_trans (show (0 : ℝ) < 2 / t by positivity) hy))]
    ring
  have hp1 : ∫ y in Set.Ioc (0 : ℝ) 1, 1 / Real.sqrt ((1 + y ^ 2) * (1 + (t / 2) ^ 2 * y ^ 2)) ≤ 1 := by
    calc ∫ y in Set.Ioc (0 : ℝ) 1, 1 / Real.sqrt ((1 + y ^ 2) * (1 + (t / 2) ^ 2 * y ^ 2))
        ≤ ∫ _ in Set.Ioc (0 : ℝ) 1, (1 : ℝ) := by
          refine MeasureTheory.setIntegral_mono_on (hint.mono_set (fun y hy => hy.1))
            (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun y _ => ?_
          have hge1 : (1 : ℝ) ≤ Real.sqrt ((1 + y ^ 2) * (1 + (t / 2) ^ 2 * y ^ 2)) := by
            rw [← Real.sqrt_one]
            have h1 : 1 ≤ 1 + y ^ 2 := by nlinarith [sq_nonneg y]
            have h2 : 1 ≤ 1 + (t / 2) ^ 2 * y ^ 2 := by nlinarith [mul_nonneg (sq_nonneg (t / 2)) (sq_nonneg y)]
            exact Real.sqrt_le_sqrt (by nlinarith)
          exact div_le_one_of_le₀ hge1 (Real.sqrt_nonneg _)
      _ = 1 := by simp
  have hp2 : ∫ y in Set.Ioc (1 : ℝ) (2 / t),
      1 / Real.sqrt ((1 + y ^ 2) * (1 + (t / 2) ^ 2 * y ^ 2)) ≤ Real.log (2 / t) := by
    have hinv_int : IntegrableOn (fun y : ℝ => y⁻¹) (Set.Ioc 1 (2 / t)) volume := by
      have hc : ContinuousOn (fun y : ℝ => y⁻¹) (Set.Icc 1 (2 / t)) :=
        continuousOn_inv₀.mono fun y hy => (lt_of_lt_of_le zero_lt_one hy.1).ne'
      exact (hc.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    calc ∫ y in Set.Ioc (1 : ℝ) (2 / t), 1 / Real.sqrt ((1 + y ^ 2) * (1 + (t / 2) ^ 2 * y ^ 2))
        ≤ ∫ y in Set.Ioc (1 : ℝ) (2 / t), y⁻¹ := by
          refine MeasureTheory.setIntegral_mono_on
            (hint.mono_set (fun y (hy : y ∈ Set.Ioc 1 (2 / t)) => lt_trans zero_lt_one hy.1))
            hinv_int measurableSet_Ioc fun y hy => ?_
          have hy0 : 0 < y := lt_trans zero_lt_one (Set.mem_Ioc.mp hy).1
          have hge : y ≤ Real.sqrt ((1 + y ^ 2) * (1 + (t / 2) ^ 2 * y ^ 2)) := by
            have h1 : y ^ 2 ≤ 1 + y ^ 2 := by linarith
            have h2 : 1 ≤ 1 + (t / 2) ^ 2 * y ^ 2 := by nlinarith [mul_nonneg (sq_nonneg (t / 2)) (sq_nonneg y)]
            calc y = Real.sqrt (y ^ 2) := (Real.sqrt_sq hy0.le).symm
              _ ≤ Real.sqrt ((1 + y ^ 2) * (1 + (t / 2) ^ 2 * y ^ 2)) :=
                Real.sqrt_le_sqrt (by nlinarith [sq_nonneg y])
          rw [← one_div]
          exact one_div_le_one_div_of_le hy0 hge
      _ = ∫ y in (1 : ℝ)..(2 / t), y⁻¹ := (intervalIntegral.integral_of_le h2t.le).symm
      _ = Real.log (2 / t) := by
          rw [integral_inv_of_pos zero_lt_one (by positivity), div_one]
  have hp3 : ∫ y in Set.Ioi (2 / t), 1 / Real.sqrt ((1 + y ^ 2) * (1 + (t / 2) ^ 2 * y ^ 2)) ≤ 1 := by
    have hrpow_int : IntegrableOn (fun y : ℝ => (2 / t) * y ^ (-2 : ℝ)) (Set.Ioi (2 / t)) volume :=
      (integrableOn_Ioi_rpow_of_lt (show (-2 : ℝ) < -1 by norm_num) (show (0 : ℝ) < 2 / t by positivity)).const_mul (2 / t)
    have hrpow_eq : ∫ y in Set.Ioi (2 / t), (2 / t) * y ^ (-2 : ℝ) = 1 := by
      rw [MeasureTheory.integral_const_mul, integral_Ioi_rpow_of_lt (show (-2 : ℝ) < -1 by norm_num) (show (0 : ℝ) < 2 / t by positivity)]
      have hval : (-2 : ℝ) + 1 = -1 := by norm_num
      rw [hval, Real.rpow_neg_one]
      field_simp [ht0.ne']
    calc ∫ y in Set.Ioi (2 / t), 1 / Real.sqrt ((1 + y ^ 2) * (1 + (t / 2) ^ 2 * y ^ 2))
        ≤ ∫ y in Set.Ioi (2 / t), (2 / t) * y ^ (-2 : ℝ) := by
          refine MeasureTheory.setIntegral_mono_on (hint.mono_set (fun y hy => lt_trans (show (0 : ℝ) < 2 / t by positivity) hy))
            hrpow_int measurableSet_Ioi fun y hy => ?_
          have hy0 : 0 < y := lt_trans (show (0 : ℝ) < 2 / t by positivity) hy
          have hge : (t / 2) * y ^ 2 ≤ Real.sqrt ((1 + y ^ 2) * (1 + (t / 2) ^ 2 * y ^ 2)) := by
            rw [← Real.sqrt_sq (by positivity : 0 ≤ (t / 2) * y ^ 2)]
            have h1 : y ^ 2 ≤ 1 + y ^ 2 := by linarith
            have h2 : (t / 2) ^ 2 * y ^ 2 ≤ 1 + (t / 2) ^ 2 * y ^ 2 := by linarith
            exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg y, sq_nonneg (t / 2), mul_nonneg (sq_nonneg (t / 2)) (sq_nonneg y)])
          rw [Real.rpow_neg hy0.le, Real.rpow_two]
          calc 1 / Real.sqrt ((1 + y ^ 2) * (1 + (t / 2) ^ 2 * y ^ 2))
              ≤ 1 / ((t / 2) * y ^ 2) := one_div_le_one_div_of_le (by positivity) hge
            _ = (2 / t) * (y ^ 2)⁻¹ := by field_simp [ht0.ne', hy0.ne']
      _ = 1 := hrpow_eq
  rw [hsplit]
  have hsum : (∫ y in Set.Ioc (0 : ℝ) 1, 1 / Real.sqrt ((1 + y ^ 2) * (1 + (t / 2) ^ 2 * y ^ 2))) +
      (∫ y in Set.Ioc (1 : ℝ) (2 / t), 1 / Real.sqrt ((1 + y ^ 2) * (1 + (t / 2) ^ 2 * y ^ 2))) +
      (∫ y in Set.Ioi (2 / t), 1 / Real.sqrt ((1 + y ^ 2) * (1 + (t / 2) ^ 2 * y ^ 2))) ≤
      2 + Real.log (2 / t) := by linarith
  calc (1 / Real.pi) * _ ≤ (1 / Real.pi) * (2 + Real.log (2 / t)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (2 + Real.log (2 / t)) / Real.pi := by ring

private lemma g_zero_le_rpow_bound {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 2) :
    g 0 t ≤ (6 / Real.pi) * (2 / t) ^ (1 / 4 : ℝ) := by
  have ht0 : 0 < t := ht.1
  have h2t : 1 ≤ 2 / t := (one_le_div ht0).mpr ht.2.le
  have hu_ge : (1 : ℝ) ≤ (2 / t) ^ (1 / 4 : ℝ) := Real.one_le_rpow h2t (by norm_num)
  have hlog : Real.log (2 / t) ≤ 4 * (2 / t) ^ (1 / 4 : ℝ) := by
    have h1 : Real.log ((2 / t) ^ (1 / 4 : ℝ)) ≤ (2 / t) ^ (1 / 4 : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by positivity) _)
    rw [Real.log_rpow (by positivity)] at h1
    linarith
  calc g 0 t ≤ (2 + Real.log (2 / t)) / Real.pi := g_zero_le_log_bound ht
    _ ≤ (2 * (2 / t) ^ (1 / 4 : ℝ) + 4 * (2 / t) ^ (1 / 4 : ℝ)) / Real.pi :=
        div_le_div_of_nonneg_right (by linarith) Real.pi_pos.le
    _ = (6 / Real.pi) * (2 / t) ^ (1 / 4 : ℝ) := by ring

private lemma integral_Ioo_sin_cos_change {φ : ℝ} (hφ : φ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2))
    (h : ℝ → ℝ) :
    ∫ t in Set.Ioo (0 : ℝ) (2 * Real.sin φ), h t / Real.sqrt (4 * Real.sin φ ^ 2 - t ^ 2) =
      ∫ u in Set.Ioo (0 : ℝ) (Real.pi / 2), h (2 * Real.sin φ * Real.cos u) := by
  have hs : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ.1 (by linarith [hφ.2, Real.pi_pos])
  let f : ℝ → ℝ := fun u => 2 * Real.sin φ * Real.cos u
  have hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      HasDerivWithinAt f (-(2 * Real.sin φ * Real.sin u)) (Set.Ioo 0 (Real.pi / 2)) u := by
    intro u _
    have h1 := (Real.hasDerivAt_cos u).const_mul (2 * Real.sin φ)
    exact (by simpa [f] using h1 : HasDerivAt f (-(2 * Real.sin φ * Real.sin u)) u).hasDerivWithinAt
  have hinj : Set.InjOn f (Set.Ioo 0 (Real.pi / 2)) := by
    intro u hu v hv huv
    have hcos : Real.cos u = Real.cos v := mul_left_cancel₀ (by positivity : 2 * Real.sin φ ≠ 0) huv
    exact Real.strictAntiOn_cos.injOn ⟨hu.1.le, by linarith [hu.2, Real.pi_pos]⟩
      ⟨hv.1.le, by linarith [hv.2, Real.pi_pos]⟩ hcos
  have himg : f '' Set.Ioo 0 (Real.pi / 2) = Set.Ioo 0 (2 * Real.sin φ) := by
    ext t
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hcu : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1, Real.pi_pos], hu.2⟩
      have hcu1 : Real.cos u < 1 := by
        rw [← Real.cos_zero]
        exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [hu.2, Real.pi_pos]) hu.1
      exact ⟨by positivity, by nlinarith⟩
    · intro ht
      let c := t / (2 * Real.sin φ)
      have hc0 : 0 < c := div_pos ht.1 (by positivity)
      have hc1 : c < 1 := (div_lt_one (by positivity)).mpr ht.2
      refine ⟨Real.arccos c, ?_, ?_⟩
      · constructor
        · have : (0 : ℝ) = Real.arccos 1 := Real.arccos_one.symm
          rw [this]
          exact Real.arccos_lt_arccos (by linarith) hc1 le_rfl
        · have : Real.pi / 2 = Real.arccos 0 := Real.arccos_zero.symm
          rw [this]
          exact Real.arccos_lt_arccos (by linarith) hc0 hc1.le
      · simp only [f]
        rw [Real.cos_arccos (by linarith) hc1.le]
        simp only [c]; field_simp [hs.ne']
  rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
  have hsu : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu.2, Real.pi_pos])
  rw [smul_eq_mul, abs_neg, abs_of_pos (by positivity)]
  have hsq : Real.sqrt (4 * Real.sin φ ^ 2 - (2 * Real.sin φ * Real.cos u) ^ 2) =
      2 * Real.sin φ * Real.sin u := by
    have hval : 4 * Real.sin φ ^ 2 - (2 * Real.sin φ * Real.cos u) ^ 2 =
        (2 * Real.sin φ * Real.sin u) ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq u]
    rw [hval, Real.sqrt_sq (by positivity)]
  simp only [f]
  rw [hsq]
  field_simp [hs.ne', hsu.ne']

private lemma lintegral_Ioo_sin_cos_change {φ : ℝ} (hφ : φ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2)) :
    ∫⁻ t in Set.Ioo (0 : ℝ) (2 * Real.sin φ),
        ENNReal.ofReal (1 / Real.sqrt (4 * Real.sin φ ^ 2 - t ^ 2)) =
      ENNReal.ofReal (Real.pi / 2) := by
  have hs : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ.1 (by linarith [hφ.2, Real.pi_pos])
  let f : ℝ → ℝ := fun u => 2 * Real.sin φ * Real.cos u
  have hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      HasDerivWithinAt f (-(2 * Real.sin φ * Real.sin u)) (Set.Ioo 0 (Real.pi / 2)) u := by
    intro u _
    have h1 := (Real.hasDerivAt_cos u).const_mul (2 * Real.sin φ)
    exact (by simpa [f] using h1 : HasDerivAt f (-(2 * Real.sin φ * Real.sin u)) u).hasDerivWithinAt
  have hinj : Set.InjOn f (Set.Ioo 0 (Real.pi / 2)) := by
    intro u hu v hv huv
    have hcos : Real.cos u = Real.cos v := mul_left_cancel₀ (by positivity : 2 * Real.sin φ ≠ 0) huv
    exact Real.strictAntiOn_cos.injOn ⟨hu.1.le, by linarith [hu.2, Real.pi_pos]⟩
      ⟨hv.1.le, by linarith [hv.2, Real.pi_pos]⟩ hcos
  have himg : f '' Set.Ioo 0 (Real.pi / 2) = Set.Ioo 0 (2 * Real.sin φ) := by
    ext t
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hcu : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1, Real.pi_pos], hu.2⟩
      have hcu1 : Real.cos u < 1 := by
        rw [← Real.cos_zero]
        exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [hu.2, Real.pi_pos]) hu.1
      exact ⟨by positivity, by nlinarith⟩
    · intro ht
      let c := t / (2 * Real.sin φ)
      have hc0 : 0 < c := div_pos ht.1 (by positivity)
      have hc1 : c < 1 := (div_lt_one (by positivity)).mpr ht.2
      refine ⟨Real.arccos c, ?_, ?_⟩
      · constructor
        · rw [← Real.arccos_one]; exact Real.arccos_lt_arccos (by linarith) hc1 le_rfl
        · rw [← Real.arccos_zero]; exact Real.arccos_lt_arccos (by linarith) hc0 hc1.le
      · simp only [f]; rw [Real.cos_arccos (by linarith) hc1.le]; simp only [c]; field_simp [hs.ne']
  rw [← himg, MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hderiv hinj]
  have hcongr : ∀ u ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      ENNReal.ofReal |-(2 * Real.sin φ * Real.sin u)| *
        ENNReal.ofReal (1 / Real.sqrt (4 * Real.sin φ ^ 2 - f u ^ 2)) = 1 := by
    intro u hu
    have hsu : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu.2, Real.pi_pos])
    rw [abs_neg, abs_of_pos (by positivity)]
    have hsq : Real.sqrt (4 * Real.sin φ ^ 2 - f u ^ 2) = 2 * Real.sin φ * Real.sin u := by
      simp only [f]
      have hval : 4 * Real.sin φ ^ 2 - (2 * Real.sin φ * Real.cos u) ^ 2 =
          (2 * Real.sin φ * Real.sin u) ^ 2 := by nlinarith [Real.sin_sq_add_cos_sq u]
      rw [hval, Real.sqrt_sq (by positivity)]
    rw [hsq, ← ENNReal.ofReal_mul (by positivity)]
    have : (2 * Real.sin φ * Real.sin u) * (1 / (2 * Real.sin φ * Real.sin u)) = 1 := by
      field_simp [hs.ne', hsu.ne']
    rw [this, ENNReal.ofReal_one]
  rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo hcongr]
  simp [Real.volume_Ioo]

private lemma integrableOn_kernel_Ioo :
    IntegrableOn (fun p : ℝ × ℝ =>
        if p.2 < 2 * Real.sin p.1 then 1 / Real.sqrt (4 * Real.sin p.1 ^ 2 - p.2 ^ 2) else 0)
      (Set.Ioo (0 : ℝ) (Real.pi / 2) ×ˢ Set.Ioo (0 : ℝ) 2) (volume.prod volume) := by
  let K : ℝ × ℝ → ℝ := fun p =>
    if p.2 < 2 * Real.sin p.1 then 1 / Real.sqrt (4 * Real.sin p.1 ^ 2 - p.2 ^ 2) else 0
  have hmeas : Measurable K := by
    refine Measurable.ite ?_ ?_ measurable_const
    · exact measurableSet_lt measurable_snd (measurable_const.mul (Real.measurable_sin.comp measurable_fst))
    · exact measurable_const.div (Real.continuous_sqrt.measurable.comp
        ((measurable_const.mul ((Real.measurable_sin.comp measurable_fst).pow_const 2)).sub
          (measurable_snd.pow_const 2)))
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, ← Measure.prod_restrict]
  have htonelli : ∫⁻ p : ℝ × ℝ, ‖K p‖ₑ
      ∂((volume.restrict (Set.Ioo (0 : ℝ) (Real.pi / 2))).prod (volume.restrict (Set.Ioo (0 : ℝ) 2))) =
      ∫⁻ φ in Set.Ioo (0 : ℝ) (Real.pi / 2), ∫⁻ t in Set.Ioo (0 : ℝ) 2, ‖K (φ, t)‖ₑ :=
    MeasureTheory.lintegral_prod (fun p => ‖K p‖ₑ) hmeas.enorm.aemeasurable
  rw [htonelli]
  have hinner : ∀ φ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      ∫⁻ t in Set.Ioo (0 : ℝ) 2, ‖K (φ, t)‖ₑ = ENNReal.ofReal (Real.pi / 2) := by
    intro φ hφ
    have hsin_le : 2 * Real.sin φ ≤ 2 := by linarith [Real.sin_le_one φ]
    have hsub : Set.Ioo (0 : ℝ) (2 * Real.sin φ) ⊆ Set.Ioo 0 2 :=
      Set.Ioo_subset_Ioo_right hsin_le
    have heq : ∀ t ∈ Set.Ioo (0 : ℝ) 2,
        ‖K (φ, t)‖ₑ = Set.indicator (Set.Ioo 0 (2 * Real.sin φ))
          (fun t => ENNReal.ofReal (1 / Real.sqrt (4 * Real.sin φ ^ 2 - t ^ 2))) t := by
      intro t ht
      by_cases hlt : t < 2 * Real.sin φ
      · have hmem : t ∈ Set.Ioo (0 : ℝ) (2 * Real.sin φ) := ⟨ht.1, hlt⟩
        simp only [K, hlt, ↓reduceIte, Set.indicator_of_mem hmem]
        rw [Real.enorm_eq_ofReal (by positivity)]
      · have hnmem : t ∉ Set.Ioo (0 : ℝ) (2 * Real.sin φ) := fun h => hlt h.2
        simp only [K, hlt, ↓reduceIte, Set.indicator_of_notMem hnmem, enorm_zero]
    rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo heq]
    rw [MeasureTheory.lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_eq_left.mpr hsub]
    exact lintegral_Ioo_sin_cos_change hφ
  rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo hinner]
  simp [Real.volume_Ioo]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

private lemma lt_two_sin_iff_arcsin_lt {φ t : ℝ} (hφ : φ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2))
    (ht : t ∈ Set.Ioo (0 : ℝ) 2) :
    t < 2 * Real.sin φ ↔ Real.arcsin (t / 2) < φ := by
  constructor
  · intro h
    have h1 : t / 2 < Real.sin φ := by linarith
    have h2 : Real.arcsin (t / 2) < Real.arcsin (Real.sin φ) :=
      Real.strictMonoOn_arcsin ⟨by linarith [ht.1], by linarith [ht.2]⟩
        ⟨by linarith [Real.sin_pos_of_pos_of_lt_pi hφ.1 (by linarith [hφ.2, Real.pi_pos])],
         Real.sin_le_one φ⟩ h1
    rwa [Real.arcsin_sin (by linarith [hφ.1, Real.pi_pos]) hφ.2.le] at h2
  · intro h
    have h1 : Real.sin (Real.arcsin (t / 2)) < Real.sin φ :=
      Real.sin_lt_sin_of_lt_of_le_pi_div_two
        (by linarith [Real.arcsin_pos.mpr (show 0 < t / 2 by linarith [ht.1]), Real.pi_pos])
        hφ.2.le h
    rw [Real.sin_arcsin (by linarith [ht.1]) (by linarith [ht.2])] at h1
    linarith

private lemma measurable_g (n : ℕ) : Measurable (g n) := by
  let F : ℝ × ℝ → ℝ := fun p =>
    if p.2 < 2 * Real.sin p.1 then
      Real.cos (2 * n * p.1) / Real.sqrt (4 * Real.sin p.1 ^ 2 - p.2 ^ 2)
    else 0
  have hmeasF : Measurable F := by
    refine Measurable.ite ?_ ?_ measurable_const
    · exact measurableSet_lt measurable_snd (measurable_const.mul (Real.measurable_sin.comp measurable_fst))
    · exact (Real.measurable_cos.comp (measurable_const.mul measurable_fst)).div
        (Real.continuous_sqrt.measurable.comp ((measurable_const.mul
          ((Real.measurable_sin.comp measurable_fst).pow_const 2)).sub (measurable_snd.pow_const 2)))
  have hcomp_meas : Measurable (fun t : ℝ =>
      (2 / Real.pi) * ∫ φ in Set.Ioo (0 : ℝ) (Real.pi / 2), F (φ, t)) := by
    exact measurable_const.mul (StronglyMeasurable.integral_prod_left hmeasF.stronglyMeasurable).measurable
  have heq : g n = Set.indicator (Set.Ioo (0 : ℝ) 2)
      (fun t => (2 / Real.pi) * ∫ φ in Set.Ioo (0 : ℝ) (Real.pi / 2), F (φ, t)) := by
    ext t
    by_cases ht : t ∈ Set.Ioo (0 : ℝ) 2
    · simp only [g, ht, ↓reduceIte, Set.indicator_of_mem ht]
      congr 1
      have hsub : Set.Ioo (Real.arcsin (t / 2)) (Real.pi / 2) ⊆ Set.Ioo 0 (Real.pi / 2) :=
        Set.Ioo_subset_Ioo_left (Real.arcsin_pos.mpr (by linarith [ht.1])).le
      rw [setIntegral_subset_indicator measurableSet_Ioo hsub]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun φ hφ => ?_
      simp only [F]
      by_cases hlt : t < 2 * Real.sin φ
      · have hmem : φ ∈ Set.Ioo (Real.arcsin (t / 2)) (Real.pi / 2) :=
          ⟨(lt_two_sin_iff_arcsin_lt hφ ht).mp hlt, hφ.2⟩
        simp [hlt, Set.indicator_of_mem hmem]
      · have hnmem : φ ∉ Set.Ioo (Real.arcsin (t / 2)) (Real.pi / 2) :=
          fun h => hlt ((lt_two_sin_iff_arcsin_lt hφ ht).mpr h.1)
        simp [hlt, Set.indicator_of_notMem hnmem]
    · simp [g, ht]
  rw [heq]
  exact hcomp_meas.indicator measurableSet_Ioo

private lemma aestronglyMeasurable_g (n : ℕ) : AEStronglyMeasurable (g n) volume :=
  (measurable_g n).aestronglyMeasurable

private lemma integrable_g_zero_sq : Integrable (fun t : ℝ => g 0 t ^ 2) volume := by
  have hdom : IntegrableOn (fun t : ℝ => (36 * Real.sqrt 2 / Real.pi ^ 2) * t ^ (-1 / 2 : ℝ))
      (Set.Ioo 0 2) volume := by
    have hr := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 2)
      (r := (-1 / 2 : ℝ)) (by norm_num)
    have hi : IntegrableOn (fun t : ℝ => t ^ (-1 / 2 : ℝ)) (Set.Ioc 0 2) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp hr
    exact (hi.mono_set Set.Ioo_subset_Ioc_self).const_mul _
  have hon : IntegrableOn (fun t : ℝ => g 0 t ^ 2) (Set.Ioo 0 2) volume := by
    refine hdom.mono' ((aestronglyMeasurable_g 0).pow 2).restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hle := g_zero_le_rpow_bound ht
    have h2t_pos : 0 < 2 / t := div_pos zero_lt_two ht.1
    have hsq := sq_le_sq₀ (g_zero_nonneg t)
      (mul_nonneg (by positivity) (Real.rpow_nonneg h2t_pos.le _)) |>.mpr hle
    refine le_trans hsq ?_
    rw [mul_pow, ← Real.rpow_natCast ((2 / t) ^ (1 / 4 : ℝ)) 2,
      ← Real.rpow_mul h2t_pos.le]
    have hexp : (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 := by norm_num
    have hneg_half : (-1 / 2 : ℝ) = -(1 / 2 : ℝ) := by norm_num
    rw [hexp, Real.div_rpow (by norm_num : (0 : ℝ) ≤ 2) ht.1.le,
      Real.sqrt_eq_rpow, hneg_half, Real.rpow_neg ht.1.le]
    ring_nf
    exact le_rfl
  rw [← MeasureTheory.integrableOn_univ]
  have heq : (fun t : ℝ => g 0 t ^ 2) = Set.indicator (Set.Ioo (0 : ℝ) 2) (fun t => g 0 t ^ 2) := by
    ext t
    by_cases ht : t ∈ Set.Ioo (0 : ℝ) 2
    · simp [Set.indicator_of_mem ht]
    · simp [g, ht]
  rw [heq, MeasureTheory.integrableOn_univ]
  exact (MeasureTheory.integrable_indicator_iff measurableSet_Ioo).mpr hon

private lemma integrable_g_sq (n : ℕ) : Integrable (fun t : ℝ => g n t ^ 2) volume := by
  refine integrable_g_zero_sq.mono' ((aestronglyMeasurable_g n).pow 2) ?_
  filter_upwards with t
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  rw [← sq_abs (g n t)]
  exact sq_le_sq₀ (abs_nonneg _) (g_zero_nonneg t) |>.mpr (abs_g_le_g_zero n t)

private lemma integrable_g (n : ℕ) : Integrable (g n) volume := by
  have hon : IntegrableOn (g n) (Set.Ioo (0 : ℝ) 2) volume := by
    have hdom : IntegrableOn (fun t : ℝ => (1 : ℝ) + g 0 t ^ 2) (Set.Ioo 0 2) volume :=
      (integrableOn_const (hs := measure_Ioo_lt_top.ne)).add integrable_g_zero_sq.integrableOn
    refine hdom.mono' (aestronglyMeasurable_g n).restrict ?_
    filter_upwards with t
    rw [Real.norm_eq_abs]
    have h1 := abs_g_le_g_zero n t
    nlinarith [sq_nonneg (g 0 t - 1)]
  have heq : g n = Set.indicator (Set.Ioo (0 : ℝ) 2) (g n) := by
    ext t
    by_cases ht : t ∈ Set.Ioo (0 : ℝ) 2
    · simp [Set.indicator_of_mem ht]
    · simp [g, ht]
  rw [heq]
  exact (MeasureTheory.integrable_indicator_iff measurableSet_Ioo).mpr hon

private lemma besselJ_sq_eq_cosine_transform (n : ℕ) (r : ℝ) :
    J n r ^ 2 = (2 / Real.pi) * ∫ t : ℝ, g n t * Real.cos (r * t) := by
  rw [besselJ_sq_eq_neumann]
  have h1 : ∀ φ : ℝ, Real.cos (2 * n * φ) * J 0 (2 * r * Real.sin φ) =
      (2 / Real.pi) * ∫ u in (0 : ℝ)..(Real.pi / 2),
        Real.cos (2 * n * φ) * Real.cos (2 * r * Real.sin φ * Real.cos u) := by
    intro φ
    rw [besselJ_zero_eq_cos_cos_half, ← mul_assoc, mul_comm (Real.cos (2 * n * φ)), mul_assoc,
      ← intervalIntegral.integral_const_mul]
  simp_rw [h1]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le (by positivity)]
  rw [← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
  let F : ℝ × ℝ → ℝ := fun p =>
    if p.2 < 2 * Real.sin p.1 then
      Real.cos (2 * n * p.1) * Real.cos (r * p.2) / Real.sqrt (4 * Real.sin p.1 ^ 2 - p.2 ^ 2)
    else 0
  have hinner : ∀ φ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      ∫ u in (0 : ℝ)..(Real.pi / 2),
        Real.cos (2 * n * φ) * Real.cos (2 * r * Real.sin φ * Real.cos u) =
      ∫ t in Set.Ioo (0 : ℝ) 2, F (φ, t) := by
    intro φ hφ
    rw [intervalIntegral.integral_of_le (by positivity),
      ← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
    have hch := integral_Ioo_sin_cos_change hφ (fun t => Real.cos (2 * n * φ) * Real.cos (r * t))
    have hmul : ∀ u : ℝ, r * (2 * Real.sin φ * Real.cos u) = 2 * r * Real.sin φ * Real.cos u := by
      intro u; ring
    simp_rw [hmul] at hch
    rw [← hch]
    have hsub : Set.Ioo (0 : ℝ) (2 * Real.sin φ) ⊆ Set.Ioo 0 2 :=
      Set.Ioo_subset_Ioo_right (by linarith [Real.sin_le_one φ])
    rw [setIntegral_subset_indicator measurableSet_Ioo hsub]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    simp only [F]
    by_cases hlt : t < 2 * Real.sin φ
    · simp [hlt, Set.indicator_of_mem (show t ∈ Set.Ioo (0 : ℝ) (2 * Real.sin φ) from ⟨ht.1, hlt⟩)]
    · simp [hlt]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hinner]
  have hintF : Integrable F
      ((volume.restrict (Set.Ioo (0 : ℝ) (Real.pi / 2))).prod (volume.restrict (Set.Ioo (0 : ℝ) 2))) := by
    rw [Measure.prod_restrict]
    have hmeasF : Measurable F := by
      refine Measurable.ite ?_ ?_ measurable_const
      · exact measurableSet_lt measurable_snd (measurable_const.mul (Real.measurable_sin.comp measurable_fst))
      · exact ((Real.measurable_cos.comp (measurable_const.mul measurable_fst)).mul
          (Real.measurable_cos.comp (measurable_const.mul measurable_snd))).div
          (Real.continuous_sqrt.measurable.comp ((measurable_const.mul
            ((Real.measurable_sin.comp measurable_fst).pow_const 2)).sub (measurable_snd.pow_const 2)))
    refine integrableOn_kernel_Ioo.mono' hmeasF.aestronglyMeasurable ?_
    filter_upwards with p
    simp only [F]
    split_ifs with hlt
    · rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      have h1 : |Real.cos (2 * n * p.1)| * |Real.cos (r * p.2)| ≤ 1 := by
        nlinarith [Real.abs_cos_le_one (2 * n * p.1), Real.abs_cos_le_one (r * p.2),
          abs_nonneg (Real.cos (2 * n * p.1)), abs_nonneg (Real.cos (r * p.2))]
      exact div_le_div_of_nonneg_right h1 (Real.sqrt_nonneg _)
    · simp
  rw [MeasureTheory.integral_integral_swap hintF]
  have houter : (2 / Real.pi) * ((2 / Real.pi) *
      ∫ t in Set.Ioo (0 : ℝ) 2, ∫ φ in Set.Ioo (0 : ℝ) (Real.pi / 2), F (φ, t)) =
      (2 / Real.pi) * ∫ t in Set.Ioo (0 : ℝ) 2, g n t * Real.cos (r * t) := by
    rw [← mul_assoc, mul_comm (2 / Real.pi) (2 / Real.pi), mul_assoc]
    congr 1
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    simp only [g, ht, ↓reduceIte]
    rw [mul_assoc, ← MeasureTheory.integral_mul_const]
    congr 1
    have hsub : Set.Ioo (Real.arcsin (t / 2)) (Real.pi / 2) ⊆ Set.Ioo 0 (Real.pi / 2) :=
      Set.Ioo_subset_Ioo_left (Real.arcsin_pos.mpr (by linarith [ht.1])).le
    rw [setIntegral_subset_indicator measurableSet_Ioo hsub]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun φ hφ => ?_
    simp only [F]
    by_cases hlt : t < 2 * Real.sin φ
    · have hmem : φ ∈ Set.Ioo (Real.arcsin (t / 2)) (Real.pi / 2) :=
        ⟨(lt_two_sin_iff_arcsin_lt hφ ht).mp hlt, hφ.2⟩
      simp only [hlt, ↓reduceIte, Set.indicator_of_mem hmem]
      ring
    · have hnmem : φ ∉ Set.Ioo (Real.arcsin (t / 2)) (Real.pi / 2) :=
        fun h => hlt ((lt_two_sin_iff_arcsin_lt hφ ht).mpr h.1)
      simp [hlt, Set.indicator_of_notMem hnmem]
  rw [houter]
  congr 1
  rw [← MeasureTheory.integral_indicator measurableSet_Ioo]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  by_cases ht : t ∈ Set.Ioo (0 : ℝ) 2
  · rw [Set.indicator_of_mem ht]
  · rw [Set.indicator_of_notMem ht]; simp [g, ht]

/-! ### Section 5: Gaussian-kernel Parseval identity for `beta n` -/

private lemma integral_Ioi_exp_neg_mul_sq_mul_cos {δ : ℝ} (hδ : 0 < δ) (w : ℝ) :
    ∫ r in Set.Ioi (0 : ℝ), Real.exp (-δ * r ^ 2) * Real.cos (r * w) =
      (1 / 2) * Real.sqrt (Real.pi / δ) * Real.exp (-w ^ 2 / (4 * δ)) := by
  have hfg := fourierIntegral_gaussian (b := (δ : ℂ)) (by simpa using hδ) (w : ℂ)
  have hre := congrArg Complex.re hfg
  have hint_c : Integrable (fun x : ℝ =>
      Complex.exp (Complex.I * (w : ℂ) * (x : ℂ)) * Complex.exp (-(δ : ℂ) * (x : ℂ) ^ 2)) volume := by
    have hq := integrable_cexp_quadratic (b := (δ : ℂ)) (by simpa using hδ) (Complex.I * (w : ℂ)) 0
    refine hq.congr (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [← Complex.exp_add]
    congr 1; ring
  have hlhs : (∫ x : ℝ, Complex.exp (Complex.I * (w : ℂ) * (x : ℂ)) *
        Complex.exp (-(δ : ℂ) * (x : ℂ) ^ 2)).re =
      ∫ x : ℝ, Real.exp (-δ * x ^ 2) * Real.cos (x * w) := by
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_c]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    change (Complex.exp (Complex.I * (w : ℂ) * (x : ℂ)) * Complex.exp (-(δ : ℂ) * (x : ℂ) ^ 2)).re = _
    have h1 : Complex.exp (-(δ : ℂ) * (x : ℂ) ^ 2) = ((Real.exp (-δ * x ^ 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; push_cast; rfl
    have h2 : Complex.I * (w : ℂ) * (x : ℂ) = (((x * w : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [h1, h2, Complex.re_mul_ofReal, Complex.exp_ofReal_mul_I_re, mul_comm]
  have hrhs : (((Real.pi : ℂ) / (δ : ℂ)) ^ (1 / 2 : ℂ) *
        Complex.exp (-(w : ℂ) ^ 2 / (4 * (δ : ℂ)))).re =
      Real.sqrt (Real.pi / δ) * Real.exp (-w ^ 2 / (4 * δ)) := by
    have h1 : ((Real.pi : ℂ) / (δ : ℂ)) ^ (1 / 2 : ℂ) = ((Real.sqrt (Real.pi / δ) : ℝ) : ℂ) := by
      rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
      push_cast; rfl
    have h2 : Complex.exp (-(w : ℂ) ^ 2 / (4 * (δ : ℂ))) =
        ((Real.exp (-w ^ 2 / (4 * δ)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; push_cast; rfl
    rw [h1, h2, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hlhs, hrhs] at hre
  have hint_r : Integrable (fun x : ℝ => Real.exp (-δ * x ^ 2) * Real.cos (x * w)) volume := by
    refine (integrable_exp_neg_mul_sq hδ).mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  have hsplit : ∫ x : ℝ, Real.exp (-δ * x ^ 2) * Real.cos (x * w) =
      (∫ x in Set.Iic (0 : ℝ), Real.exp (-δ * x ^ 2) * Real.cos (x * w)) +
      (∫ x in Set.Ioi (0 : ℝ), Real.exp (-δ * x ^ 2) * Real.cos (x * w)) := by
    rw [← MeasureTheory.setIntegral_union (s := Set.Iic (0 : ℝ)) (t := Set.Ioi (0 : ℝ))
      (Set.disjoint_left.mpr fun x (hx1 : x ≤ 0) (hx2 : 0 < x) => not_lt_of_ge hx1 hx2)
      measurableSet_Ioi hint_r.integrableOn hint_r.integrableOn]
    rw [Set.Iic_union_Ioi, MeasureTheory.setIntegral_univ]
  have heven : ∫ x in Set.Iic (0 : ℝ), Real.exp (-δ * x ^ 2) * Real.cos (x * w) =
      ∫ x in Set.Ioi (0 : ℝ), Real.exp (-δ * x ^ 2) * Real.cos (x * w) := by
    have hneg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      (s := Set.Ioi (0 : ℝ)) (f := fun x : ℝ => -x) (f' := fun _ => (-1 : ℝ))
      measurableSet_Ioi (fun x _ => (hasDerivAt_neg x).hasDerivWithinAt)
      (fun x _ y _ h => neg_inj.mp h) (fun x => Real.exp (-δ * x ^ 2) * Real.cos (x * w))
    have himg : (fun x : ℝ => -x) '' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by
      ext x; constructor
      · rintro ⟨y, (hy : 0 < y), rfl⟩; exact neg_lt_zero.mpr hy
      · intro (hx : x < 0); exact ⟨-x, neg_pos.mpr hx, neg_neg x⟩
    rw [himg] at hneg
    rw [← MeasureTheory.setIntegral_congr_set MeasureTheory.Iio_ae_eq_Iic, hneg]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    simp [neg_mul, Real.cos_neg]
  linarith

private lemma integral_Ioi_exp_neg_mul_sq_besselJ_sq_mul_sq (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∫ r in Set.Ioi (0 : ℝ), Real.exp (-δ * r ^ 2) * (J n r ^ 2 * J 0 r ^ 2) =
      ((2 / Real.pi) * ∫ u : ℝ, (1 / Real.sqrt Real.pi) * Real.exp (-u ^ 2) *
        (∫ s : ℝ, g n (s + 2 * Real.sqrt δ * u) * g 0 s)) +
      ((2 / Real.pi) * ∫ u : ℝ, (1 / Real.sqrt Real.pi) * Real.exp (-u ^ 2) *
        (∫ s : ℝ, g n (2 * Real.sqrt δ * u - s) * g 0 s)) := by
  have hprod_eq : ∀ r : ℝ, Real.exp (-δ * r ^ 2) * (J n r ^ 2 * J 0 r ^ 2) =
      (4 / Real.pi ^ 2) * ∫ p : ℝ × ℝ,
        Real.exp (-δ * r ^ 2) * (g n p.1 * Real.cos (r * p.1)) * (g 0 p.2 * Real.cos (r * p.2)) := by
    intro r
    rw [besselJ_sq_eq_cosine_transform n r, besselJ_sq_eq_cosine_transform 0 r]
    have h1 : Integrable (fun t : ℝ => g n t * Real.cos (r * t)) volume :=
      (integrable_g n).norm.mono' ((aestronglyMeasurable_g n).mul (by fun_prop))
        (Filter.Eventually.of_forall fun t => by
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
    have h2 : Integrable (fun s : ℝ => g 0 s * Real.cos (r * s)) volume :=
      (integrable_g 0).norm.mono' ((aestronglyMeasurable_g 0).mul (by fun_prop))
        (Filter.Eventually.of_forall fun s => by
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
    have hp := MeasureTheory.integral_prod_mul (μ := volume) (ν := volume)
      (fun t : ℝ => g n t * Real.cos (r * t)) (fun s : ℝ => g 0 s * Real.cos (r * s))
    have hrew : (∫ p : ℝ × ℝ,
        Real.exp (-δ * r ^ 2) * (g n p.1 * Real.cos (r * p.1)) * (g 0 p.2 * Real.cos (r * p.2))
        ∂(volume.prod volume)) =
        Real.exp (-δ * r ^ 2) * ∫ p : ℝ × ℝ,
          (g n p.1 * Real.cos (r * p.1)) * (g 0 p.2 * Real.cos (r * p.2))
          ∂(volume.prod volume) := by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun p => by ring)
    rw [Measure.volume_eq_prod, hrew, hp]
    ring
  simp_rw [hprod_eq]
  rw [MeasureTheory.integral_const_mul]
  have hint3 : Integrable (fun q : ℝ × (ℝ × ℝ) =>
      Real.exp (-δ * q.1 ^ 2) * (g n q.2.1 * Real.cos (q.1 * q.2.1)) * (g 0 q.2.2 * Real.cos (q.1 * q.2.2)))
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.prod volume)) := by
    have hdom_r : Integrable (fun r : ℝ => Real.exp (-δ * r ^ 2)) (volume.restrict (Set.Ioi 0)) :=
      (integrable_exp_neg_mul_sq hδ).integrableOn
    have hdom_ts : Integrable (fun p : ℝ × ℝ => |g n p.1| * |g 0 p.2|) (volume.prod volume) :=
      (integrable_g n).abs.mul_prod (integrable_g 0).abs
    have hdom : Integrable (fun q : ℝ × (ℝ × ℝ) => Real.exp (-δ * q.1 ^ 2) * (|g n q.2.1| * |g 0 q.2.2|))
        ((volume.restrict (Set.Ioi 0)).prod (volume.prod volume)) :=
      hdom_r.mul_prod hdom_ts
    have hmeas : AEStronglyMeasurable (fun q : ℝ × (ℝ × ℝ) =>
        Real.exp (-δ * q.1 ^ 2) * (g n q.2.1 * Real.cos (q.1 * q.2.1)) * (g 0 q.2.2 * Real.cos (q.1 * q.2.2)))
        ((volume.restrict (Set.Ioi 0)).prod (volume.prod volume)) := by
      have hm1 : AEStronglyMeasurable (fun q : ℝ × (ℝ × ℝ) => Real.exp (-δ * q.1 ^ 2))
          ((volume.restrict (Set.Ioi 0)).prod (volume.prod volume)) := by fun_prop
      have hm2 : AEStronglyMeasurable (fun q : ℝ × (ℝ × ℝ) => g n q.2.1)
          ((volume.restrict (Set.Ioi 0)).prod (volume.prod volume)) :=
        ((aestronglyMeasurable_g n).comp_fst).comp_snd
      have hm3 : AEStronglyMeasurable (fun q : ℝ × (ℝ × ℝ) => Real.cos (q.1 * q.2.1))
          ((volume.restrict (Set.Ioi 0)).prod (volume.prod volume)) := by fun_prop
      have hm4 : AEStronglyMeasurable (fun q : ℝ × (ℝ × ℝ) => g 0 q.2.2)
          ((volume.restrict (Set.Ioi 0)).prod (volume.prod volume)) :=
        ((aestronglyMeasurable_g 0).comp_snd).comp_snd
      have hm5 : AEStronglyMeasurable (fun q : ℝ × (ℝ × ℝ) => Real.cos (q.1 * q.2.2))
          ((volume.restrict (Set.Ioi 0)).prod (volume.prod volume)) := by fun_prop
      exact (hm1.mul (hm2.mul hm3)).mul (hm4.mul hm5)
    refine hdom.mono' hmeas (Filter.Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 : |g n q.2.1| * |Real.cos (q.1 * q.2.1)| ≤ |g n q.2.1| :=
      mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    have h2 : |g 0 q.2.2| * |Real.cos (q.1 * q.2.2)| ≤ |g 0 q.2.2| :=
      mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    calc Real.exp (-δ * q.1 ^ 2) * (|g n q.2.1| * |Real.cos (q.1 * q.2.1)|) *
          (|g 0 q.2.2| * |Real.cos (q.1 * q.2.2)|)
        ≤ Real.exp (-δ * q.1 ^ 2) * |g n q.2.1| * |g 0 q.2.2| := by
          gcongr
      _ = Real.exp (-δ * q.1 ^ 2) * (|g n q.2.1| * |g 0 q.2.2|) := by ring
  rw [MeasureTheory.integral_integral_swap hint3]
  have hinner_r : ∀ p : ℝ × ℝ,
      ∫ r in Set.Ioi (0 : ℝ),
        Real.exp (-δ * r ^ 2) * (g n p.1 * Real.cos (r * p.1)) * (g 0 p.2 * Real.cos (r * p.2)) =
      (1 / 4) * Real.sqrt (Real.pi / δ) * (g n p.1 * g 0 p.2 *
        (Real.exp (-(p.1 - p.2) ^ 2 / (4 * δ)) + Real.exp (-(p.1 + p.2) ^ 2 / (4 * δ)))) := by
    intro p
    have htrig : ∀ r : ℝ,
        Real.exp (-δ * r ^ 2) * (g n p.1 * Real.cos (r * p.1)) * (g 0 p.2 * Real.cos (r * p.2)) =
        (g n p.1 * g 0 p.2 / 2) * (Real.exp (-δ * r ^ 2) * Real.cos (r * (p.1 - p.2)) +
          Real.exp (-δ * r ^ 2) * Real.cos (r * (p.1 + p.2))) := by
      intro r
      have hcc := Real.cos_sub (r * p.1) (r * p.2)
      have hca := Real.cos_add (r * p.1) (r * p.2)
      have hm1 : r * p.1 - r * p.2 = r * (p.1 - p.2) := by ring
      have hm2 : r * p.1 + r * p.2 = r * (p.1 + p.2) := by ring
      rw [hm1] at hcc; rw [hm2] at hca
      have hprod_c : Real.cos (r * p.1) * Real.cos (r * p.2) =
          (Real.cos (r * (p.1 - p.2)) + Real.cos (r * (p.1 + p.2))) / 2 := by linarith
      calc Real.exp (-δ * r ^ 2) * (g n p.1 * Real.cos (r * p.1)) * (g 0 p.2 * Real.cos (r * p.2))
          = Real.exp (-δ * r ^ 2) * g n p.1 * g 0 p.2 * (Real.cos (r * p.1) * Real.cos (r * p.2)) := by ring
        _ = Real.exp (-δ * r ^ 2) * g n p.1 * g 0 p.2 *
            ((Real.cos (r * (p.1 - p.2)) + Real.cos (r * (p.1 + p.2))) / 2) := by rw [hprod_c]
        _ = _ := by ring
    simp_rw [htrig]
    rw [MeasureTheory.integral_const_mul]
    have hi1 : IntegrableOn (fun r : ℝ => Real.exp (-δ * r ^ 2) * Real.cos (r * (p.1 - p.2)))
        (Set.Ioi 0) volume := by
      refine (integrable_exp_neg_mul_sq hδ).integrableOn.mono' (by fun_prop)
        (Filter.Eventually.of_forall fun r => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
    have hi2 : IntegrableOn (fun r : ℝ => Real.exp (-δ * r ^ 2) * Real.cos (r * (p.1 + p.2)))
        (Set.Ioi 0) volume := by
      refine (integrable_exp_neg_mul_sq hδ).integrableOn.mono' (by fun_prop)
        (Filter.Eventually.of_forall fun r => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
    rw [MeasureTheory.integral_add hi1 hi2, integral_Ioi_exp_neg_mul_sq_mul_cos hδ,
      integral_Ioi_exp_neg_mul_sq_mul_cos hδ]
    ring
  simp_rw [hinner_r]
  rw [MeasureTheory.integral_const_mul]
  have hint_m : Integrable (fun p : ℝ × ℝ =>
      g n p.1 * g 0 p.2 * Real.exp (-(p.1 - p.2) ^ 2 / (4 * δ))) (volume.prod volume) := by
    refine ((integrable_g n).abs.mul_prod (integrable_g 0).abs).mono' ?_
      (Filter.Eventually.of_forall fun p => ?_)
    · exact (((aestronglyMeasurable_g n).comp_fst).mul ((aestronglyMeasurable_g 0).comp_snd)).mul
        (by fun_prop)
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp1 : Real.exp (-(p.1 - p.2) ^ 2 / (4 * δ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity))
      exact mul_le_of_le_one_right (by positivity) hexp1
  have hint_p : Integrable (fun p : ℝ × ℝ =>
      g n p.1 * g 0 p.2 * Real.exp (-(p.1 + p.2) ^ 2 / (4 * δ))) (volume.prod volume) := by
    refine ((integrable_g n).abs.mul_prod (integrable_g 0).abs).mono' ?_
      (Filter.Eventually.of_forall fun p => ?_)
    · exact (((aestronglyMeasurable_g n).comp_fst).mul ((aestronglyMeasurable_g 0).comp_snd)).mul
        (by fun_prop)
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp1 : Real.exp (-(p.1 + p.2) ^ 2 / (4 * δ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity))
      exact mul_le_of_le_one_right (by positivity) hexp1
  have hsplit_mp : ∫ p : ℝ × ℝ, g n p.1 * g 0 p.2 *
        (Real.exp (-(p.1 - p.2) ^ 2 / (4 * δ)) + Real.exp (-(p.1 + p.2) ^ 2 / (4 * δ))) =
      (∫ p : ℝ × ℝ, g n p.1 * g 0 p.2 * Real.exp (-(p.1 - p.2) ^ 2 / (4 * δ))) +
      (∫ p : ℝ × ℝ, g n p.1 * g 0 p.2 * Real.exp (-(p.1 + p.2) ^ 2 / (4 * δ))) := by
    simp_rw [mul_add]
    exact MeasureTheory.integral_add hint_m hint_p
  rw [hsplit_mp]
  have hterm_m : ∫ p : ℝ × ℝ, g n p.1 * g 0 p.2 * Real.exp (-(p.1 - p.2) ^ 2 / (4 * δ)) =
      (2 * Real.sqrt δ) * ∫ u : ℝ, Real.exp (-u ^ 2) *
        (∫ s : ℝ, g n (s + 2 * Real.sqrt δ * u) * g 0 s) := by
    rw [Measure.volume_eq_prod, MeasureTheory.integral_prod_symm _ hint_m]
    have hshift : ∀ s : ℝ, ∫ t : ℝ, g n t * g 0 s * Real.exp (-(t - s) ^ 2 / (4 * δ)) =
        (2 * Real.sqrt δ) * ∫ u : ℝ, Real.exp (-u ^ 2) * (g n (s + 2 * Real.sqrt δ * u) * g 0 s) := by
      intro s
      have hsub := MeasureTheory.integral_add_right_eq_self (μ := volume)
        (fun w : ℝ => g n (s + w) * g 0 s * Real.exp (-w ^ 2 / (4 * δ))) (-s)
      have h1 : ∫ t : ℝ, g n t * g 0 s * Real.exp (-(t - s) ^ 2 / (4 * δ)) =
          ∫ w : ℝ, g n (s + w) * g 0 s * Real.exp (-w ^ 2 / (4 * δ)) := by
        rw [← hsub]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        dsimp only
        have ha : s + (t + -s) = t := by ring
        have hb : -(t + -s) ^ 2 = -(t - s) ^ 2 := by ring
        rw [ha, hb]
      rw [h1]
      have hscale := MeasureTheory.Measure.integral_comp_mul_left
        (fun w : ℝ => g n (s + w) * g 0 s * Real.exp (-w ^ 2 / (4 * δ))) (2 * Real.sqrt δ)
      have hcpos : 0 < 2 * Real.sqrt δ := by positivity
      simp only [abs_inv, abs_of_pos hcpos, smul_eq_mul] at hscale
      have h2 := congrArg (fun x => (2 * Real.sqrt δ) * x) hscale
      simp only [← mul_assoc, mul_inv_cancel₀ hcpos.ne', one_mul] at h2
      rw [← h2]
      congr 1
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      dsimp only
      have hsq : -(2 * Real.sqrt δ * u) ^ 2 / (4 * δ) = -u ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hδ.le]
        field_simp [hδ.ne']; ring
      rw [hsq]; ring
    simp_rw [hshift]
    rw [MeasureTheory.integral_const_mul]
    congr 1
    have hint_su : Integrable (fun q : ℝ × ℝ => Real.exp (-q.2 ^ 2) * (g n (q.1 + 2 * Real.sqrt δ * q.2) * g 0 q.1))
        (volume.prod volume) := by
      have hmp := measurePreserving_shear (2 * Real.sqrt δ)
      have hdom : Integrable (fun q : ℝ × ℝ => Real.exp (-q.2 ^ 2) *
          ((g 0 (q.1 + 2 * Real.sqrt δ * q.2) ^ 2 + g 0 q.1 ^ 2) / 2)) (volume.prod volume) := by
        have h1 : Integrable (fun q : ℝ × ℝ => Real.exp (-q.2 ^ 2) * g 0 (q.1 + 2 * Real.sqrt δ * q.2) ^ 2)
            (volume.prod volume) := by
          have hexp1 : Integrable (fun u : ℝ => Real.exp (-u ^ 2)) volume :=
            (integrable_exp_neg_mul_sq zero_lt_one).congr (Filter.Eventually.of_forall fun u => by simp)
          have hbase : Integrable (fun q : ℝ × ℝ => Real.exp (-q.2 ^ 2) * g 0 q.1 ^ 2) (volume.prod volume) :=
            (integrable_g_zero_sq.mul_prod hexp1).congr (Filter.Eventually.of_forall fun q => by ring)
          exact hmp.integrable_comp_of_integrable hbase
        have h2 : Integrable (fun q : ℝ × ℝ => Real.exp (-q.2 ^ 2) * g 0 q.1 ^ 2) (volume.prod volume) := by
          have hexp1 : Integrable (fun u : ℝ => Real.exp (-u ^ 2)) volume :=
            (integrable_exp_neg_mul_sq zero_lt_one).congr (Filter.Eventually.of_forall fun u => by simp)
          exact (integrable_g_zero_sq.mul_prod hexp1).congr (Filter.Eventually.of_forall fun q => by ring)
        exact ((h1.add h2).div_const 2).congr (Filter.Eventually.of_forall fun q => by
          simp only [Pi.add_apply]; ring)
      refine hdom.mono' ?_ (Filter.Eventually.of_forall fun q => ?_)
      · have hmn : Measurable (fun q : ℝ × ℝ => g n (q.1 + 2 * Real.sqrt δ * q.2)) :=
          (measurable_g n).comp (measurable_fst.add (measurable_const.mul measurable_snd))
        exact ((by fun_prop : Measurable fun q : ℝ × ℝ => Real.exp (-q.2 ^ 2)).mul
          (hmn.mul ((measurable_g 0).comp measurable_fst))).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        have hgn := abs_g_le_g_zero n (q.1 + 2 * Real.sqrt δ * q.2)
        have hg0 := g_zero_nonneg q.1
        rw [abs_of_nonneg hg0]
        nlinarith [sq_nonneg (g 0 (q.1 + 2 * Real.sqrt δ * q.2) - g 0 q.1)]
    rw [MeasureTheory.integral_integral_swap hint_su]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    exact MeasureTheory.integral_const_mul (Real.exp (-u ^ 2)) _
  have hterm_p : ∫ p : ℝ × ℝ, g n p.1 * g 0 p.2 * Real.exp (-(p.1 + p.2) ^ 2 / (4 * δ)) =
      (2 * Real.sqrt δ) * ∫ u : ℝ, Real.exp (-u ^ 2) *
        (∫ s : ℝ, g n (2 * Real.sqrt δ * u - s) * g 0 s) := by
    rw [Measure.volume_eq_prod, MeasureTheory.integral_prod_symm _ hint_p]
    have hshift : ∀ s : ℝ, ∫ t : ℝ, g n t * g 0 s * Real.exp (-(t + s) ^ 2 / (4 * δ)) =
        (2 * Real.sqrt δ) * ∫ u : ℝ, Real.exp (-u ^ 2) * (g n (2 * Real.sqrt δ * u - s) * g 0 s) := by
      intro s
      have hsub := MeasureTheory.integral_add_right_eq_self (μ := volume)
        (fun w : ℝ => g n (w - s) * g 0 s * Real.exp (-w ^ 2 / (4 * δ))) s
      have h1 : ∫ t : ℝ, g n t * g 0 s * Real.exp (-(t + s) ^ 2 / (4 * δ)) =
          ∫ w : ℝ, g n (w - s) * g 0 s * Real.exp (-w ^ 2 / (4 * δ)) := by
        rw [← hsub]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        dsimp only
        simp only [add_sub_cancel_right]
      rw [h1]
      have hscale := MeasureTheory.Measure.integral_comp_mul_left
        (fun w : ℝ => g n (w - s) * g 0 s * Real.exp (-w ^ 2 / (4 * δ))) (2 * Real.sqrt δ)
      have hcpos : 0 < 2 * Real.sqrt δ := by positivity
      simp only [abs_inv, abs_of_pos hcpos, smul_eq_mul] at hscale
      have h2 := congrArg (fun x => (2 * Real.sqrt δ) * x) hscale
      simp only [← mul_assoc, mul_inv_cancel₀ hcpos.ne', one_mul] at h2
      rw [← h2]
      congr 1
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      dsimp only
      have hsq : -(2 * Real.sqrt δ * u) ^ 2 / (4 * δ) = -u ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hδ.le]
        field_simp [hδ.ne']; ring
      rw [hsq]; ring
    simp_rw [hshift]
    rw [MeasureTheory.integral_const_mul]
    congr 1
    have hint_su : Integrable (fun q : ℝ × ℝ => Real.exp (-q.2 ^ 2) * (g n (2 * Real.sqrt δ * q.2 - q.1) * g 0 q.1))
        (volume.prod volume) := by
      have hmp : MeasurePreserving (fun q : ℝ × ℝ => (2 * Real.sqrt δ * q.2 - q.1, q.2))
          (volume.prod volume) (volume.prod volume) := by
        have h1 : MeasurePreserving (fun q : ℝ × ℝ => (-q.1, q.2)) (volume.prod volume) (volume.prod volume) :=
          (Measure.measurePreserving_neg volume).prod (MeasurePreserving.id volume)
        have h2 := measurePreserving_shear (2 * Real.sqrt δ)
        have hcomp := h2.comp h1
        convert hcomp using 1
        ext q <;> simp [sub_eq_add_neg, add_comm]
      have hdom : Integrable (fun q : ℝ × ℝ => Real.exp (-q.2 ^ 2) *
          ((g 0 (2 * Real.sqrt δ * q.2 - q.1) ^ 2 + g 0 q.1 ^ 2) / 2)) (volume.prod volume) := by
        have h1 : Integrable (fun q : ℝ × ℝ => Real.exp (-q.2 ^ 2) * g 0 (2 * Real.sqrt δ * q.2 - q.1) ^ 2)
            (volume.prod volume) := by
          have hexp1 : Integrable (fun u : ℝ => Real.exp (-u ^ 2)) volume :=
            (integrable_exp_neg_mul_sq zero_lt_one).congr (Filter.Eventually.of_forall fun u => by simp)
          have hbase : Integrable (fun q : ℝ × ℝ => Real.exp (-q.2 ^ 2) * g 0 q.1 ^ 2) (volume.prod volume) :=
            (integrable_g_zero_sq.mul_prod hexp1).congr (Filter.Eventually.of_forall fun q => by ring)
          exact hmp.integrable_comp_of_integrable hbase
        have h2 : Integrable (fun q : ℝ × ℝ => Real.exp (-q.2 ^ 2) * g 0 q.1 ^ 2) (volume.prod volume) := by
          have hexp1 : Integrable (fun u : ℝ => Real.exp (-u ^ 2)) volume :=
            (integrable_exp_neg_mul_sq zero_lt_one).congr (Filter.Eventually.of_forall fun u => by simp)
          exact (integrable_g_zero_sq.mul_prod hexp1).congr (Filter.Eventually.of_forall fun q => by ring)
        exact ((h1.add h2).div_const 2).congr (Filter.Eventually.of_forall fun q => by
          simp only [Pi.add_apply]; ring)
      refine hdom.mono' ?_ (Filter.Eventually.of_forall fun q => ?_)
      · have hmn : Measurable (fun q : ℝ × ℝ => g n (2 * Real.sqrt δ * q.2 - q.1)) :=
          (measurable_g n).comp ((measurable_const.mul measurable_snd).sub measurable_fst)
        exact ((by fun_prop : Measurable fun q : ℝ × ℝ => Real.exp (-q.2 ^ 2)).mul
          (hmn.mul ((measurable_g 0).comp measurable_fst))).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        have hgn := abs_g_le_g_zero n (2 * Real.sqrt δ * q.2 - q.1)
        have hg0 := g_zero_nonneg q.1
        rw [abs_of_nonneg hg0]
        nlinarith [sq_nonneg (g 0 (2 * Real.sqrt δ * q.2 - q.1) - g 0 q.1)]
    rw [MeasureTheory.integral_integral_swap hint_su]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    exact MeasureTheory.integral_const_mul (Real.exp (-u ^ 2)) _
  rw [hterm_m, hterm_p]
  have hconst : (4 / Real.pi ^ 2) * ((1 / 4) * Real.sqrt (Real.pi / δ) * (2 * Real.sqrt δ)) =
      (2 / Real.pi) * (1 / Real.sqrt Real.pi) := by
    rw [Real.sqrt_div Real.pi_pos.le]
    have hsqpi : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    have hsqδ : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
    have hsqp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    field_simp [Real.pi_ne_zero, hsqδ.ne', hsqp.ne']
    nlinarith [hsqpi]
  have hpull1 : (1 / Real.sqrt Real.pi) * ∫ u : ℝ, Real.exp (-u ^ 2) *
      (∫ s : ℝ, g n (s + 2 * Real.sqrt δ * u) * g 0 s) =
      ∫ u : ℝ, (1 / Real.sqrt Real.pi) * Real.exp (-u ^ 2) *
        (∫ s : ℝ, g n (s + 2 * Real.sqrt δ * u) * g 0 s) := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u => by ring)
  have hpull2 : (1 / Real.sqrt Real.pi) * ∫ u : ℝ, Real.exp (-u ^ 2) *
      (∫ s : ℝ, g n (2 * Real.sqrt δ * u - s) * g 0 s) =
      ∫ u : ℝ, (1 / Real.sqrt Real.pi) * Real.exp (-u ^ 2) *
        (∫ s : ℝ, g n (2 * Real.sqrt δ * u - s) * g 0 s) := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u => by ring)
  rw [← hpull1, ← hpull2]
  linear_combination (∫ u : ℝ, Real.exp (-u ^ 2) * (∫ s : ℝ, g n (s + 2 * Real.sqrt δ * u) * g 0 s)) * hconst +
    (∫ u : ℝ, Real.exp (-u ^ 2) * (∫ s : ℝ, g n (2 * Real.sqrt δ * u - s) * g 0 s)) * hconst

private lemma tendsto_integral_abs_sub_comp_add {f : ℝ → ℝ} (hf : Integrable f volume) :
    Tendsto (fun w : ℝ => ∫ x : ℝ, |f (x + w) - f x|) (nhds 0) (nhds 0) := by
  rw [Metric.tendsto_nhds_nhds]
  intro ε hε
  rcases hf.exists_hasCompactSupport_integral_sub_le (show 0 < ε / 3 by linarith) with
    ⟨φ, hcs, hφ_int, hφ_cont, hφ_intbl⟩
  have huc : UniformContinuous φ := hcs.uniformContinuous_of_continuous hφ_cont
  have hbdd : Bornology.IsBounded (tsupport φ) := hcs.isCompact.isBounded
  rcases hbdd.subset_closedBall (0 : ℝ) with ⟨R, hR⟩
  have hR_pos : 0 < max R 0 + 1 := by positivity
  let M : ℝ := max R 0 + 1
  let η : ℝ := (ε / 4) / (2 * (M + 1))
  have hη : 0 < η := by positivity
  rcases Metric.uniformContinuous_iff.mp huc η hη with ⟨δ, hδ0, hδ⟩
  refine ⟨min δ 1, lt_min hδ0 zero_lt_one, fun w hw => ?_⟩
  rw [Real.dist_eq, sub_zero] at hw ⊢
  have hw1 : |w| < 1 := lt_of_lt_of_le hw (min_le_right _ _)
  have hwδ : |w| < δ := lt_of_lt_of_le hw (min_le_left _ _)
  have hnonneg : 0 ≤ ∫ x : ℝ, |f (x + w) - f x| :=
    MeasureTheory.integral_nonneg fun _ => abs_nonneg _
  rw [abs_of_nonneg hnonneg]
  have htri : ∀ x : ℝ, |f (x + w) - f x| ≤
      |f (x + w) - φ (x + w)| + |φ (x + w) - φ x| + |φ x - f x| := by
    intro x
    calc |f (x + w) - f x|
        = |(f (x + w) - φ (x + w)) + ((φ (x + w) - φ x) + (φ x - f x))| := by ring_nf
      _ ≤ |f (x + w) - φ (x + w)| + |(φ (x + w) - φ x) + (φ x - f x)| := abs_add_le _ _
      _ ≤ |f (x + w) - φ (x + w)| + (|φ (x + w) - φ x| + |φ x - f x|) :=
          add_le_add le_rfl (abs_add_le _ _)
      _ = _ := by ring
  have hi_f : Integrable (fun x : ℝ => |f (x + w) - f x|) volume :=
    ((hf.comp_add_right w).sub hf).abs
  have hi_1 : Integrable (fun x : ℝ => |f (x + w) - φ (x + w)|) volume :=
    ((hf.comp_add_right w).sub (hφ_intbl.comp_add_right w)).abs
  have hi_2 : Integrable (fun x : ℝ => |φ (x + w) - φ x|) volume :=
    ((hφ_intbl.comp_add_right w).sub hφ_intbl).abs
  have hi_3 : Integrable (fun x : ℝ => |φ x - f x|) volume :=
    (hφ_intbl.sub hf).abs
  have hI1 : ∫ x : ℝ, |f (x + w) - φ (x + w)| ≤ ε / 3 := by
    rw [MeasureTheory.integral_add_right_eq_self (fun x => |f x - φ x|) w]
    simpa [Real.norm_eq_abs] using hφ_int
  have hI3 : ∫ x : ℝ, |φ x - f x| ≤ ε / 3 := by
    have : ∀ x : ℝ, |φ x - f x| = ‖f x - φ x‖ := fun x => by rw [Real.norm_eq_abs, abs_sub_comm]
    simp_rw [this]
    exact hφ_int
  have hI2 : ∫ x : ℝ, |φ (x + w) - φ x| < ε / 3 := by
    have hsupp : ∀ x : ℝ, x ∉ Set.Icc (-(M + 1)) (M + 1) → |φ (x + w) - φ x| = 0 := by
      intro x hx
      have hx_big : M + 1 < |x| := by
        by_contra hle
        push Not at hle
        exact hx (abs_le.mp hle)
      have hx1 : x ∉ tsupport φ := fun h => by
        have h1 := hR h
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at h1
        linarith [le_max_left R (0 : ℝ)]
      have hx2 : x + w ∉ tsupport φ := fun h => by
        have h1 := hR h
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at h1
        have htri_x : |x| ≤ |x + w| + |w| := by
          calc |x| = |(x + w) - w| := by ring_nf
            _ ≤ |x + w| + |w| := abs_sub _ _
        linarith [le_max_left R (0 : ℝ)]
      have h0a : φ x = 0 := image_eq_zero_of_notMem_tsupport hx1
      have h0b : φ (x + w) = 0 := image_eq_zero_of_notMem_tsupport hx2
      simp [h0a, h0b]
    have hind : (fun x : ℝ => |φ (x + w) - φ x|) =
        Set.indicator (Set.Icc (-(M + 1)) (M + 1)) (fun x => |φ (x + w) - φ x|) := by
      ext x
      by_cases hx : x ∈ Set.Icc (-(M + 1)) (M + 1)
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx, hsupp x hx]
    rw [hind, MeasureTheory.integral_indicator measurableSet_Icc]
    have hpt : ∀ x ∈ Set.Icc (-(M + 1)) (M + 1), |φ (x + w) - φ x| ≤ η := by
      intro x _
      have hd := hδ (a := x + w) (b := x) (by rw [Real.dist_eq, add_sub_cancel_left]; exact hwδ)
      rw [Real.dist_eq] at hd
      exact hd.le
    have hle : ∫ x in Set.Icc (-(M + 1)) (M + 1), |φ (x + w) - φ x| ≤
        ∫ _ in Set.Icc (-(M + 1)) (M + 1), η :=
      MeasureTheory.setIntegral_mono_on hi_2.integrableOn
        (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc hpt
    have hvol : ∫ _ in Set.Icc (-(M + 1)) (M + 1), η = ε / 4 := by
      have hM_le : -(M + 1) ≤ M + 1 := by simp only [M]; linarith [hR_pos]
      have hM_pos : 0 < 2 * (M + 1) := by simp only [M]; linarith [hR_pos]
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hM_le]
      have hlen : (M + 1) - -(M + 1) = 2 * (M + 1) := by ring
      rw [hlen]
      exact mul_div_cancel₀ (ε / 4) hM_pos.ne'
    linarith
  have hmono : ∫ x : ℝ, |f (x + w) - f x| ≤
      ∫ x : ℝ, (|f (x + w) - φ (x + w)| + |φ (x + w) - φ x| + |φ x - f x|) :=
    MeasureTheory.integral_mono hi_f ((hi_1.add hi_2).add hi_3) htri
  have hadd1 := MeasureTheory.integral_add (hi_1.add hi_2) hi_3
  have hadd2 := MeasureTheory.integral_add hi_1 hi_2
  simp only [Pi.add_apply] at hadd1 hadd2
  linarith

private lemma integrable_g_mul_g_zero_shift (n : ℕ) (w : ℝ) :
    Integrable (fun s : ℝ => g n (s + w) * g 0 s) volume := by
  have hdom : Integrable (fun s : ℝ => (g 0 (s + w) ^ 2 + g 0 s ^ 2) / 2) volume :=
    ((integrable_g_zero_sq.comp_add_right w).add integrable_g_zero_sq).div_const 2
  refine hdom.mono' ((((measurable_g n).comp (measurable_id.add measurable_const)).mul (measurable_g 0)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun s => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (g_zero_nonneg s)]
  have h1 := abs_g_le_g_zero n (s + w)
  nlinarith [sq_nonneg (g 0 (s + w) - g 0 s), g_zero_nonneg (s + w), g_zero_nonneg s]

private lemma integrable_g_mul_g_zero_anti_shift (n : ℕ) (w : ℝ) :
    Integrable (fun s : ℝ => g n (w - s) * g 0 s) volume := by
  have hdom : Integrable (fun s : ℝ => (g 0 (w - s) ^ 2 + g 0 s ^ 2) / 2) volume :=
    ((integrable_g_zero_sq.comp_sub_left w).add integrable_g_zero_sq).div_const 2
  refine hdom.mono' ((((measurable_g n).comp (measurable_const.sub measurable_id)).mul (measurable_g 0)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun s => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (g_zero_nonneg s)]
  have h1 := abs_g_le_g_zero n (w - s)
  nlinarith [sq_nonneg (g 0 (w - s) - g 0 s), g_zero_nonneg (w - s), g_zero_nonneg s]

private lemma abs_integral_g_shift_le (n : ℕ) (w : ℝ) :
    |∫ s : ℝ, g n (s + w) * g 0 s| ≤ ∫ s : ℝ, g 0 s ^ 2 := by
  calc |∫ s : ℝ, g n (s + w) * g 0 s|
      ≤ ∫ s : ℝ, |g n (s + w) * g 0 s| := MeasureTheory.abs_integral_le_integral_abs
    _ ≤ ∫ s : ℝ, (g 0 (s + w) ^ 2 + g 0 s ^ 2) / 2 := by
        refine MeasureTheory.integral_mono (integrable_g_mul_g_zero_shift n w).abs
          (((integrable_g_zero_sq.comp_add_right w).add integrable_g_zero_sq).div_const 2) fun s => ?_
        rw [abs_mul, abs_of_nonneg (g_zero_nonneg s)]
        have h1 := abs_g_le_g_zero n (s + w)
        nlinarith [sq_nonneg (g 0 (s + w) - g 0 s), g_zero_nonneg (s + w), g_zero_nonneg s]
    _ = ∫ s : ℝ, g 0 s ^ 2 := by
        rw [MeasureTheory.integral_div, MeasureTheory.integral_add
          (integrable_g_zero_sq.comp_add_right w) integrable_g_zero_sq,
          MeasureTheory.integral_add_right_eq_self (fun s => g 0 s ^ 2) w]
        ring

private lemma abs_integral_g_anti_shift_le (n : ℕ) (w : ℝ) :
    |∫ s : ℝ, g n (w - s) * g 0 s| ≤ ∫ s : ℝ, g 0 s ^ 2 := by
  calc |∫ s : ℝ, g n (w - s) * g 0 s|
      ≤ ∫ s : ℝ, |g n (w - s) * g 0 s| := MeasureTheory.abs_integral_le_integral_abs
    _ ≤ ∫ s : ℝ, (g 0 (w - s) ^ 2 + g 0 s ^ 2) / 2 := by
        refine MeasureTheory.integral_mono (integrable_g_mul_g_zero_anti_shift n w).abs
          (((integrable_g_zero_sq.comp_sub_left w).add integrable_g_zero_sq).div_const 2) fun s => ?_
        rw [abs_mul, abs_of_nonneg (g_zero_nonneg s)]
        have h1 := abs_g_le_g_zero n (w - s)
        nlinarith [sq_nonneg (g 0 (w - s) - g 0 s), g_zero_nonneg (w - s), g_zero_nonneg s]
    _ = ∫ s : ℝ, g 0 s ^ 2 := by
        rw [MeasureTheory.integral_div, MeasureTheory.integral_add
          (integrable_g_zero_sq.comp_sub_left w) integrable_g_zero_sq,
          MeasureTheory.integral_sub_left_eq_self (fun s => g 0 s ^ 2) volume w]
        ring

private lemma tendsto_integral_g_shift (n : ℕ) :
    Tendsto (fun w : ℝ => ∫ s : ℝ, g n (s + w) * g 0 s) (nhds 0)
      (nhds (∫ s : ℝ, g n s * g 0 s)) := by
  rw [Metric.tendsto_nhds_nhds]
  intro ε hε
  set L : ℝ := ∫ s : ℝ, g 0 s ^ 2
  have hL_nonneg : 0 ≤ L := MeasureTheory.integral_nonneg fun _ => sq_nonneg _
  -- Choose M large so that tail `∫_{g 0 > M} g 0^2` is small
  let tail : ℕ → ℝ → ℝ := fun k s => if (k : ℝ) < g 0 s then g 0 s ^ 2 else 0
  have htail_tendsto : Tendsto (fun k : ℕ => ∫ s : ℝ, tail k s) atTop (nhds 0) := by
    have h0 : (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) := by simp
    rw [h0]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun s => g 0 s ^ 2) ?_
      integrable_g_zero_sq ?_ ?_
    · intro k
      exact (Measurable.ite (measurableSet_lt measurable_const (measurable_g 0))
        ((measurable_g 0).pow_const 2) measurable_const).aestronglyMeasurable
    · intro k
      filter_upwards with s
      simp only [tail]
      split_ifs
      · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      · rw [norm_zero]; exact sq_nonneg _
    · filter_upwards with s
      refine tendsto_atTop_of_eventually_const (i₀ := Nat.floor (g 0 s) + 1) fun k hk => ?_
      have hle : g 0 s ≤ (k : ℝ) := by
        have h1 : g 0 s < (Nat.floor (g 0 s) : ℝ) + 1 := Nat.lt_floor_add_one (g 0 s)
        have h2 : ((Nat.floor (g 0 s) + 1 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
        push_cast at h2
        linarith
      simp [tail, not_lt.mpr hle]
  let c : ℝ := ε / (8 * (L + 1))
  have hc : 0 < c := by positivity
  have htail_ev := (Metric.tendsto_atTop.mp htail_tendsto) (c * (ε / 4)) (by positivity)
  rcases htail_ev with ⟨K, hK⟩
  have htail_bound : ∫ s : ℝ, tail K s < c * (ε / 4) := by
    have h1 := hK K le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (MeasureTheory.integral_nonneg fun s => by
      simp only [tail]; split_ifs <;> positivity)] at h1
    exact h1
  let M : ℝ := (K : ℝ) + 1
  have hM : 0 < M := by positivity
  have hL1 := Metric.tendsto_nhds_nhds.mp (tendsto_integral_abs_sub_comp_add (integrable_g n))
    (ε / (2 * M)) (by positivity)
  rcases hL1 with ⟨δ, hδ0, hδ⟩
  refine ⟨δ, hδ0, fun w hw => ?_⟩
  rw [Real.dist_eq]
  have hdiff : (∫ s : ℝ, g n (s + w) * g 0 s) - (∫ s : ℝ, g n s * g 0 s) =
      ∫ s : ℝ, (g n (s + w) - g n s) * g 0 s := by
    rw [← MeasureTheory.integral_sub (integrable_g_mul_g_zero_shift n w)
      (by simpa using integrable_g_mul_g_zero_shift n 0)]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun s => by ring)
  rw [hdiff]
  have hpt : ∀ s : ℝ, |(g n (s + w) - g n s) * g 0 s| ≤
      M * |g n (s + w) - g n s| + (c * (g 0 (s + w) ^ 2 + g 0 s ^ 2) + (1 / c) * tail K s) := by
    intro s
    rw [abs_mul, abs_of_nonneg (g_zero_nonneg s)]
    by_cases hbig : (K : ℝ) < g 0 s
    · have htail_eq : tail K s = g 0 s ^ 2 := by simp [tail, hbig]
      rw [htail_eq]
      have hgn1 := abs_g_le_g_zero n (s + w)
      have hgn2 := abs_g_le_g_zero n s
      have hsub_le : |g n (s + w) - g n s| ≤ g 0 (s + w) + g 0 s := by
        calc |g n (s + w) - g n s| ≤ |g n (s + w)| + |g n s| := abs_sub _ _
          _ ≤ g 0 (s + w) + g 0 s := add_le_add hgn1 hgn2
      have hprod_le : |g n (s + w) - g n s| * g 0 s ≤ (g 0 (s + w) + g 0 s) * g 0 s :=
        mul_le_mul_of_nonneg_right hsub_le (g_zero_nonneg s)
      have hcs : (g 0 (s + w) + g 0 s) * g 0 s ≤
          c * (g 0 (s + w) ^ 2 + g 0 s ^ 2) + (1 / c) * g 0 s ^ 2 := by
        have hsq1 : 0 ≤ (Real.sqrt c * g 0 (s + w) - g 0 s / (2 * Real.sqrt c)) ^ 2 := sq_nonneg _
        have hsq2 : 0 ≤ (Real.sqrt c * g 0 s - g 0 s / (2 * Real.sqrt c)) ^ 2 := sq_nonneg _
        have hsc : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
        have hsc_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
        have h1 : g 0 (s + w) * g 0 s ≤ c * g 0 (s + w) ^ 2 + (1 / (4 * c)) * g 0 s ^ 2 := by
          have heq : (Real.sqrt c * g 0 (s + w) - g 0 s / (2 * Real.sqrt c)) ^ 2 =
              c * g 0 (s + w) ^ 2 - g 0 (s + w) * g 0 s + (1 / (4 * c)) * g 0 s ^ 2 := by
            have h1' : (Real.sqrt c * g 0 (s + w) - g 0 s / (2 * Real.sqrt c)) ^ 2 =
                Real.sqrt c ^ 2 * g 0 (s + w) ^ 2 - g 0 (s + w) * g 0 s +
                  g 0 s ^ 2 / (4 * Real.sqrt c ^ 2) := by
              field_simp [hsc_pos.ne']; ring
            rw [h1', hsc]; ring
          linarith
        have h2 : g 0 s * g 0 s ≤ c * g 0 s ^ 2 + (1 / (4 * c)) * g 0 s ^ 2 := by
          have heq : (Real.sqrt c * g 0 s - g 0 s / (2 * Real.sqrt c)) ^ 2 =
              c * g 0 s ^ 2 - g 0 s * g 0 s + (1 / (4 * c)) * g 0 s ^ 2 := by
            have h1' : (Real.sqrt c * g 0 s - g 0 s / (2 * Real.sqrt c)) ^ 2 =
                Real.sqrt c ^ 2 * g 0 s ^ 2 - g 0 s * g 0 s +
                  g 0 s ^ 2 / (4 * Real.sqrt c ^ 2) := by
              field_simp [hsc_pos.ne']; ring
            rw [h1', hsc]; ring
          linarith
        have hhalf : (1 / (4 * c)) * g 0 s ^ 2 + (1 / (4 * c)) * g 0 s ^ 2 ≤ (1 / c) * g 0 s ^ 2 := by
          have : 1 / (4 * c) + 1 / (4 * c) ≤ 1 / c := by
            field_simp [hc.ne']; linarith
          nlinarith [sq_nonneg (g 0 s)]
        nlinarith
      have hm_nn : 0 ≤ M * |g n (s + w) - g n s| := by positivity
      linarith
    · have hleM : g 0 s ≤ M := by
        simp only [M]; linarith [not_lt.mp hbig]
      have h1 : |g n (s + w) - g n s| * g 0 s ≤ M * |g n (s + w) - g n s| := by
        nlinarith [abs_nonneg (g n (s + w) - g n s)]
      have htail_nn : 0 ≤ c * (g 0 (s + w) ^ 2 + g 0 s ^ 2) + (1 / c) * tail K s := by
        simp only [tail, hbig, ↓reduceIte]; positivity
      linarith
  have hi_tail : Integrable (tail K) volume := by
    refine integrable_g_zero_sq.mono' ?_ (Filter.Eventually.of_forall fun s => ?_)
    · exact (Measurable.ite (measurableSet_lt measurable_const (measurable_g 0))
        ((measurable_g 0).pow_const 2) measurable_const).aestronglyMeasurable
    · simp only [tail]
      split_ifs
      · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      · rw [norm_zero]; exact sq_nonneg _
  have hi_lhs : Integrable (fun s : ℝ => |(g n (s + w) - g n s) * g 0 s|) volume := by
    have h0 : Integrable (fun s : ℝ => g n s * g 0 s) volume := by
      simpa using integrable_g_mul_g_zero_shift n 0
    have hsub := (integrable_g_mul_g_zero_shift n w).sub h0
    exact (hsub.congr (Filter.Eventually.of_forall fun s => by simp only [Pi.sub_apply]; ring)).abs
  have hi_p1 : Integrable (fun s : ℝ => M * |g n (s + w) - g n s|) volume :=
    (((integrable_g n).comp_add_right w).sub (integrable_g n)).abs.const_mul M
  have hi_p2 : Integrable (fun s : ℝ => c * (g 0 (s + w) ^ 2 + g 0 s ^ 2)) volume :=
    ((integrable_g_zero_sq.comp_add_right w).add integrable_g_zero_sq).const_mul c
  have hi_p3 : Integrable (fun s : ℝ => (1 / c) * tail K s) volume := hi_tail.const_mul (1 / c)
  have hle_int : ∫ s : ℝ, |(g n (s + w) - g n s) * g 0 s| ≤
      ∫ s : ℝ, (M * |g n (s + w) - g n s| + (c * (g 0 (s + w) ^ 2 + g 0 s ^ 2) + (1 / c) * tail K s)) :=
    MeasureTheory.integral_mono hi_lhs (hi_p1.add (hi_p2.add hi_p3)) hpt
  have hadd1 := MeasureTheory.integral_add hi_p1 (hi_p2.add hi_p3)
  have hadd2 := MeasureTheory.integral_add hi_p2 hi_p3
  simp only [Pi.add_apply] at hadd1 hadd2
  rw [hadd1, hadd2,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_add (integrable_g_zero_sq.comp_add_right w) integrable_g_zero_sq,
    MeasureTheory.integral_add_right_eq_self (fun s => g 0 s ^ 2) w] at hle_int
  have h1 : M * ∫ s : ℝ, |g n (s + w) - g n s| < ε / 2 := by
    have hd := hδ hw
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (MeasureTheory.integral_nonneg fun _ => abs_nonneg _)] at hd
    have hmul := mul_lt_mul_of_pos_left hd hM
    have hsimp : M * (ε / (2 * M)) = ε / 2 := by field_simp [hM.ne']
    linarith
  have h2 : c * (L + L) ≤ ε / 4 := by
    simp only [c]
    have : ε / (8 * (L + 1)) * (L + L) = (ε / 4) * (L / (L + 1)) := by
      field_simp [show (L + 1 : ℝ) ≠ 0 by positivity]; ring
    rw [this]
    have hfrac : L / (L + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    nlinarith
  have h3 : (1 / c) * ∫ s : ℝ, tail K s < ε / 4 := by
    have := mul_lt_mul_of_pos_left htail_bound (show 0 < 1 / c by positivity)
    rwa [← mul_assoc, one_div_mul_cancel hc.ne', one_mul] at this
  have habs := MeasureTheory.abs_integral_le_integral_abs (μ := volume)
    (f := fun s : ℝ => (g n (s + w) - g n s) * g 0 s)
  linarith

private lemma tendsto_integral_g_anti_shift (n : ℕ) :
    Tendsto (fun w : ℝ => ∫ s : ℝ, g n (w - s) * g 0 s) (nhds 0) (nhds 0) := by
  have hbound : ∀ w : ℝ, |∫ s : ℝ, g n (w - s) * g 0 s| ≤
      ∫ s : ℝ, Set.indicator (Set.Ioo (0 : ℝ) (max w 0)) (fun s => g 0 s ^ 2) s := by
    intro w
    by_cases hw : w ≤ 0
    · have hzero : ∀ s : ℝ, g n (w - s) * g 0 s = 0 := by
        intro s
        by_cases hs : s ∈ Set.Ioo (0 : ℝ) 2
        · have hwn : w - s ∉ Set.Ioo (0 : ℝ) 2 := fun h => by linarith [h.1, hs.1]
          simp [g, hwn]
        · simp [g, hs]
      simp_rw [hzero]
      rw [MeasureTheory.integral_zero, abs_zero]
      exact MeasureTheory.integral_nonneg fun s => by
        by_cases h : s ∈ Set.Ioo (0 : ℝ) (max w 0)
        · simp [Set.indicator_of_mem h, sq_nonneg]
        · simp [Set.indicator_of_notMem h]
    · push Not at hw
      have hmax : max w 0 = w := max_eq_left hw.le
      rw [hmax]
      have hsupp : ∀ s : ℝ, s ∉ Set.Ioo (0 : ℝ) w → g n (w - s) * g 0 s = 0 := by
        intro s hs
        by_cases hs0 : s ≤ 0
        · have : s ∉ Set.Ioo (0 : ℝ) 2 := fun h => by linarith [h.1]
          simp [g, this]
        · push Not at hs0
          have hsw : w ≤ s := by
            by_contra hlt; push Not at hlt; exact hs ⟨hs0, hlt⟩
          have : w - s ∉ Set.Ioo (0 : ℝ) 2 := fun h => by linarith [h.1]
          simp [g, this]
      have hind : (fun s : ℝ => g n (w - s) * g 0 s) =
          Set.indicator (Set.Ioo (0 : ℝ) w) (fun s => g n (w - s) * g 0 s) := by
        ext s
        by_cases hs : s ∈ Set.Ioo (0 : ℝ) w
        · simp [Set.indicator_of_mem hs]
        · simp [Set.indicator_of_notMem hs, hsupp s hs]
      rw [hind, MeasureTheory.integral_indicator measurableSet_Ioo,
        MeasureTheory.integral_indicator measurableSet_Ioo]
      calc |∫ s in Set.Ioo (0 : ℝ) w, g n (w - s) * g 0 s|
          ≤ ∫ s in Set.Ioo (0 : ℝ) w, |g n (w - s) * g 0 s| :=
            MeasureTheory.abs_integral_le_integral_abs
        _ ≤ ∫ s in Set.Ioo (0 : ℝ) w, (g 0 (w - s) ^ 2 + g 0 s ^ 2) / 2 := by
            refine MeasureTheory.setIntegral_mono_on (integrable_g_mul_g_zero_anti_shift n w).abs.integrableOn
              (((integrable_g_zero_sq.comp_sub_left w).add integrable_g_zero_sq).div_const 2).integrableOn
              measurableSet_Ioo fun s _ => ?_
            rw [abs_mul, abs_of_nonneg (g_zero_nonneg s)]
            have h1 := abs_g_le_g_zero n (w - s)
            nlinarith [sq_nonneg (g 0 (w - s) - g 0 s), g_zero_nonneg (w - s), g_zero_nonneg s]
        _ = ∫ s in Set.Ioo (0 : ℝ) w, g 0 s ^ 2 := by
            rw [MeasureTheory.integral_div, MeasureTheory.integral_add
              (integrable_g_zero_sq.comp_sub_left w).integrableOn integrable_g_zero_sq.integrableOn]
            have hsym : ∫ s in Set.Ioo (0 : ℝ) w, g 0 (w - s) ^ 2 = ∫ s in Set.Ioo (0 : ℝ) w, g 0 s ^ 2 := by
              have himg : (fun s : ℝ => w - s) '' Set.Ioo (0 : ℝ) w = Set.Ioo 0 w := by
                ext x; constructor
                · rintro ⟨s, hs, rfl⟩; exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
                · intro hx; exact ⟨w - x, ⟨by linarith [hx.2], by linarith [hx.1]⟩, by ring⟩
              have hch := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
                (s := Set.Ioo (0 : ℝ) w) (f := fun s => w - s) (f' := fun _ => (-1 : ℝ))
                measurableSet_Ioo (fun s _ => ((hasDerivAt_const s w).sub (hasDerivAt_id s)).hasDerivWithinAt.congr_deriv (by ring))
                (fun x _ y _ h => by linarith) (fun s => g 0 s ^ 2)
              rw [himg] at hch
              symm; simpa using hch
            rw [hsym]; ring
  have htail : Tendsto (fun w : ℝ => ∫ s : ℝ, Set.indicator (Set.Ioo (0 : ℝ) (max w 0)) (fun s => g 0 s ^ 2) s)
      (nhds 0) (nhds 0) := by
    have htail' : Tendsto (fun w : ℝ => ∫ s : ℝ, Set.indicator (Set.Ioo (0 : ℝ) (max w 0)) (fun s => g 0 s ^ 2) s)
        (nhds 0) (nhds (∫ _ : ℝ, (0 : ℝ))) := by
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun s => g 0 s ^ 2) ?_ ?_
        integrable_g_zero_sq ?_
      · exact Filter.Eventually.of_forall fun w => ((aestronglyMeasurable_g 0).pow 2).indicator measurableSet_Ioo
      · exact Filter.Eventually.of_forall fun w => Filter.Eventually.of_forall fun s => by
          by_cases h : s ∈ Set.Ioo (0 : ℝ) (max w 0)
          · rw [Set.indicator_of_mem h, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          · rw [Set.indicator_of_notMem h, norm_zero]; exact sq_nonneg _
      · filter_upwards with s
        by_cases hs : 0 < s
        · refine tendsto_const_nhds.congr' ?_
          have hev : ∀ᶠ w in nhds (0 : ℝ), w < s := eventually_lt_nhds hs
          refine hev.mono fun w hw => ?_
          have hnot : s ∉ Set.Ioo (0 : ℝ) (max w 0) := fun h => by
            have := h.2
            rw [lt_max_iff] at this
            rcases this with h1 | h2 <;> linarith
          exact (Set.indicator_of_notMem hnot (fun s => g 0 s ^ 2)).symm
        · refine tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun w => ?_)
          have hnot : s ∉ Set.Ioo (0 : ℝ) (max w 0) := fun h => hs h.1
          exact (Set.indicator_of_notMem hnot (fun s => g 0 s ^ 2)).symm
    simpa only [MeasureTheory.integral_zero] using htail'
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun w => norm_nonneg _) (fun w => by simpa [Real.norm_eq_abs] using hbound w) htail

private lemma beta_eq_integral_g_mul_g_zero (n : ℕ) :
    OMA.S_mo_162821.beta n = (2 / Real.pi) * ∫ t in Set.Ioo (0 : ℝ) 2, g n t * g 0 t := by
  let δ : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hδ_pos : ∀ k : ℕ, 0 < δ k := fun k => by simp only [δ]; positivity
  have hδ_zero : Tendsto δ atTop (nhds 0) := by
    have h1 : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact tendsto_const_nhds.div_atTop h1
  have hsqrt_zero : Tendsto (fun k : ℕ => Real.sqrt (δ k)) atTop (nhds 0) := by
    rw [← Real.sqrt_zero]
    exact (Real.continuous_sqrt.tendsto 0).comp hδ_zero
  -- LHS converges to `beta n`
  have hlhs : Tendsto (fun k : ℕ =>
      ∫ r in Set.Ioi (0 : ℝ), Real.exp (-δ k * r ^ 2) * (J n r ^ 2 * J 0 r ^ 2))
      atTop (nhds (OMA.S_mo_162821.beta n)) := by
    show Tendsto _ atTop (nhds (∫ r in Set.Ioi (0 : ℝ), J n r ^ 2 * J 0 r ^ 2))
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun r => J n r ^ 2 * J 0 r ^ 2) ?_ (integrable_besselJ_sq_mul_sq n) ?_ ?_
    · intro k
      exact ((Continuous.aestronglyMeasurable (by fun_prop)).mul
        (((continuous_besselJ n).pow 2).mul ((continuous_besselJ 0).pow 2)).aestronglyMeasurable).restrict
    · intro k
      filter_upwards with r
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hexp1 : Real.exp (-δ k * r ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hδ_pos k, sq_nonneg r])
      exact mul_le_of_le_one_left (by positivity) hexp1
    · filter_upwards with r
      have harg : Tendsto (fun k : ℕ => -δ k * r ^ 2) atTop (nhds 0) := by
        simpa using (hδ_zero.neg).mul_const (r ^ 2)
      have hexp : Tendsto (fun k : ℕ => Real.exp (-δ k * r ^ 2)) atTop (nhds 1) := by
        rw [← Real.exp_zero]
        exact (Real.continuous_exp.tendsto 0).comp harg
      simpa using hexp.mul_const (J n r ^ 2 * J 0 r ^ 2)
  -- RHS `-` term converges to `(2 / π) * ∫ s, g n s * g 0 s`
  set L : ℝ := ∫ s : ℝ, g 0 s ^ 2
  have hL_nn : 0 ≤ L := MeasureTheory.integral_nonneg fun _ => sq_nonneg _
  have hgauss_int : Integrable (fun u : ℝ => (1 / Real.sqrt Real.pi) * Real.exp (-u ^ 2) * L) volume := by
    have h1 : Integrable (fun u : ℝ => Real.exp (-u ^ 2)) volume :=
      (integrable_exp_neg_mul_sq zero_lt_one).congr (Filter.Eventually.of_forall fun u => by simp)
    exact ((h1.const_mul (1 / Real.sqrt Real.pi)).mul_const L).congr
      (Filter.Eventually.of_forall fun u => by ring)
  have hgauss_val : ∫ u : ℝ, (1 / Real.sqrt Real.pi) * Real.exp (-u ^ 2) = 1 := by
    rw [MeasureTheory.integral_const_mul]
    have h1 : ∫ u : ℝ, Real.exp (-u ^ 2) = Real.sqrt Real.pi := by
      simpa using integral_gaussian (1 : ℝ)
    rw [h1]
    exact one_div_mul_cancel (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hrhs1 : Tendsto (fun k : ℕ =>
      (2 / Real.pi) * ∫ u : ℝ, (1 / Real.sqrt Real.pi) * Real.exp (-u ^ 2) *
        (∫ s : ℝ, g n (s + 2 * Real.sqrt (δ k) * u) * g 0 s))
      atTop (nhds ((2 / Real.pi) * ∫ s : ℝ, g n s * g 0 s)) := by
    refine Tendsto.const_mul (2 / Real.pi) ?_
    have htarget : (∫ s : ℝ, g n s * g 0 s) =
        ∫ u : ℝ, (1 / Real.sqrt Real.pi) * Real.exp (-u ^ 2) * (∫ s : ℝ, g n s * g 0 s) := by
      rw [MeasureTheory.integral_mul_const, hgauss_val, one_mul]
    rw [htarget]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun u => (1 / Real.sqrt Real.pi) * Real.exp (-u ^ 2) * L) ?_ hgauss_int ?_ ?_
    · intro k
      have hm_prod : Measurable (fun q : ℝ × ℝ => g n (q.1 + 2 * Real.sqrt (δ k) * q.2) * g 0 q.1) :=
        ((measurable_g n).comp (measurable_fst.add (measurable_const.mul measurable_snd))).mul
          ((measurable_g 0).comp measurable_fst)
      exact ((by fun_prop : Measurable fun u : ℝ => (1 / Real.sqrt Real.pi) * Real.exp (-u ^ 2)).mul
        (StronglyMeasurable.integral_prod_left hm_prod.stronglyMeasurable).measurable).aestronglyMeasurable
    · intro k
      filter_upwards with u
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left (abs_integral_g_shift_le n _) (by positivity)
    · filter_upwards with u
      have hw : Tendsto (fun k : ℕ => 2 * Real.sqrt (δ k) * u) atTop (nhds 0) := by
        simpa using (hsqrt_zero.const_mul 2).mul_const u
      exact ((tendsto_integral_g_shift n).comp hw).const_mul _
  have hrhs2 : Tendsto (fun k : ℕ =>
      (2 / Real.pi) * ∫ u : ℝ, (1 / Real.sqrt Real.pi) * Real.exp (-u ^ 2) *
        (∫ s : ℝ, g n (2 * Real.sqrt (δ k) * u - s) * g 0 s))
      atTop (nhds 0) := by
    have h0 : (0 : ℝ) = (2 / Real.pi) * ∫ _ : ℝ, (0 : ℝ) := by simp
    rw [h0]
    refine Tendsto.const_mul (2 / Real.pi) ?_
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun u => (1 / Real.sqrt Real.pi) * Real.exp (-u ^ 2) * L) ?_ hgauss_int ?_ ?_
    · intro k
      have hm_prod : Measurable (fun q : ℝ × ℝ => g n (2 * Real.sqrt (δ k) * q.2 - q.1) * g 0 q.1) :=
        ((measurable_g n).comp ((measurable_const.mul measurable_snd).sub measurable_fst)).mul
          ((measurable_g 0).comp measurable_fst)
      exact ((by fun_prop : Measurable fun u : ℝ => (1 / Real.sqrt Real.pi) * Real.exp (-u ^ 2)).mul
        (StronglyMeasurable.integral_prod_left hm_prod.stronglyMeasurable).measurable).aestronglyMeasurable
    · intro k
      filter_upwards with u
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left (abs_integral_g_anti_shift_le n _) (by positivity)
    · filter_upwards with u
      have hw : Tendsto (fun k : ℕ => 2 * Real.sqrt (δ k) * u) atTop (nhds 0) := by
        simpa using (hsqrt_zero.const_mul 2).mul_const u
      simpa using ((tendsto_integral_g_anti_shift n).comp hw).const_mul ((1 / Real.sqrt Real.pi) * Real.exp (-u ^ 2))
  have hrhs : Tendsto (fun k : ℕ =>
      ((2 / Real.pi) * ∫ u : ℝ, (1 / Real.sqrt Real.pi) * Real.exp (-u ^ 2) *
          (∫ s : ℝ, g n (s + 2 * Real.sqrt (δ k) * u) * g 0 s)) +
        ((2 / Real.pi) * ∫ u : ℝ, (1 / Real.sqrt Real.pi) * Real.exp (-u ^ 2) *
          (∫ s : ℝ, g n (2 * Real.sqrt (δ k) * u - s) * g 0 s)))
      atTop (nhds ((2 / Real.pi) * ∫ s : ℝ, g n s * g 0 s)) := by
    simpa only [add_zero] using hrhs1.add hrhs2
  have heq_fn : (fun k : ℕ => ∫ r in Set.Ioi (0 : ℝ), Real.exp (-δ k * r ^ 2) * (J n r ^ 2 * J 0 r ^ 2)) =
      (fun k : ℕ => ((2 / Real.pi) * ∫ u : ℝ, (1 / Real.sqrt Real.pi) * Real.exp (-u ^ 2) *
          (∫ s : ℝ, g n (s + 2 * Real.sqrt (δ k) * u) * g 0 s)) +
        ((2 / Real.pi) * ∫ u : ℝ, (1 / Real.sqrt Real.pi) * Real.exp (-u ^ 2) *
          (∫ s : ℝ, g n (2 * Real.sqrt (δ k) * u - s) * g 0 s))) := by
    ext k; exact integral_Ioi_exp_neg_mul_sq_besselJ_sq_mul_sq n (hδ_pos k)
  rw [heq_fn] at hlhs
  have hres := tendsto_nhds_unique hlhs hrhs
  rw [hres]
  congr 1
  rw [← MeasureTheory.integral_indicator measurableSet_Ioo]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  by_cases ht : t ∈ Set.Ioo (0 : ℝ) 2
  · rw [Set.indicator_of_mem ht]
  · rw [Set.indicator_of_notMem ht]; simp [g, ht]

/-! ### Section 6: Integral swap to `I_int n a`, positive power series, AM-GM strict convexity, and main theorem -/

private noncomputable def I_int (n : ℕ) (a : ℝ) : ℝ :=
  ∫ φ in (0 : ℝ)..(Real.pi / 2), Real.cos (2 * n * φ) / Real.sqrt (1 + a ^ 2 * Real.sin φ ^ 2)

private lemma integrable_g_div_sqrt_prod (n : ℕ) :
    Integrable (fun p : ℝ × ℝ =>
      g n p.1 / Real.sqrt ((1 + p.2 ^ 2) * (1 + (p.1 / 2) ^ 2 * p.2 ^ 2)))
      ((volume.restrict (Set.Ioo (0 : ℝ) 2)).prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
  have hm_den : Measurable (fun p : ℝ × ℝ =>
      Real.sqrt ((1 + p.2 ^ 2) * (1 + (p.1 / 2) ^ 2 * p.2 ^ 2))) :=
    Real.continuous_sqrt.measurable.comp (by fun_prop)
  have hint_ty0 : Integrable (fun p : ℝ × ℝ =>
      g 0 p.1 / Real.sqrt ((1 + p.2 ^ 2) * (1 + (p.1 / 2) ^ 2 * p.2 ^ 2)))
      ((volume.restrict (Set.Ioo (0 : ℝ) 2)).prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
    have hm : AEStronglyMeasurable (fun p : ℝ × ℝ =>
        g 0 p.1 / Real.sqrt ((1 + p.2 ^ 2) * (1 + (p.1 / 2) ^ 2 * p.2 ^ 2)))
        ((volume.restrict (Set.Ioo (0 : ℝ) 2)).prod (volume.restrict (Set.Ioi (0 : ℝ)))) :=
      (((measurable_g 0).comp measurable_fst).div hm_den).aestronglyMeasurable
    rw [MeasureTheory.integrable_prod_iff hm]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have h1 := (integrableOn_g_zero_y ht).const_mul (g 0 t)
      refine h1.congr (Filter.Eventually.of_forall fun y => by ring)
    · have hnorm : ∀ t ∈ Set.Ioo (0 : ℝ) 2,
          ∫ y in Set.Ioi (0 : ℝ), ‖g 0 t / Real.sqrt ((1 + y ^ 2) * (1 + (t / 2) ^ 2 * y ^ 2))‖ =
          Real.pi * g 0 t ^ 2 := by
        intro t ht
        have hpos : ∀ y : ℝ, ‖g 0 t / Real.sqrt ((1 + y ^ 2) * (1 + (t / 2) ^ 2 * y ^ 2))‖ =
            g 0 t * (1 / Real.sqrt ((1 + y ^ 2) * (1 + (t / 2) ^ 2 * y ^ 2))) := fun y => by
          rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (g_zero_nonneg t),
            abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
          ring
        simp_rw [hpos]
        rw [MeasureTheory.integral_const_mul]
        have hg := g_zero_eq_integral_Ioi ht
        have := congrArg (fun x => Real.pi * x) hg
        simp only [← mul_assoc, mul_one_div_cancel Real.pi_ne_zero, one_mul] at this
        rw [← this]; ring
      refine IntegrableOn.congr_fun ((integrable_g_zero_sq.integrableOn).const_mul Real.pi)
        (fun t ht => (hnorm t ht).symm) measurableSet_Ioo
  have hm : AEStronglyMeasurable (fun p : ℝ × ℝ =>
      g n p.1 / Real.sqrt ((1 + p.2 ^ 2) * (1 + (p.1 / 2) ^ 2 * p.2 ^ 2)))
      ((volume.restrict (Set.Ioo (0 : ℝ) 2)).prod (volume.restrict (Set.Ioi (0 : ℝ)))) :=
    (((measurable_g n).comp measurable_fst).div hm_den).aestronglyMeasurable
  refine hint_ty0.mono' hm (Filter.Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
  exact div_le_div_of_nonneg_right (abs_g_le_g_zero n p.1) (Real.sqrt_nonneg _)

private lemma integral_g_div_sqrt_eq_I_int (n : ℕ) {y : ℝ} (hy : y ∈ Set.Ioi (0 : ℝ)) :
    ∫ t in Set.Ioo (0 : ℝ) 2, g n t / Real.sqrt ((1 + y ^ 2) * (1 + (t / 2) ^ 2 * y ^ 2)) =
      (2 / Real.pi) * ((1 / Real.sqrt (1 + y ^ 2)) *
        ∫ u in Set.Ioo (0 : ℝ) (Real.pi / 2), I_int n (y * Real.cos u)) := by
  have hy0 : 0 < y := hy
  have hfac : ∀ t ∈ Set.Ioo (0 : ℝ) 2,
      g n t / Real.sqrt ((1 + y ^ 2) * (1 + (t / 2) ^ 2 * y ^ 2)) =
      (1 / Real.sqrt (1 + y ^ 2)) * (g n t / Real.sqrt (1 + (t / 2) ^ 2 * y ^ 2)) := by
    intro t _
    rw [Real.sqrt_mul (by positivity)]
    ring
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hfac, MeasureTheory.integral_const_mul]
  rw [← mul_assoc, mul_comm (2 / Real.pi), mul_assoc]
  congr 1
  let G : ℝ × ℝ → ℝ := fun p =>
    if p.2 < 2 * Real.sin p.1 then
      Real.cos (2 * n * p.1) /
        (Real.sqrt (4 * Real.sin p.1 ^ 2 - p.2 ^ 2) * Real.sqrt (1 + (p.2 / 2) ^ 2 * y ^ 2))
    else 0
  have hsub_gn : ∀ t ∈ Set.Ioo (0 : ℝ) 2,
      g n t / Real.sqrt (1 + (t / 2) ^ 2 * y ^ 2) =
      (2 / Real.pi) * ∫ φ in Set.Ioo (0 : ℝ) (Real.pi / 2), G (φ, t) := by
    intro t ht
    simp only [g, ht, ↓reduceIte]
    rw [mul_div_assoc, ← MeasureTheory.integral_div]
    congr 1
    have hsub : Set.Ioo (Real.arcsin (t / 2)) (Real.pi / 2) ⊆ Set.Ioo 0 (Real.pi / 2) :=
      Set.Ioo_subset_Ioo_left (Real.arcsin_pos.mpr (by linarith [ht.1])).le
    rw [setIntegral_subset_indicator measurableSet_Ioo hsub]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun φ hφ => ?_
    simp only [G]
    by_cases hlt : t < 2 * Real.sin φ
    · have hmem : φ ∈ Set.Ioo (Real.arcsin (t / 2)) (Real.pi / 2) :=
        ⟨(lt_two_sin_iff_arcsin_lt hφ ht).mp hlt, hφ.2⟩
      simp only [hlt, ↓reduceIte, Set.indicator_of_mem hmem]
      rw [div_div]
    · have hnmem : φ ∉ Set.Ioo (Real.arcsin (t / 2)) (Real.pi / 2) :=
        fun h => hlt ((lt_two_sin_iff_arcsin_lt hφ ht).mpr h.1)
      simp [hlt, Set.indicator_of_notMem hnmem]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hsub_gn, MeasureTheory.integral_const_mul]
  congr 1
  have hintG : Integrable G
      ((volume.restrict (Set.Ioo (0 : ℝ) (Real.pi / 2))).prod (volume.restrict (Set.Ioo (0 : ℝ) 2))) := by
    rw [Measure.prod_restrict]
    have hmeasG : Measurable G := by
      refine Measurable.ite ?_ ?_ measurable_const
      · exact measurableSet_lt measurable_snd (measurable_const.mul (Real.measurable_sin.comp measurable_fst))
      · exact (Real.measurable_cos.comp (measurable_const.mul measurable_fst)).div
          ((Real.continuous_sqrt.measurable.comp ((measurable_const.mul
            ((Real.measurable_sin.comp measurable_fst).pow_const 2)).sub (measurable_snd.pow_const 2))).mul
          (Real.continuous_sqrt.measurable.comp (measurable_const.add
            (((measurable_snd.div_const 2).pow_const 2).mul measurable_const))))
    refine integrableOn_kernel_Ioo.mono' hmeasG.aestronglyMeasurable ?_
    filter_upwards with p
    simp only [G]
    split_ifs with hlt
    · rw [Real.norm_eq_abs, abs_div,
        abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
      have hsq1 : (1 : ℝ) ≤ Real.sqrt (1 + (p.2 / 2) ^ 2 * y ^ 2) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith [mul_nonneg (sq_nonneg (p.2 / 2)) (sq_nonneg y)])
      calc |Real.cos (2 * n * p.1)| /
            (Real.sqrt (4 * Real.sin p.1 ^ 2 - p.2 ^ 2) * Real.sqrt (1 + (p.2 / 2) ^ 2 * y ^ 2))
          ≤ 1 / (Real.sqrt (4 * Real.sin p.1 ^ 2 - p.2 ^ 2) * 1) := by
            by_cases hz : Real.sqrt (4 * Real.sin p.1 ^ 2 - p.2 ^ 2) = 0
            · simp [hz]
            · have hp : 0 < Real.sqrt (4 * Real.sin p.1 ^ 2 - p.2 ^ 2) :=
                lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hz)
              exact div_le_div₀ zero_le_one (Real.abs_cos_le_one _) (by positivity)
                (mul_le_mul_of_nonneg_left hsq1 hp.le)
        _ = 1 / Real.sqrt (4 * Real.sin p.1 ^ 2 - p.2 ^ 2) := by rw [mul_one]
    · simp
  rw [← MeasureTheory.integral_integral_swap hintG]
  have hphi : ∀ φ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      ∫ t in Set.Ioo (0 : ℝ) 2, G (φ, t) =
      ∫ u in Set.Ioo (0 : ℝ) (Real.pi / 2),
        Real.cos (2 * n * φ) / Real.sqrt (1 + (y * Real.cos u) ^ 2 * Real.sin φ ^ 2) := by
    intro φ hφ
    have hsub : Set.Ioo (0 : ℝ) (2 * Real.sin φ) ⊆ Set.Ioo 0 2 :=
      Set.Ioo_subset_Ioo_right (by linarith [Real.sin_le_one φ])
    have hch := integral_Ioo_sin_cos_change hφ
      (fun t => Real.cos (2 * n * φ) / Real.sqrt (1 + (t / 2) ^ 2 * y ^ 2))
    have hrew_r : ∀ u : ℝ,
        Real.cos (2 * n * φ) / Real.sqrt (1 + (2 * Real.sin φ * Real.cos u / 2) ^ 2 * y ^ 2) =
        Real.cos (2 * n * φ) / Real.sqrt (1 + (y * Real.cos u) ^ 2 * Real.sin φ ^ 2) := by
      intro u; congr 2; ring
    simp_rw [hrew_r] at hch
    rw [← hch, setIntegral_subset_indicator measurableSet_Ioo hsub]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    simp only [G]
    by_cases hlt : t < 2 * Real.sin φ
    · simp only [hlt, ↓reduceIte,
        Set.indicator_of_mem (show t ∈ Set.Ioo (0 : ℝ) (2 * Real.sin φ) from ⟨ht.1, hlt⟩)]
      rw [div_div, mul_comm (Real.sqrt (1 + (t / 2) ^ 2 * y ^ 2))]
    · simp [hlt]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hphi]
  have hrew_int : ∫ φ in Set.Ioo (0 : ℝ) (Real.pi / 2), ∫ u in Set.Ioo (0 : ℝ) (Real.pi / 2),
        Real.cos (2 * n * φ) / Real.sqrt (1 + (y * Real.cos u) ^ 2 * Real.sin φ ^ 2) =
      ∫ φ in (0 : ℝ)..(Real.pi / 2), ∫ u in (0 : ℝ)..(Real.pi / 2),
        Real.cos (2 * n * φ) / Real.sqrt (1 + (y * Real.cos u) ^ 2 * Real.sin φ ^ 2) := by
    simp_rw [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ Real.pi / 2 by positivity),
      MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
  rw [hrew_int]
  have hcont2 : Continuous (Function.uncurry fun φ u : ℝ =>
      Real.cos (2 * n * φ) / Real.sqrt (1 + (y * Real.cos u) ^ 2 * Real.sin φ ^ 2)) := by
    refine Continuous.div (by fun_prop) (by fun_prop) (fun p => by positivity)
  rw [intervalIntegral_swap_continuous 0 (Real.pi / 2) 0 (Real.pi / 2)
    (by positivity) (by positivity) _ hcont2]
  rw [intervalIntegral.integral_of_le (by positivity),
    ← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
  rfl

private lemma beta_eq_double_integral_I_int (n : ℕ) :
    OMA.S_mo_162821.beta n = (4 / Real.pi ^ 3) *
      ∫ y in Set.Ioi (0 : ℝ), (1 / Real.sqrt (1 + y ^ 2)) *
        ∫ u in Set.Ioo (0 : ℝ) (Real.pi / 2), I_int n (y * Real.cos u) := by
  rw [beta_eq_integral_g_mul_g_zero]
  have hsub_g0 : ∀ t ∈ Set.Ioo (0 : ℝ) 2, g n t * g 0 t =
      (1 / Real.pi) * ∫ y in Set.Ioi (0 : ℝ),
        g n t / Real.sqrt ((1 + y ^ 2) * (1 + (t / 2) ^ 2 * y ^ 2)) := by
    intro t ht
    rw [g_zero_eq_integral_Ioi ht, ← mul_assoc, mul_comm (g n t), mul_assoc,
      ← MeasureTheory.integral_const_mul]
    congr 1
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun y _ => by ring
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hsub_g0, MeasureTheory.integral_const_mul]
  rw [MeasureTheory.integral_integral_swap (integrable_g_div_sqrt_prod n)]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun y hy => integral_g_div_sqrt_eq_I_int n hy),
    MeasureTheory.integral_const_mul]
  ring

private noncomputable def c_coeff (k : ℕ) : ℝ :=
  ((2 * k).factorial : ℝ) / ((4 : ℝ) ^ k * (k.factorial : ℝ) ^ 2)

private lemma c_coeff_zero : c_coeff 0 = 1 := by
  norm_num [c_coeff]

private lemma c_coeff_succ (k : ℕ) :
    c_coeff (k + 1) = c_coeff k * ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) := by
  simp only [c_coeff]
  have hfac2 : ((2 * (k + 1)).factorial : ℝ) =
      (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1) * ((2 * k).factorial : ℝ) := by
    have hnat : (2 * (k + 1)).factorial = (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := by
      have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [h1, Nat.factorial_succ, Nat.factorial_succ]
      ring
    exact_mod_cast hnat
  have hfac1 : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [hfac2, hfac1, pow_succ]
  have h4 : (4 : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have h2k2 : 2 * (k : ℝ) + 2 ≠ 0 := by positivity
  field_simp [h4, hkf, hk1, h2k2]
  ring

private lemma c_coeff_pos (k : ℕ) : 0 < c_coeff k := by
  simp only [c_coeff]
  have h1 : 0 < ((2 * k).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h2 : 0 < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  positivity

private lemma c_coeff_le_one (k : ℕ) : c_coeff k ≤ 1 := by
  induction k with
  | zero => rw [c_coeff_zero]
  | succ k ih =>
    rw [c_coeff_succ]
    have hfrac : (2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by linarith)
    nlinarith [c_coeff_pos k]

private lemma c_coeff_strict_log_convex {m : ℕ} (hm : 1 ≤ m) :
    c_coeff m ^ 2 < c_coeff (m - 1) * c_coeff (m + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  rw [c_coeff_succ (k + 1), c_coeff_succ k]
  have hcpos : 0 < c_coeff k := c_coeff_pos k
  have hlt : (2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2) < (2 * ((k + 1 : ℕ) : ℝ) + 1) / (2 * ((k + 1 : ℕ) : ℝ) + 2) := by
    push_cast
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hpos1 : 0 < (2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2) := by positivity
  have hfact : 0 < c_coeff k ^ 2 * ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) :=
    mul_pos (sq_pos_of_pos hcpos) hpos1
  calc (c_coeff k * ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2))) ^ 2
      = c_coeff k ^ 2 * ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) *
          ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) := by ring
    _ < c_coeff k ^ 2 * ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) *
          ((2 * ((k + 1 : ℕ) : ℝ) + 1) / (2 * ((k + 1 : ℕ) : ℝ) + 2)) :=
        mul_lt_mul_of_pos_left hlt hfact
    _ = c_coeff k * (c_coeff k * ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) *
          ((2 * ((k + 1 : ℕ) : ℝ) + 1) / (2 * ((k + 1 : ℕ) : ℝ) + 2))) := by ring

private noncomputable def F_series (z : ℂ) : ℂ :=
  ∑' k : ℕ, (c_coeff k : ℂ) * z ^ k

private lemma summable_F_series {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun k : ℕ => (c_coeff k : ℂ) * z ^ k) := by
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg z) hz) fun k => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (c_coeff_pos k), norm_pow]
  exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg z) k) (c_coeff_le_one k)

private lemma summable_nat_add_one_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun m : ℕ => ((m : ℝ) + 1) * r ^ m) := by
  by_cases hrz : r = 0
  · subst hrz
    refine summable_of_ne_finset_zero (s := {0}) fun m hm => ?_
    have hm0 : m ≠ 0 := by simpa using hm
    simp [zero_pow hm0]
  have hrp : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hrz)
  let q : ℝ := (r + 1) / 2
  have hqr : r < q := by simp only [q]; linarith
  have hq1 : q < 1 := by simp only [q]; linarith
  have hqp : 0 < q := by positivity
  let a : ℝ := Real.log (q / r)
  have ha_pos : 0 < a := Real.log_pos ((one_lt_div hrp).mpr hqr)
  have hdom : Summable (fun m : ℕ => (q / (r * a)) * q ^ m) :=
    (summable_geometric_of_lt_one hqp.le hq1).mul_left _
  refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) hdom
  have hexp : ((m : ℝ) + 1) * a ≤ Real.exp (((m : ℝ) + 1) * a) := by
    linarith [Real.add_one_le_exp (((m : ℝ) + 1) * a)]
  have hexp_eq : Real.exp (((m : ℝ) + 1) * a) = (q / r) ^ (m + 1) := by
    have h1 : (((m + 1 : ℕ) : ℝ) * a) = ((m : ℝ) + 1) * a := by push_cast; ring
    rw [← h1, Real.exp_nat_mul, Real.exp_log (div_pos hqp hrp)]
  rw [hexp_eq] at hexp
  have hm_le : ((m : ℝ) + 1) ≤ (q / r) ^ (m + 1) / a := (le_div_iff₀ ha_pos).mpr hexp
  have hrpow : (q / r) ^ (m + 1) / a * r ^ m = (q / (r * a)) * q ^ m := by
    rw [pow_succ, div_pow]
    field_simp [hrp.ne', ha_pos.ne', pow_ne_zero m hrp.ne']
  calc ((m : ℝ) + 1) * r ^ m ≤ ((q / r) ^ (m + 1) / a) * r ^ m :=
        mul_le_mul_of_nonneg_right hm_le (pow_nonneg hr0 m)
    _ = (q / (r * a)) * q ^ m := hrpow

private lemma one_sub_mul_F_series_sq {z : ℂ} (hz : ‖z‖ < 1) :
    (1 - z) * F_series z ^ 2 = 1 := by
  by_cases hz0 : z = 0
  · subst hz0
    have hF0 : F_series 0 = 1 := by
      simp only [F_series]
      rw [tsum_eq_single 0]
      · simp [c_coeff_zero]
      · intro k hk; simp [zero_pow hk]
    rw [hF0]; ring
  have hznorm : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  let R : ℝ := (1 + ‖z‖) / 2
  have hR_gt : ‖z‖ < R := by simp only [R]; linarith
  have hR_lt : R < 1 := by simp only [R]; linarith
  let T : ℝ := R / ‖z‖
  have hT_gt : 1 < T := (one_lt_div hznorm).mpr hR_gt
  let g_f : ℝ → ℂ := fun t => F_series ((t : ℂ) * z)
  have hderiv_gf : ∀ t ∈ Set.Ioo (-T) T,
      HasDerivAt g_f (∑' k : ℕ, ((k + 1 : ℕ) : ℂ) * (c_coeff (k + 1) : ℂ) * z * ((t : ℂ) * z) ^ k) t := by
    intro t ht
    let fn : ℕ → ℝ → ℂ := fun k x => (c_coeff k : ℂ) * ((x : ℂ) * z) ^ k
    let fn' : ℕ → ℝ → ℂ := fun k x =>
      match k with
      | 0 => 0
      | m + 1 => ((m + 1 : ℕ) : ℂ) * (c_coeff (m + 1) : ℂ) * z * ((x : ℂ) * z) ^ m
    let u : ℕ → ℝ := fun k =>
      match k with
      | 0 => 0
      | m + 1 => ((m + 1 : ℕ) : ℝ) * ‖z‖ * R ^ m
    have hu_sum : Summable u := by
      rw [← summable_nat_add_iff 1]
      have h1 : Summable (fun m : ℕ => ((m + 1 : ℕ) : ℝ) * R ^ m) :=
        (summable_nat_add_one_mul_pow (by positivity) hR_lt).congr fun m => by push_cast; ring
      exact (h1.mul_right ‖z‖).congr fun m => by simp only [u]; ring
    have hfd : ∀ k : ℕ, ∀ x ∈ Set.Ioo (-T) T, HasDerivAt (fn k) (fn' k x) x := by
      intro k x _
      cases k with
      | zero =>
        simp only [fn, fn', pow_zero, mul_one]
        exact hasDerivAt_const x _
      | succ m =>
        simp only [fn, fn']
        have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * z) z x := by
          simpa using Complex.ofRealCLM.hasDerivAt.mul_const z
        have h2 : HasDerivAt (fun s : ℝ => ((s : ℂ) * z) ^ (m + 1))
            (((m + 1 : ℕ) : ℂ) * ((x : ℂ) * z) ^ m * z) x :=
          h1.pow (m + 1)
        exact (h2.const_mul (c_coeff (m + 1) : ℂ)).congr_deriv (by ring)
    have hfb : ∀ k : ℕ, ∀ x ∈ Set.Ioo (-T) T, ‖fn' k x‖ ≤ u k := by
      intro k x hx
      cases k with
      | zero => simp [fn', u]
      | succ m =>
        simp only [fn', u]
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (c_coeff_pos _), norm_pow, norm_mul, Complex.norm_real,
          Real.norm_eq_abs]
        have hxR : |x| * ‖z‖ ≤ R := by
          have hxt : |x| < T := abs_lt.mpr hx
          have : |x| * ‖z‖ < T * ‖z‖ := mul_lt_mul_of_pos_right hxt hznorm
          simp only [T, div_mul_cancel₀ _ hznorm.ne'] at this
          exact this.le
        have hpow : (|x| * ‖z‖) ^ m ≤ R ^ m := pow_le_pow_left₀ (by positivity) hxR m
        have hc1 := c_coeff_le_one (m + 1)
        have hmul1 : ((m + 1 : ℕ) : ℝ) * c_coeff (m + 1) ≤ ((m + 1 : ℕ) : ℝ) :=
          mul_le_of_le_one_right (Nat.cast_nonneg _) hc1
        exact mul_le_mul (mul_le_mul_of_nonneg_right hmul1 (norm_nonneg z)) hpow
          (pow_nonneg (by positivity) m) (by positivity)
    have hsum0 : Summable (fun k => fn k 0) := by
      simpa [fn] using summable_F_series (by simp : ‖(0 : ℂ)‖ < 1)
    have hd := hasDerivAt_tsum_of_isPreconnected hu_sum isOpen_Ioo isPreconnected_Ioo hfd hfb
      (show (0 : ℝ) ∈ Set.Ioo (-T) T by constructor <;> linarith) hsum0 ht
    have hshift : (∑' k : ℕ, fn' k t) =
        ∑' k : ℕ, ((k + 1 : ℕ) : ℂ) * (c_coeff (k + 1) : ℂ) * z * ((t : ℂ) * z) ^ k := by
      have hs : Summable (fun k => fn' k t) := Summable.of_norm_bounded hu_sum (fun k => hfb k t ht)
      rw [hs.tsum_eq_zero_add]
      simp [fn']
    rw [hshift] at hd
    exact hd
  have hode : ∀ t ∈ Set.Ioo (-T) T,
      HasDerivAt (fun x : ℝ => (1 - (x : ℂ) * z) * g_f x ^ 2) 0 t := by
    intro t ht
    have hw_lt : ‖(t : ℂ) * z‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hxt : |t| < T := abs_lt.mpr ht
      have : |t| * ‖z‖ < T * ‖z‖ := mul_lt_mul_of_pos_right hxt hznorm
      simp only [T, div_mul_cancel₀ _ hznorm.ne'] at this
      linarith
    have hd1 : HasDerivAt (fun x : ℝ => 1 - (x : ℂ) * z) (-z) t := by
      have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) * z) z t := by
        simpa using Complex.ofRealCLM.hasDerivAt.mul_const z
      exact ((hasDerivAt_const t (1 : ℂ)).sub h1).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun x : ℝ => g_f x ^ 2)
        (2 * g_f t * ∑' k : ℕ, ((k + 1 : ℕ) : ℂ) * (c_coeff (k + 1) : ℂ) * z * ((t : ℂ) * z) ^ k) t :=
      ((hderiv_gf t ht).pow 2).congr_deriv (by ring)
    have hprod := hd1.mul hd2
    refine hprod.congr_deriv ?_
    set w : ℂ := (t : ℂ) * z
    have hser_eq : 2 * (1 - w) *
        (∑' k : ℕ, ((k + 1 : ℕ) : ℂ) * (c_coeff (k + 1) : ℂ) * w ^ k) = F_series w := by
      have hsumA : Summable (fun k : ℕ => (2 * ((k : ℂ) + 1)) * (c_coeff (k + 1) : ℂ) * w ^ k) := by
        have hr := summable_nat_add_one_mul_pow (norm_nonneg w) hw_lt
        refine Summable.of_norm_bounded (hr.mul_left 2) fun k => ?_
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (c_coeff_pos _), norm_pow]
        have h2k : ‖(2 * ((k : ℂ) + 1))‖ = 2 * ((k : ℝ) + 1) := by
          have : (2 * ((k : ℂ) + 1)) = (((2 * ((k : ℝ) + 1)) : ℝ) : ℂ) := by push_cast; ring
          rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        rw [h2k]
        have hc1 := c_coeff_le_one (k + 1)
        calc 2 * ((k : ℝ) + 1) * c_coeff (k + 1) * ‖w‖ ^ k
            ≤ 2 * ((k : ℝ) + 1) * 1 * ‖w‖ ^ k := by gcongr
          _ = 2 * (((k : ℝ) + 1) * ‖w‖ ^ k) := by ring
      have hsumB : Summable (fun k : ℕ => (2 * ((k : ℂ) + 1)) * (c_coeff (k + 1) : ℂ) * w ^ (k + 1)) := by
        refine (hsumA.mul_right w).congr fun k => by rw [pow_succ]; ring
      have hcoef : ∀ k : ℕ, (2 * ((k : ℂ) + 1)) * (c_coeff (k + 1) : ℂ) =
          (2 * (k : ℂ) + 1) * (c_coeff k : ℂ) := by
        intro k
        have hr : (2 * ((k : ℝ) + 1)) * c_coeff (k + 1) = (2 * (k : ℝ) + 1) * c_coeff k := by
          rw [c_coeff_succ]
          have h2k2 : 2 * (k : ℝ) + 2 ≠ 0 := by positivity
          field_simp [h2k2]
        exact_mod_cast hr
      have hLHS : 2 * (1 - w) * (∑' k : ℕ, ((k + 1 : ℕ) : ℂ) * (c_coeff (k + 1) : ℂ) * w ^ k) =
          (∑' k : ℕ, (2 * ((k : ℂ) + 1)) * (c_coeff (k + 1) : ℂ) * w ^ k) -
          (∑' k : ℕ, (2 * ((k : ℂ) + 1)) * (c_coeff (k + 1) : ℂ) * w ^ (k + 1)) := by
        have h1 : 2 * (1 - w) * (∑' k : ℕ, ((k + 1 : ℕ) : ℂ) * (c_coeff (k + 1) : ℂ) * w ^ k) =
            2 * (∑' k : ℕ, ((k + 1 : ℕ) : ℂ) * (c_coeff (k + 1) : ℂ) * w ^ k) -
            (2 * w) * (∑' k : ℕ, ((k + 1 : ℕ) : ℂ) * (c_coeff (k + 1) : ℂ) * w ^ k) := by ring
        rw [h1, ← tsum_mul_left, ← tsum_mul_left]
        congr 1
        · refine tsum_congr fun k => by push_cast; ring
        · refine tsum_congr fun k => by rw [pow_succ]; push_cast; ring
      rw [hLHS]
      rw [hsumA.tsum_eq_zero_add]
      have h0term : (2 * (((0 : ℕ) : ℂ) + 1)) * (c_coeff (0 + 1) : ℂ) * w ^ 0 = 1 := by
        rw [hcoef 0, c_coeff_zero]; simp
      have hsumA_succ : Summable (fun b : ℕ =>
          (2 * (((b + 1 : ℕ) : ℂ) + 1)) * (c_coeff (b + 1 + 1) : ℂ) * w ^ (b + 1)) :=
        hsumA.comp_injective Nat.succ_injective
      rw [h0term, add_sub_assoc, ← hsumA_succ.tsum_sub hsumB]
      have hdiff : ∀ k : ℕ,
          (2 * (((k + 1 : ℕ) : ℂ) + 1)) * (c_coeff (k + 1 + 1) : ℂ) * w ^ (k + 1) -
          (2 * ((k : ℂ) + 1)) * (c_coeff (k + 1) : ℂ) * w ^ (k + 1) =
          (c_coeff (k + 1) : ℂ) * w ^ (k + 1) := by
        intro k
        rw [hcoef (k + 1)]
        push_cast; ring
      simp_rw [hdiff]
      rw [F_series, (summable_F_series hw_lt).tsum_eq_zero_add]
      simp [c_coeff_zero]
    have hpull_z : (∑' k : ℕ, ((k + 1 : ℕ) : ℂ) * (c_coeff (k + 1) : ℂ) * z * w ^ k) =
        z * (∑' k : ℕ, ((k + 1 : ℕ) : ℂ) * (c_coeff (k + 1) : ℂ) * w ^ k) := by
      rw [← tsum_mul_left]
      exact tsum_congr fun k => by ring
    rw [hpull_z]
    have hgf_eq : g_f t = F_series w := rfl
    rw [hgf_eq]
    linear_combination z * F_series w * hser_eq
  have hconst := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (fun t ht => hode t (by
      rw [Set.uIcc_of_le zero_le_one] at ht
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩))
    intervalIntegrable_const
  simp only [intervalIntegral.integral_zero, Complex.ofReal_one, one_mul, Complex.ofReal_zero,
    zero_mul, sub_zero, g_f] at hconst
  have hF0 : F_series 0 = 1 := by
    simp only [F_series]
    rw [tsum_eq_single 0]
    · simp [c_coeff_zero]
    · intro k hk; simp [zero_pow hk]
  rw [hF0] at hconst
  linear_combination -hconst

private lemma I_int_eq_tsum (n : ℕ) {a : ℝ} (ha : 0 < a) :
    let s := Real.sqrt (1 + a ^ 2)
    let ρ := (s - 1) / (s + 1)
    I_int n a = (Real.pi / (s + 1)) * ∑' k : ℕ, c_coeff k * c_coeff (k + n) * ρ ^ (2 * k + n) := by
  intro s ρ
  have hs1 : 1 < s := by
    calc (1 : ℝ) = Real.sqrt 1 := by norm_num
      _ < Real.sqrt (1 + a ^ 2) := Real.sqrt_lt_sqrt zero_le_one (by nlinarith)
  have hρ0 : 0 < ρ := div_pos (by linarith) (by linarith)
  have hρ1 : ρ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  -- Step 1: rewrite `I_int n a` over `0..2π`
  have hI_2pi : I_int n a = (1 / 4) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      Real.cos (n * θ) / Real.sqrt (1 + a ^ 2 * Real.sin (θ / 2) ^ 2) := by
    simp only [I_int]
    have hsub2 := intervalIntegral.integral_comp_mul_left
      (fun θ : ℝ => Real.cos (n * θ) / Real.sqrt (1 + a ^ 2 * Real.sin (θ / 2) ^ 2))
      (show (2 : ℝ) ≠ 0 by norm_num) (a := 0) (b := Real.pi / 2)
    simp only [mul_zero, smul_eq_mul] at hsub2
    have hpi : ∫ θ in (0 : ℝ)..Real.pi,
        Real.cos (n * θ) / Real.sqrt (1 + a ^ 2 * Real.sin (θ / 2) ^ 2) =
        2 * ∫ φ in (0 : ℝ)..(Real.pi / 2),
          Real.cos (2 * n * φ) / Real.sqrt (1 + a ^ 2 * Real.sin φ ^ 2) := by
      have h1 := congrArg (fun x => 2 * x) hsub2
      simp only [← mul_assoc, mul_inv_cancel₀ (show (2 : ℝ) ≠ 0 by norm_num), one_mul] at h1
      have h2pi2 : 2 * (Real.pi / 2) = Real.pi := by ring
      rw [h2pi2] at h1
      rw [← h1]
      congr 1
      refine intervalIntegral.integral_congr fun φ _ => ?_
      have h1' : (n : ℝ) * 2 * φ = 2 * (n : ℝ) * φ := by ring
      have h2' : 2 * φ / 2 = φ := by ring
      rw [h1', h2']
    have hcont : Continuous (fun θ : ℝ =>
        Real.cos (n * θ) / Real.sqrt (1 + a ^ 2 * Real.sin (θ / 2) ^ 2)) :=
      Continuous.div (by fun_prop) (by fun_prop) (fun θ => by positivity)
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := Real.pi)
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
    have hsym : ∫ θ in Real.pi..(2 * Real.pi),
        Real.cos (n * θ) / Real.sqrt (1 + a ^ 2 * Real.sin (θ / 2) ^ 2) =
        ∫ θ in (0 : ℝ)..Real.pi,
        Real.cos (n * θ) / Real.sqrt (1 + a ^ 2 * Real.sin (θ / 2) ^ 2) := by
      have hsub := intervalIntegral.integral_comp_sub_left
        (fun θ : ℝ => Real.cos (n * θ) / Real.sqrt (1 + a ^ 2 * Real.sin (θ / 2) ^ 2))
        (2 * Real.pi) (a := 0) (b := Real.pi)
      have ha' : 2 * Real.pi - Real.pi = Real.pi := by ring
      have hb' : 2 * Real.pi - 0 = 2 * Real.pi := by ring
      rw [ha', hb'] at hsub
      rw [← hsub]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      have hcos : Real.cos ((n : ℝ) * (2 * Real.pi - θ)) = Real.cos ((n : ℝ) * θ) := by
        have : (n : ℝ) * (2 * Real.pi - θ) = -((n : ℝ) * θ) + (n : ℕ) * (2 * Real.pi) := by ring
        rw [this, Real.cos_add_nat_mul_two_pi, Real.cos_neg]
      have hsin : Real.sin ((2 * Real.pi - θ) / 2) = Real.sin (θ / 2) := by
        have : (2 * Real.pi - θ) / 2 = Real.pi - θ / 2 := by ring
        rw [this, Real.sin_pi_sub]
      rw [hcos, hsin]
    rw [hsym, hpi]; ring
  -- Step 2: pointwise identity `1 / √(1 + a² sin²(θ/2)) = (2/(s+1)) * ‖F_series (ρ e^{iθ})‖²`
  have hpt : ∀ θ : ℝ, 1 / Real.sqrt (1 + a ^ 2 * Real.sin (θ / 2) ^ 2) =
      (2 / (s + 1)) * (F_series ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
        starRingEnd ℂ (F_series ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))).re := by
    intro θ
    set z : ℂ := (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
    have hz_norm : ‖z‖ = ρ := by
      simp only [z]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ0]
      have : Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I := by ring
      rw [this, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hz_lt : ‖z‖ < 1 := by rw [hz_norm]; exact hρ1
    have hode := congrArg (fun w : ℂ => ‖w‖) (one_sub_mul_F_series_sq hz_lt)
    rw [norm_mul, norm_pow, norm_one] at hode
    have h1mz : ‖1 - z‖ = (2 / (s + 1)) * Real.sqrt (1 + a ^ 2 * Real.sin (θ / 2) ^ 2) := by
      have hsq_eq : ‖1 - z‖ ^ 2 = ((2 / (s + 1)) * Real.sqrt (1 + a ^ 2 * Real.sin (θ / 2) ^ 2)) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        have hre_z : z.re = ρ * Real.cos θ := by
          simp only [z]
          have : Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I := by ring
          rw [this, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
        have him_z : z.im = ρ * Real.sin θ := by
          simp only [z]
          have : Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I := by ring
          rw [this, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
        simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, hre_z, him_z]
        have hcos_half : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
          have := Real.cos_two_mul (θ / 2)
          have h2 : 2 * (θ / 2) = θ := by ring
          rw [h2] at this
          nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]
        have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
        have hs2 : s ^ 2 = 1 + a ^ 2 := Real.sq_sqrt (by positivity)
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        have hρ_id1 : (1 - ρ) ^ 2 = 4 / (s + 1) ^ 2 := by
          simp only [ρ]; field_simp [show s + 1 ≠ 0 by linarith]; ring
        have hρ_id2 : 4 * ρ = 4 * a ^ 2 / (s + 1) ^ 2 := by
          simp only [ρ]; field_simp [show s + 1 ≠ 0 by linarith]; nlinarith [hs2]
        calc (1 - ρ * Real.cos θ) * (1 - ρ * Real.cos θ) + (0 - ρ * Real.sin θ) * (0 - ρ * Real.sin θ)
            = 1 - 2 * ρ * Real.cos θ + ρ ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
          _ = (1 - ρ) ^ 2 + 4 * ρ * Real.sin (θ / 2) ^ 2 := by rw [hsc, hcos_half]; ring
          _ = 4 / (s + 1) ^ 2 + 4 * a ^ 2 / (s + 1) ^ 2 * Real.sin (θ / 2) ^ 2 := by rw [hρ_id1, hρ_id2]
          _ = (2 / (s + 1)) ^ 2 * (1 + a ^ 2 * Real.sin (θ / 2) ^ 2) := by rw [div_pow]; ring
      have h1 : 0 ≤ ‖1 - z‖ := norm_nonneg _
      have h2 : 0 ≤ (2 / (s + 1)) * Real.sqrt (1 + a ^ 2 * Real.sin (θ / 2) ^ 2) := by positivity
      nlinarith
    have hmul_conj : (F_series z * starRingEnd ℂ (F_series z)).re = ‖F_series z‖ ^ 2 := by
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hmul_conj]
    rw [h1mz] at hode
    have hs_pos : 0 < s + 1 := by linarith
    have hsq_pos : 0 < Real.sqrt (1 + a ^ 2 * Real.sin (θ / 2) ^ 2) := by positivity
    rw [div_eq_iff hsq_pos.ne']
    linarith
  -- Step 3: term-by-term integration of `e^{i n θ} * F(ρ e^{i θ}) * conj(F(ρ e^{i θ}))`
  have hF_bound : ∀ θ : ℝ, ‖F_series ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ≤ (1 - ρ)⁻¹ := by
    intro θ
    set z : ℂ := (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
    have hz_norm : ‖z‖ = ρ := by
      simp only [z]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ0]
      have : Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I := by ring
      rw [this, Complex.norm_exp_ofReal_mul_I, mul_one]
    calc ‖F_series z‖ ≤ ∑' k : ℕ, ‖(c_coeff k : ℂ) * z ^ k‖ :=
          norm_tsum_le_tsum_norm (summable_F_series (by rw [hz_norm]; exact hρ1)).norm
      _ ≤ ∑' k : ℕ, ρ ^ k := by
          refine Summable.tsum_le_tsum (fun k => ?_)
            (summable_F_series (by rw [hz_norm]; exact hρ1)).norm
            (summable_geometric_of_lt_one hρ0.le hρ1)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (c_coeff_pos k), norm_pow, hz_norm]
          exact mul_le_of_le_one_left (pow_nonneg hρ0.le k) (c_coeff_le_one k)
      _ = (1 - ρ)⁻¹ := tsum_geometric_of_lt_one hρ0.le hρ1
  have hF_cont : Continuous (fun θ : ℝ => F_series ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) := by
    refine continuous_tsum (fun k => by fun_prop) (summable_geometric_of_lt_one hρ0.le hρ1) fun k θ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (c_coeff_pos k), norm_pow,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ0]
    have : Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I := by ring
    rw [this, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact mul_le_of_le_one_left (pow_nonneg hρ0.le k) (c_coeff_le_one k)
  have hcompl_int :
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) *
        F_series ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
        starRingEnd ℂ (F_series ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) =
      (2 * Real.pi : ℂ) * ∑' k : ℕ, ((c_coeff k * c_coeff (k + n) * ρ ^ (2 * k + n) : ℝ) : ℂ) := by
    -- Swap outer sum over `k`
    let term_k : ℕ → ℝ → ℂ := fun k θ =>
      Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) *
        ((c_coeff k : ℂ) * ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ k) *
        starRingEnd ℂ (F_series ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))
    have hsum_k : HasSum (fun k => ∫ θ in (0 : ℝ)..(2 * Real.pi), term_k k θ)
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) *
          F_series ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
          starRingEnd ℂ (F_series ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))) := by
      refine intervalIntegral.hasSum_integral_of_dominated_convergence
        (fun k _ => ρ ^ k * (1 - ρ)⁻¹) ?_ ?_ ?_ intervalIntegrable_const ?_
      · intro k
        have hc : Continuous (term_k k) :=
          ((by fun_prop : Continuous fun θ : ℝ => Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ))).mul
            (by fun_prop)).mul (Complex.continuous_conj.comp hF_cont)
        exact (hc.intervalIntegrable _ _).aestronglyMeasurable
      · intro k
        filter_upwards with θ _
        simp only [term_k]
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (c_coeff_pos k), norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hρ0, RCLike.norm_conj]
        have he1 : ‖Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ))‖ = 1 := by
          have : Complex.I * (n : ℂ) * (θ : ℂ) = (((n : ℝ) * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I]
        have he2 : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
          have : Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I := by ring
          rw [this, Complex.norm_exp_ofReal_mul_I]
        rw [he1, he2, one_mul, mul_one]
        have h1 : c_coeff k * ρ ^ k ≤ ρ ^ k := mul_le_of_le_one_left (pow_nonneg hρ0.le k) (c_coeff_le_one k)
        exact mul_le_mul h1 (hF_bound θ) (norm_nonneg _) (pow_nonneg hρ0.le k)
      · filter_upwards with _ _
        exact (summable_geometric_of_lt_one hρ0.le hρ1).mul_right _
      · filter_upwards with θ _
        have hz_lt : ‖(ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ < 1 := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ0]
          have : Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I := by ring
          rw [this, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hρ1
        have hs := (summable_F_series hz_lt).hasSum
        have hs1 := (hs.mul_left (Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)))).mul_right
          (starRingEnd ℂ (F_series ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))))
        simpa [term_k, F_series] using hs1
    -- For each `k`, evaluate `∫ term_k k θ` by swapping inner sum over `j`
    have hterm_k : ∀ k : ℕ, ∫ θ in (0 : ℝ)..(2 * Real.pi), term_k k θ =
        (2 * Real.pi : ℂ) * ((c_coeff k * c_coeff (k + n) * ρ ^ (2 * k + n) : ℝ) : ℂ) := by
      intro k
      let term_j : ℕ → ℝ → ℂ := fun j θ =>
        ((c_coeff k * c_coeff j * ρ ^ (k + j) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (((n : ℤ) + (k : ℤ) - (j : ℤ) : ℤ) : ℂ) * (θ : ℂ))
      have hsum_j : HasSum (fun j => ∫ θ in (0 : ℝ)..(2 * Real.pi), term_j j θ)
          (∫ θ in (0 : ℝ)..(2 * Real.pi), term_k k θ) := by
        refine intervalIntegral.hasSum_integral_of_dominated_convergence
          (fun j _ => ρ ^ j) ?_ ?_ ?_ intervalIntegrable_const ?_
        · intro j
          exact (Continuous.intervalIntegrable (by fun_prop) _ _).aestronglyMeasurable
        · intro j
          filter_upwards with θ _
          simp only [term_j]
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by
            exact mul_pos (mul_pos (c_coeff_pos k) (c_coeff_pos j)) (pow_pos hρ0 _))]
          have he : ‖Complex.exp (Complex.I * (((n : ℤ) + (k : ℤ) - (j : ℤ) : ℤ) : ℂ) * (θ : ℂ))‖ = 1 := by
            have : Complex.I * (((n : ℤ) + (k : ℤ) - (j : ℤ) : ℤ) : ℂ) * (θ : ℂ) =
                (((((n : ℤ) + (k : ℤ) - (j : ℤ) : ℤ) : ℝ) * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
            rw [this, Complex.norm_exp_ofReal_mul_I]
          rw [he, mul_one, pow_add]
          have h1 : c_coeff k * c_coeff j ≤ 1 := by
            nlinarith [c_coeff_le_one k, c_coeff_le_one j, c_coeff_pos k, c_coeff_pos j]
          have h2 : ρ ^ k ≤ 1 := pow_le_one₀ hρ0.le hρ1.le
          have h3 : c_coeff k * c_coeff j * ρ ^ k ≤ 1 := by nlinarith [pow_nonneg hρ0.le k]
          nlinarith [pow_nonneg hρ0.le j]
        · filter_upwards with _ _
          exact summable_geometric_of_lt_one hρ0.le hρ1
        · filter_upwards with θ _
          have hz_lt : ‖(ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ < 1 := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ0]
            have : Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I := by ring
            rw [this, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hρ1
          have hs_conj : HasSum (fun j : ℕ => starRingEnd ℂ ((c_coeff j : ℂ) *
              ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ j))
              (starRingEnd ℂ (F_series ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))) :=
            (summable_F_series hz_lt).hasSum.map (starRingEnd ℂ) Complex.continuous_conj
          have hmul := hs_conj.mul_left (Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) *
            ((c_coeff k : ℂ) * ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ k))
          refine hmul.congr_fun fun j => ?_
          simp only [term_j]
          rw [map_mul, Complex.conj_ofReal, map_pow, map_mul, Complex.conj_ofReal,
            ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
            mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
          have hrearr : Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) *
              ((c_coeff k : ℂ) * ((ρ : ℂ) ^ k * Complex.exp ((k : ℂ) * (Complex.I * (θ : ℂ))))) *
              ((c_coeff j : ℂ) * ((ρ : ℂ) ^ j * Complex.exp ((j : ℂ) * (-Complex.I * (θ : ℂ))))) =
              ((c_coeff k * c_coeff j * ρ ^ (k + j) : ℝ) : ℂ) *
              (Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) *
                Complex.exp ((k : ℂ) * (Complex.I * (θ : ℂ))) *
                Complex.exp ((j : ℂ) * (-Complex.I * (θ : ℂ)))) := by
            push_cast [pow_add]; ring
          rw [hrearr, ← Complex.exp_add, ← Complex.exp_add]
          congr 2; push_cast; ring
      rw [← hsum_j.tsum_eq]
      have hj_eval : ∀ j : ℕ, ∫ θ in (0 : ℝ)..(2 * Real.pi), term_j j θ =
          if j = k + n then (2 * Real.pi : ℂ) * ((c_coeff k * c_coeff (k + n) * ρ ^ (2 * k + n) : ℝ) : ℂ)
          else 0 := by
        intro j
        simp only [term_j]
        rw [intervalIntegral.integral_const_mul, integral_cexp_int_mul]
        by_cases hjk : j = k + n
        · subst hjk
          have hz : (n : ℤ) + (k : ℤ) - ((k + n : ℕ) : ℤ) = 0 := by push_cast; ring
          rw [if_pos hz, if_pos rfl]
          have hpow : k + (k + n) = 2 * k + n := by omega
          rw [hpow]; ring
        · have hnz : (n : ℤ) + (k : ℤ) - (j : ℤ) ≠ 0 := by omega
          rw [if_neg hnz, if_neg hjk, mul_zero]
      simp_rw [hj_eval]
      rw [tsum_eq_single (k + n)]
      · simp
      · intro j hj; simp [hj]
    rw [← hsum_k.tsum_eq]
    simp_rw [hterm_k]
    rw [tsum_mul_left]
  -- Step 4: combine Steps 1–3 by taking `.re`
  rw [hI_2pi]
  have hre_pt : ∀ θ : ℝ,
      Real.cos (n * θ) / Real.sqrt (1 + a ^ 2 * Real.sin (θ / 2) ^ 2) =
      (2 / (s + 1)) * (Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) *
        F_series ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
        starRingEnd ℂ (F_series ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))).re := by
    intro θ
    rw [div_eq_mul_one_div, hpt θ]
    have hmul_c : (F_series ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
        starRingEnd ℂ (F_series ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))) =
        (((F_series ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
          starRingEnd ℂ (F_series ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))).re : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.ofReal_re]
    rw [mul_assoc, hmul_c, Complex.re_mul_ofReal, Complex.ofReal_re]
    have hexp_re : (Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ))).re = Real.cos (n * θ) := by
      have : Complex.I * (n : ℂ) * (θ : ℂ) = (((n : ℝ) * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.exp_ofReal_mul_I_re]
    rw [hexp_re]; ring
  simp_rw [hre_pt]
  rw [intervalIntegral.integral_const_mul]
  have hcont_c : Continuous (fun θ : ℝ =>
      Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) *
      F_series ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
      starRingEnd ℂ (F_series ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))) :=
    ((by fun_prop : Continuous fun θ : ℝ => Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ))).mul hF_cont).mul
      (Complex.continuous_conj.comp hF_cont)
  have hre_int : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) *
        F_series ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
        starRingEnd ℂ (F_series ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))).re =
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) *
        F_series ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
        starRingEnd ℂ (F_series ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))).re := by
    rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm (hcont_c.intervalIntegrable _ _)]
    rfl
  rw [hre_int, hcompl_int]
  have hre_sum : ((2 * Real.pi : ℂ) *
      ∑' k : ℕ, ((c_coeff k * c_coeff (k + n) * ρ ^ (2 * k + n) : ℝ) : ℂ)).re =
      (2 * Real.pi) * ∑' k : ℕ, c_coeff k * c_coeff (k + n) * ρ ^ (2 * k + n) := by
    rw [← Complex.ofReal_tsum]
    have h2p : (2 * Real.pi : ℂ) = (((2 * Real.pi : ℝ) : ℂ)) := by push_cast; rfl
    rw [h2p, Complex.re_ofReal_mul, Complex.ofReal_re]
  rw [hre_sum]
  ring

private lemma summable_I_int_terms (n : ℕ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Summable (fun k : ℕ => c_coeff k * c_coeff (k + n) * ρ ^ (2 * k + n)) := by
  have hgeom : Summable (fun k : ℕ => ρ ^ k) := summable_geometric_of_lt_one hρ0 hρ1
  refine Summable.of_nonneg_of_le (fun k => by
    exact mul_nonneg (mul_nonneg (c_coeff_pos k).le (c_coeff_pos _).le) (pow_nonneg hρ0 _))
    (fun k => ?_) hgeom
  have h1 : c_coeff k * c_coeff (k + n) ≤ 1 := by
    nlinarith [c_coeff_le_one k, c_coeff_le_one (k + n), c_coeff_pos k, c_coeff_pos (k + n)]
  have h2 : ρ ^ (2 * k + n) ≤ ρ ^ k := pow_le_pow_of_le_one hρ0 hρ1.le (by omega)
  nlinarith [pow_nonneg hρ0 (2 * k + n)]

private lemma I_int_strict_convex {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : 0 < a) :
    0 < I_int (n - 1) a + I_int (n + 1) a - 2 * I_int n a := by
  set s : ℝ := Real.sqrt (1 + a ^ 2)
  set ρ : ℝ := (s - 1) / (s + 1)
  have hs1 : 1 < s := by
    calc (1 : ℝ) = Real.sqrt 1 := by norm_num
      _ < Real.sqrt (1 + a ^ 2) := Real.sqrt_lt_sqrt zero_le_one (by nlinarith)
  have hρ0 : 0 < ρ := div_pos (by linarith) (by linarith)
  have hρ1 : ρ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  rw [I_int_eq_tsum (n - 1) ha, I_int_eq_tsum (n + 1) ha, I_int_eq_tsum n ha]
  have hs_m := summable_I_int_terms (n - 1) hρ0.le hρ1
  have hs_p := summable_I_int_terms (n + 1) hρ0.le hρ1
  have hs_0 := summable_I_int_terms n hρ0.le hρ1
  have hcomb : (Real.pi / (s + 1)) * (∑' k : ℕ, c_coeff k * c_coeff (k + (n - 1)) * ρ ^ (2 * k + (n - 1))) +
      (Real.pi / (s + 1)) * (∑' k : ℕ, c_coeff k * c_coeff (k + (n + 1)) * ρ ^ (2 * k + (n + 1))) -
      2 * ((Real.pi / (s + 1)) * (∑' k : ℕ, c_coeff k * c_coeff (k + n) * ρ ^ (2 * k + n))) =
      (Real.pi / (s + 1)) * ∑' k : ℕ,
        (c_coeff k * c_coeff (k + (n - 1)) * ρ ^ (2 * k + (n - 1)) +
         c_coeff k * c_coeff (k + (n + 1)) * ρ ^ (2 * k + (n + 1)) -
         2 * (c_coeff k * c_coeff (k + n) * ρ ^ (2 * k + n))) := by
    rw [← mul_add, ← mul_assoc, mul_comm 2 (Real.pi / (s + 1)), mul_assoc, ← mul_sub]
    congr 1
    rw [← hs_m.tsum_add hs_p, ← tsum_mul_left, ← (hs_m.add hs_p).tsum_sub (hs_0.mul_left 2)]
  rw [hcomb]
  refine mul_pos (div_pos Real.pi_pos (by linarith)) ?_
  have hterm_pos : ∀ k : ℕ,
      0 < c_coeff k * c_coeff (k + (n - 1)) * ρ ^ (2 * k + (n - 1)) +
          c_coeff k * c_coeff (k + (n + 1)) * ρ ^ (2 * k + (n + 1)) -
          2 * (c_coeff k * c_coeff (k + n) * ρ ^ (2 * k + n)) := by
    intro k
    have hkn : 1 ≤ k + n := by omega
    have hlog := c_coeff_strict_log_convex hkn
    have hsub1 : k + n - 1 = k + (n - 1) := by omega
    have hadd1 : k + n + 1 = k + (n + 1) := by omega
    rw [hsub1, hadd1] at hlog
    let A : ℝ := c_coeff (k + (n - 1)) * ρ ^ (n - 1)
    let B : ℝ := c_coeff (k + (n + 1)) * ρ ^ (n + 1)
    let C : ℝ := c_coeff (k + n) * ρ ^ n
    have hAB : C ^ 2 < A * B := by
      simp only [A, B, C]
      have hpow : ρ ^ (n - 1) * ρ ^ (n + 1) = (ρ ^ n) ^ 2 := by
        rw [← pow_add, ← pow_mul]
        congr 1; omega
      have hρn : 0 < (ρ ^ n) ^ 2 := sq_pos_of_pos (pow_pos hρ0 n)
      calc (c_coeff (k + n) * ρ ^ n) ^ 2 = c_coeff (k + n) ^ 2 * (ρ ^ n) ^ 2 := by ring
        _ < (c_coeff (k + (n - 1)) * c_coeff (k + (n + 1))) * (ρ ^ n) ^ 2 :=
            mul_lt_mul_of_pos_right hlog hρn
        _ = c_coeff (k + (n - 1)) * ρ ^ (n - 1) * (c_coeff (k + (n + 1)) * ρ ^ (n + 1)) := by
            rw [← hpow]; ring
    have hA0 : 0 < A := mul_pos (c_coeff_pos _) (pow_pos hρ0 _)
    have hB0 : 0 < B := mul_pos (c_coeff_pos _) (pow_pos hρ0 _)
    have hC0 : 0 < C := mul_pos (c_coeff_pos _) (pow_pos hρ0 _)
    have hAMGM : 2 * C < A + B := by nlinarith [sq_nonneg (A - B)]
    have hfac : c_coeff k * c_coeff (k + (n - 1)) * ρ ^ (2 * k + (n - 1)) +
        c_coeff k * c_coeff (k + (n + 1)) * ρ ^ (2 * k + (n + 1)) -
        2 * (c_coeff k * c_coeff (k + n) * ρ ^ (2 * k + n)) =
        c_coeff k * ρ ^ (2 * k) * (A + B - 2 * C) := by
      simp only [A, B, C, pow_add]; ring
    rw [hfac]
    exact mul_pos (mul_pos (c_coeff_pos k) (pow_pos hρ0 (2 * k))) (by linarith)
  have hsum_all := (hs_m.add hs_p).sub (hs_0.mul_left 2)
  have hle := hsum_all.le_tsum 0 (fun k _ => (hterm_pos k).le)
  exact lt_of_lt_of_le (hterm_pos 0) hle

private lemma integrableOn_outer_I_int (m : ℕ) :
    IntegrableOn (fun y : ℝ => (1 / Real.sqrt (1 + y ^ 2)) *
      ∫ u in Set.Ioo (0 : ℝ) (Real.pi / 2), I_int m (y * Real.cos u))
      (Set.Ioi 0) volume := by
  have hint_y : IntegrableOn (fun y : ℝ => ∫ t in Set.Ioo (0 : ℝ) 2,
      g m t / Real.sqrt ((1 + y ^ 2) * (1 + (t / 2) ^ 2 * y ^ 2))) (Set.Ioi 0) volume :=
    (integrable_g_div_sqrt_prod m).integral_prod_right
  refine IntegrableOn.congr_fun (hint_y.const_mul (Real.pi / 2)) (fun y hy => ?_) measurableSet_Ioi
  rw [integral_g_div_sqrt_eq_I_int m hy]
  field_simp [Real.pi_ne_zero]

private lemma main : ∀ n : ℕ, 1 ≤ n →
    OMA.S_mo_162821.beta n < (OMA.S_mo_162821.beta (n - 1) + OMA.S_mo_162821.beta (n + 1)) / 2 := by
  intro n hn
  suffices hpos : 0 < OMA.S_mo_162821.beta (n - 1) + OMA.S_mo_162821.beta (n + 1) -
      2 * OMA.S_mo_162821.beta n by linarith
  rw [beta_eq_double_integral_I_int (n - 1), beta_eq_double_integral_I_int (n + 1),
    beta_eq_double_integral_I_int n]
  have hinner_comb : ∀ y : ℝ,
      ((1 / Real.sqrt (1 + y ^ 2)) * ∫ u in Set.Ioo (0 : ℝ) (Real.pi / 2), I_int (n - 1) (y * Real.cos u)) +
      ((1 / Real.sqrt (1 + y ^ 2)) * ∫ u in Set.Ioo (0 : ℝ) (Real.pi / 2), I_int (n + 1) (y * Real.cos u)) -
      2 * ((1 / Real.sqrt (1 + y ^ 2)) * ∫ u in Set.Ioo (0 : ℝ) (Real.pi / 2), I_int n (y * Real.cos u)) =
      (1 / Real.sqrt (1 + y ^ 2)) * ∫ u in Set.Ioo (0 : ℝ) (Real.pi / 2),
        (I_int (n - 1) (y * Real.cos u) + I_int (n + 1) (y * Real.cos u) - 2 * I_int n (y * Real.cos u)) := by
    intro y
    have hci : ∀ m : ℕ, Continuous (fun u : ℝ => I_int m (y * Real.cos u)) := fun m => by
      simp only [I_int]
      refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 (Real.pi / 2)
      exact Continuous.div (by fun_prop) (by fun_prop) (fun p => by positivity)
    have hint_u : ∀ m : ℕ, IntegrableOn (fun u : ℝ => I_int m (y * Real.cos u))
        (Set.Ioo (0 : ℝ) (Real.pi / 2)) volume := fun m =>
      ((hci m).continuousOn.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
    have hadd_u := MeasureTheory.integral_add (hint_u (n - 1)) (hint_u (n + 1))
    have hsub_u := MeasureTheory.integral_sub ((hint_u (n - 1)).add (hint_u (n + 1))) ((hint_u n).const_mul 2)
    have hmul_u := MeasureTheory.integral_const_mul (2 : ℝ) (fun u : ℝ => I_int n (y * Real.cos u))
      (μ := volume.restrict (Set.Ioo (0 : ℝ) (Real.pi / 2)))
    simp only [Pi.add_apply] at hadd_u hsub_u
    rw [hsub_u, hadd_u, hmul_u]
    ring
  have hcomb : (4 / Real.pi ^ 3) * (∫ y in Set.Ioi (0 : ℝ), (1 / Real.sqrt (1 + y ^ 2)) *
        ∫ u in Set.Ioo (0 : ℝ) (Real.pi / 2), I_int (n - 1) (y * Real.cos u)) +
      (4 / Real.pi ^ 3) * (∫ y in Set.Ioi (0 : ℝ), (1 / Real.sqrt (1 + y ^ 2)) *
        ∫ u in Set.Ioo (0 : ℝ) (Real.pi / 2), I_int (n + 1) (y * Real.cos u)) -
      2 * ((4 / Real.pi ^ 3) * (∫ y in Set.Ioi (0 : ℝ), (1 / Real.sqrt (1 + y ^ 2)) *
        ∫ u in Set.Ioo (0 : ℝ) (Real.pi / 2), I_int n (y * Real.cos u))) =
      (4 / Real.pi ^ 3) * ∫ y in Set.Ioi (0 : ℝ), (1 / Real.sqrt (1 + y ^ 2)) *
        ∫ u in Set.Ioo (0 : ℝ) (Real.pi / 2),
          (I_int (n - 1) (y * Real.cos u) + I_int (n + 1) (y * Real.cos u) - 2 * I_int n (y * Real.cos u)) := by
    have hadd_y := MeasureTheory.integral_add (integrableOn_outer_I_int (n - 1)) (integrableOn_outer_I_int (n + 1))
    have hsub_y := MeasureTheory.integral_sub
      ((integrableOn_outer_I_int (n - 1)).add (integrableOn_outer_I_int (n + 1)))
      ((integrableOn_outer_I_int n).const_mul 2)
    have hmul_y := MeasureTheory.integral_const_mul (2 : ℝ)
      (fun y : ℝ => (1 / Real.sqrt (1 + y ^ 2)) * ∫ u in Set.Ioo (0 : ℝ) (Real.pi / 2), I_int n (y * Real.cos u))
      (μ := volume.restrict (Set.Ioi (0 : ℝ)))
    simp only [Pi.add_apply] at hadd_y hsub_y
    have heq_y : ∫ y in Set.Ioi (0 : ℝ),
        (((1 / Real.sqrt (1 + y ^ 2)) * ∫ u in Set.Ioo (0 : ℝ) (Real.pi / 2), I_int (n - 1) (y * Real.cos u)) +
        ((1 / Real.sqrt (1 + y ^ 2)) * ∫ u in Set.Ioo (0 : ℝ) (Real.pi / 2), I_int (n + 1) (y * Real.cos u)) -
        2 * ((1 / Real.sqrt (1 + y ^ 2)) * ∫ u in Set.Ioo (0 : ℝ) (Real.pi / 2), I_int n (y * Real.cos u))) =
        ∫ y in Set.Ioi (0 : ℝ), (1 / Real.sqrt (1 + y ^ 2)) *
          ∫ u in Set.Ioo (0 : ℝ) (Real.pi / 2),
            (I_int (n - 1) (y * Real.cos u) + I_int (n + 1) (y * Real.cos u) - 2 * I_int n (y * Real.cos u)) :=
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun y _ => hinner_comb y
    rw [← heq_y, hsub_y, hadd_y, hmul_y]
    ring
  rw [hcomb]
  refine mul_pos (by positivity) ?_
  have hint_diff : IntegrableOn (fun y : ℝ => (1 / Real.sqrt (1 + y ^ 2)) *
      ∫ u in Set.Ioo (0 : ℝ) (Real.pi / 2),
        (I_int (n - 1) (y * Real.cos u) + I_int (n + 1) (y * Real.cos u) - 2 * I_int n (y * Real.cos u)))
      (Set.Ioi 0) volume := by
    have h1 := ((integrableOn_outer_I_int (n - 1)).add (integrableOn_outer_I_int (n + 1))).sub
      ((integrableOn_outer_I_int n).const_mul 2)
    exact IntegrableOn.congr_fun h1 (fun y _ => hinner_comb y) measurableSet_Ioi
  have hpos_y : ∀ y ∈ Set.Ioi (0 : ℝ),
      0 < (1 / Real.sqrt (1 + y ^ 2)) * ∫ u in Set.Ioo (0 : ℝ) (Real.pi / 2),
        (I_int (n - 1) (y * Real.cos u) + I_int (n + 1) (y * Real.cos u) - 2 * I_int n (y * Real.cos u)) := by
    intro y hy
    refine mul_pos (by positivity) ?_
    have hci : ∀ m : ℕ, Continuous (fun u : ℝ => I_int m (y * Real.cos u)) := fun m => by
      simp only [I_int]
      refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 (Real.pi / 2)
      exact Continuous.div (by fun_prop) (by fun_prop) (fun p => by positivity)
    have hint_d : IntegrableOn (fun u : ℝ =>
        I_int (n - 1) (y * Real.cos u) + I_int (n + 1) (y * Real.cos u) - 2 * I_int n (y * Real.cos u))
        (Set.Ioo (0 : ℝ) (Real.pi / 2)) volume :=
      ((((hci (n - 1)).add (hci (n + 1))).sub ((hci n).const_mul 2)).continuousOn.integrableOn_Icc).mono_set
        Set.Ioo_subset_Icc_self
    have hpt_pos : ∀ u ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
        0 < I_int (n - 1) (y * Real.cos u) + I_int (n + 1) (y * Real.cos u) - 2 * I_int n (y * Real.cos u) := by
      intro u hu
      have hcos : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1, Real.pi_pos], hu.2⟩
      exact I_int_strict_convex hn (mul_pos hy hcos)
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
      (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu; exact (hpt_pos u hu).le) hint_d]
    have hsup : Set.Ioo (0 : ℝ) (Real.pi / 2) ⊆
        Function.support (fun u : ℝ => I_int (n - 1) (y * Real.cos u) + I_int (n + 1) (y * Real.cos u) -
          2 * I_int n (y * Real.cos u)) ∩ Set.Ioo (0 : ℝ) (Real.pi / 2) :=
      fun u hu => ⟨(hpt_pos u hu).ne', hu⟩
    refine lt_of_lt_of_le ?_ (measure_mono hsup)
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (by linarith [Real.pi_pos])
  rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy; exact (hpos_y y hy).le) hint_diff]
  have hsup : Set.Ioi (0 : ℝ) ⊆ Function.support (fun y : ℝ => (1 / Real.sqrt (1 + y ^ 2)) *
      ∫ u in Set.Ioo (0 : ℝ) (Real.pi / 2),
        (I_int (n - 1) (y * Real.cos u) + I_int (n + 1) (y * Real.cos u) - 2 * I_int n (y * Real.cos u))) ∩
      Set.Ioi (0 : ℝ) :=
    fun y hy => ⟨(hpos_y y hy).ne', hy⟩
  refine lt_of_lt_of_le ?_ (measure_mono hsup)
  simp

end MO162821

theorem OMA.solution : type_of% @OMA.S_mo_162821.main := MO162821.main
