import OMAStatements.S_oeis_a009744

/-! Proof of OMA.S_oeis_a009744.main (Bala o.g.f. for A009744) via complex exponentials: the n-th summand is (2m)!/2^(n+1) [x^(2m)] e^(ix)(1-e^(2ix))^(n+1), and the geometric sum converges x-adically. -/

namespace OMA.S_oeis_a009744

open PowerSeries Nat

open Finset

theorem inv_lin (a : ℚ) : (1 + C a * X : PowerSeries ℚ)⁻¹ = PowerSeries.mk fun j => (-a) ^ j := by
  symm
  rw [PowerSeries.eq_inv_iff_mul_eq_one (by simp)]
  ext n
  rw [mul_add, mul_one, map_add, show (PowerSeries.mk fun j => (-a) ^ j) * (C a * X) =
    C a * (X * PowerSeries.mk fun j => (-a) ^ j) by ring, coeff_C_mul]
  rcases n with _ | n
  · simp [coeff_zero_X_mul]
  · rw [coeff_succ_X_mul, coeff_mk, coeff_mk, coeff_one, if_neg (by omega)]; ring

theorem inv_two (a b : ℚ) : ((1 + C a * X) * (1 + C b * X) : PowerSeries ℚ)⁻¹ =
    (PowerSeries.mk fun j => (-a) ^ j) * (PowerSeries.mk fun j => (-b) ^ j) := by
  rw [← inv_lin, ← inv_lin]
  symm
  rw [PowerSeries.eq_inv_iff_mul_eq_one (by simp)]
  rw [show (1 + C a * X : PowerSeries ℚ)⁻¹ * (1 + C b * X)⁻¹ * ((1 + C a * X) * (1 + C b * X)) =
    ((1 + C a * X)⁻¹ * (1 + C a * X)) * ((1 + C b * X)⁻¹ * (1 + C b * X)) by ring,
    PowerSeries.inv_mul_cancel _ (by simp), PowerSeries.inv_mul_cancel _ (by simp), one_mul]

theorem coeff_inv_two (a b : ℚ) (j : ℕ) :
    (b - a) * coeff j (((1 + C a * X) * (1 + C b * X) : PowerSeries ℚ)⁻¹) =
      (-a) ^ (j + 1) - (-b) ^ (j + 1) := by
  rw [inv_two, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_mk]
  have h := geom_sum₂_mul (-a) (-b) (j + 1)
  rw [← h]
  simp only [Nat.add_sub_cancel]
  ring

theorem coeff_term_zero (n : ℕ) : coeff 0 (term n) = 0 := by
  rw [term, mul_assoc, coeff_C_mul, coeff_zero_X_mul, mul_zero]

theorem coeff_term_succ (n j : ℕ) : coeff (j + 1) (term n) =
    (1 / 2 ^ (n + 1) : ℚ) * ∑ k ∈ range (n + 1), (-1 : ℚ) ^ k * (n.choose k : ℚ) *
      ((-1) ^ (j + 1) * (((2 * k + 1 : ℕ) : ℚ) ^ (2 * (j + 1)) - ((2 * k + 3 : ℕ) : ℚ) ^ (2 * (j + 1)))) := by
  rw [term, mul_assoc, coeff_C_mul, coeff_succ_X_mul, map_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [coeff_C_mul]
  have h := coeff_inv_two (((2 * k + 1) ^ 2 : ℕ) : ℚ) (((2 * k + 3) ^ 2 : ℕ) : ℚ) j
  have hba : (((2 * k + 3) ^ 2 : ℕ) : ℚ) - (((2 * k + 1) ^ 2 : ℕ) : ℚ) = 8 * (k + 1) := by
    push_cast; ring
  rw [hba] at h
  have hc : coeff j (((1 + C (((2 * k + 1) ^ 2 : ℕ) : ℚ) * X) *
      (1 + C (((2 * k + 3) ^ 2 : ℕ) : ℚ) * X) : PowerSeries ℚ)⁻¹) =
      ((-(((2 * k + 1) ^ 2 : ℕ) : ℚ)) ^ (j + 1) - (-(((2 * k + 3) ^ 2 : ℕ) : ℚ)) ^ (j + 1)) /
        (8 * (k + 1)) := by
    rw [← h]; field_simp
  rw [hc]
  push_cast
  simp only [neg_pow (((2 : ℚ) * k + 1) ^ 2), neg_pow (((2 : ℚ) * k + 3) ^ 2), ← pow_mul]
  generalize ((2 : ℚ) * k + 1) ^ (2 * (j + 1)) = P
  generalize ((2 : ℚ) * k + 3) ^ (2 * (j + 1)) = Q
  field_simp
  ring

/-! ### Complex exponentials -/

noncomputable def E (c : ℂ) : PowerSeries ℂ := rescale c (exp ℂ)

theorem coeffE (c : ℂ) (n : ℕ) : coeff n (E c) = c ^ n * (1 / (n ! : ℂ)) := by
  simp [E, coeff_rescale, coeff_exp]

theorem E_mul (a b : ℂ) : E a * E b = E (a + b) := exp_mul_exp_eq_exp_add a b

theorem E_zero : E 0 = 1 := by
  ext n; rw [coeffE, coeff_one]; rcases n with _ | n <;> simp

theorem E_pow (b : ℂ) (k : ℕ) : E b ^ k = E (k * b) := by
  induction k with
  | zero => simp [E_zero]
  | succ k ih => rw [pow_succ, ih, E_mul]; push_cast; ring_nf

theorem cc_E (c : ℂ) : constantCoeff (E c) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeffE]; simp

/-- the alternating binomial sum as a coefficient -/
theorem binom_sum (n m : ℕ) :
    ∑ k ∈ range (n + 1), (-1 : ℂ) ^ k * (n.choose k : ℂ) *
      ((-1) ^ m * (((2 * k + 1 : ℕ) : ℂ) ^ (2 * m) - ((2 * k + 3 : ℕ) : ℂ) ^ (2 * m))) =
      ((2 * m) ! : ℂ) * coeff (2 * m) (E Complex.I * (1 - E (2 * Complex.I)) ^ (n + 1)) := by
  have hexp : E Complex.I * (1 - E (2 * Complex.I)) ^ (n + 1) =
      ∑ k ∈ range (n + 1), C ((-1 : ℂ) ^ k * (n.choose k : ℂ)) *
        (E (Complex.I * (2 * k + 1)) - E (Complex.I * (2 * k + 3))) := by
    rw [pow_succ, sub_eq_neg_add (1 : PowerSeries ℂ), add_pow]
    rw [sum_mul, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [one_pow, mul_one, neg_pow, E_pow]
    have h1 : E Complex.I * ((-1) ^ k * E (k * (2 * Complex.I)) * (n.choose k : PowerSeries ℂ) *
        (-E (2 * Complex.I) + 1)) = C ((-1 : ℂ) ^ k * (n.choose k : ℂ)) *
        (E Complex.I * E (k * (2 * Complex.I)) - E Complex.I * E (k * (2 * Complex.I)) *
          E (2 * Complex.I)) := by
      simp only [map_mul, map_pow, map_neg, map_one, map_natCast]; ring
    rw [h1, E_mul, E_mul]
    congr 3 <;> ring
  rw [hexp, map_sum, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [coeff_C_mul, map_sub, coeffE, coeffE]
  have hI : ∀ x : ℂ, (Complex.I * x) ^ (2 * m) = (-1) ^ m * x ^ (2 * m) := by
    intro x; rw [mul_pow, pow_mul, Complex.I_sq]
  rw [hI, hI]
  have hf : ((2 * m) ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  push_cast
  field_simp
theorem d_sin : d⁄dX ℚ (sin ℚ) = cos ℚ := by
  ext n
  rw [coeff_derivative]
  simp only [sin, cos, coeff_mk]
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h1 : ¬ Even (k + k + 1) := by rw [Nat.not_even_iff_odd]; exact ⟨k, by ring⟩
    have h2 : Even (k + k) := ⟨k, rfl⟩
    rw [if_neg h1, if_pos h2, show (k + k + 1) / 2 = (k + k) / 2 by omega]
    simp only [eq_ratCast, Rat.cast_id]
    rw [Nat.factorial_succ]; push_cast
    field_simp
  · have h1 : Even (2 * k + 1 + 1) := ⟨k + 1, by ring⟩
    have h2 : ¬ Even (2 * k + 1) := by rw [Nat.not_even_iff_odd]; exact ⟨k, rfl⟩
    rw [if_pos h1, if_neg h2, zero_mul]

theorem d_cos : d⁄dX ℚ (cos ℚ) = -sin ℚ := by
  ext n
  rw [coeff_derivative, map_neg]
  simp only [sin, cos, coeff_mk]
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h1 : ¬ Even (k + k + 1) := by rw [Nat.not_even_iff_odd]; exact ⟨k, by ring⟩
    have h2 : Even (k + k) := ⟨k, rfl⟩
    rw [if_neg h1, if_pos h2]; simp
  · have h1 : Even (2 * k + 1 + 1) := ⟨k + 1, by ring⟩
    have h2 : ¬ Even (2 * k + 1) := by rw [Nat.not_even_iff_odd]; exact ⟨k, rfl⟩
    rw [if_pos h1, if_neg h2, show (2 * k + 1 + 1) / 2 = k + 1 by omega,
      show (2 * k + 1) / 2 = k by omega]
    simp only [eq_ratCast, Rat.cast_id]
    rw [Nat.factorial_succ (2 * k + 1)]; push_cast
    field_simp
    ring

theorem cc_cos : constantCoeff (cos ℚ) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply]; simp [cos]

theorem cc_sin : constantCoeff (sin ℚ) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]; simp [sin]

theorem sin_sq_add_cos_sq : sin ℚ ^ 2 + cos ℚ ^ 2 = 1 := by
  apply derivative.ext
  · rw [map_add, derivative_pow, derivative_pow, d_sin, d_cos, derivative_one]; ring
  · simp [cc_sin, cc_cos]


theorem cos_mul_inv : cos ℚ * (cos ℚ)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by rw [cc_cos]; norm_num)

/-! ### Trigonometric series over `ℂ` -/

theorem E_I : E Complex.I = cos ℂ + C Complex.I * sin ℂ := by
  ext n
  rw [coeffE, map_add, coeff_C_mul]
  simp only [cos, sin, coeff_mk]
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h2 : Even (k + k) := ⟨k, rfl⟩
    rw [if_pos h2, if_pos h2, show (k + k) / 2 = k by omega, ← two_mul, pow_mul, Complex.I_sq]
    simp [div_eq_mul_inv]
  · have h2 : ¬ Even (2 * k + 1) := by rw [Nat.not_even_iff_odd]; exact ⟨k, rfl⟩
    rw [if_neg h2, if_neg h2, show (2 * k + 1) / 2 = k by omega, pow_succ, pow_mul, Complex.I_sq]
    simp; ring

theorem map_cosQ : map (algebraMap ℚ ℂ) (cos ℚ)⁻¹ = (cos ℂ)⁻¹ := by
  rw [PowerSeries.eq_inv_iff_mul_eq_one]
  · rw [← map_cos (algebraMap ℚ ℂ), ← map_mul, PowerSeries.inv_mul_cancel _ (by rw [cc_cos]; norm_num),
      map_one]
  · rw [← coeff_zero_eq_constantCoeff_apply]; simp [cos]

theorem sc_C : cos ℂ ^ 2 + sin ℂ ^ 2 = 1 := by
  have := congrArg (map (algebraMap ℚ ℂ)) sin_sq_add_cos_sq
  simp only [map_add, map_pow, map_sin, map_cos, map_one] at this
  rw [← this]; ring

theorem cc_cosC : constantCoeff (cos ℂ) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply]; simp [cos]

theorem cos_mul_invC : cos ℂ * (cos ℂ)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by rw [cc_cosC]; norm_num)

/-- the half -/
noncomputable def v : PowerSeries ℂ := C (1 / 2 : ℂ) * (1 - E (2 * Complex.I))

/-- the limit -/
noncomputable def G : PowerSeries ℂ := sin ℂ * (cos ℂ)⁻¹ * sin ℂ - C Complex.I * sin ℂ

theorem two_ne : (2 : PowerSeries ℂ) ≠ 0 := by
  intro h
  have := congrArg constantCoeff h
  rw [map_ofNat, map_zero] at this
  norm_num at this

theorem G_eq : G * (1 - v) = E Complex.I * v := by
  have hE2 : E (2 * Complex.I) = E Complex.I ^ 2 := by rw [two_mul, ← E_mul, sq]
  have h2 : 2 * C (1 / 2 : ℂ) = 1 := by
    rw [show (2 : PowerSeries ℂ) = C 2 from (map_ofNat C 2).symm, ← map_mul]; norm_num
  have hJ : C Complex.I ^ 2 = -1 := by rw [← map_pow, Complex.I_sq, map_neg, map_one]
  have hcc := cos_mul_invC
  have hsc := sc_C
  apply mul_left_cancel₀ two_ne
  rw [G, v, hE2, E_I]
  set c := cos ℂ
  set s := sin ℂ
  set ci := (cos ℂ)⁻¹
  set J := C Complex.I
  set h := C (1 / 2 : ℂ)
  linear_combination (J ^ 2 * c * s ^ 2 + J ^ 2 * ci * s ^ 4 + 2 * J * c ^ 2 * s +
      2 * J * c * ci * s ^ 3 + c ^ 3 + c ^ 2 * ci * s ^ 2 - c - ci * s ^ 2) * h2 +
    (2 * J * s ^ 3 + 2 * c * s ^ 2) * hcc + (c * s ^ 2 + ci * s ^ 4) * hJ +
    (2 * J * s + c - ci * s ^ 2) * hsc

theorem cc_v : constantCoeff v = 0 := by
  simp [v, cc_E]

theorem geom (N : ℕ) : (∑ n ∈ range (N + 1), v ^ (n + 1)) * (1 - v) = v - v ^ (N + 2) := by
  induction N with
  | zero => simp; ring
  | succ N ih => rw [sum_range_succ, add_mul, ih]; ring

theorem one_sub_v_ne : (1 - v) ≠ 0 := by
  intro h
  have := congrArg constantCoeff h
  simp [cc_v] at this

theorem e_sum (N : ℕ) : E Complex.I * ∑ n ∈ range (N + 1), v ^ (n + 1) = G - G * v ^ (N + 1) := by
  apply mul_right_cancel₀ one_sub_v_ne
  rw [mul_assoc, geom, sub_mul, mul_assoc G, mul_comm (v ^ (N + 1)), ← mul_assoc G, G_eq]
  ring

theorem coeff_trunc (m N : ℕ) (h : m < N + 1) : coeff m (G * v ^ (N + 1)) = 0 := by
  obtain ⟨w, hw⟩ := (X_dvd_iff).mpr cc_v
  rw [hw, mul_pow, show G * (X ^ (N + 1) * w ^ (N + 1)) = X ^ (N + 1) * (G * w ^ (N + 1)) by ring,
    coeff_X_pow_mul', if_neg (by omega)]

theorem coeff_sin_even (m : ℕ) : coeff (2 * m) (sin ℂ) = 0 := by
  simp [sin, coeff_mk]

theorem solution_main : ∀ m N : ℕ, 2 * m ≤ N →
    coeff m (∑ n ∈ Finset.range (N + 1), term n) = a m := by
  intro m N hN
  rcases m with _ | j
  · rw [map_sum]
    simp only [coeff_term_zero, sum_const_zero, a]
    simp [coeff_zero_eq_constantCoeff_apply, cc_sin]
  · apply (Rat.cast_injective (α := ℂ))
    have step : ∀ n, ((coeff (j + 1) (term n) : ℚ) : ℂ) = (1 / 2 : ℂ) ^ (n + 1) *
        (((2 * (j + 1)) ! : ℂ) * coeff (2 * (j + 1)) (E Complex.I * (1 - E (2 * Complex.I)) ^ (n + 1))) := by
      intro n
      rw [coeff_term_succ, ← binom_sum]
      push_cast
      rw [one_div_pow]
    rw [map_sum, Rat.cast_sum]
    simp only [step]
    have hS : E Complex.I * ∑ n ∈ range (N + 1), v ^ (n + 1) = ∑ n ∈ range (N + 1),
        C ((1 / 2 : ℂ) ^ (n + 1)) * (E Complex.I * (1 - E (2 * Complex.I)) ^ (n + 1)) := by
      rw [mul_sum]
      refine sum_congr rfl fun n _ => ?_
      rw [v, mul_pow, map_pow]; ring
    have hc := congrArg (coeff (2 * (j + 1))) hS
    rw [e_sum, map_sub, coeff_trunc _ _ (by omega), sub_zero, map_sum] at hc
    simp only [coeff_C_mul] at hc
    rw [show (∑ n ∈ range (N + 1), (1 / 2 : ℂ) ^ (n + 1) * (((2 * (j + 1)) ! : ℂ) *
        coeff (2 * (j + 1)) (E Complex.I * (1 - E (2 * Complex.I)) ^ (n + 1)))) =
        ((2 * (j + 1)) ! : ℂ) * ∑ n ∈ range (N + 1), (1 / 2 : ℂ) ^ (n + 1) *
        coeff (2 * (j + 1)) (E Complex.I * (1 - E (2 * Complex.I)) ^ (n + 1)) by
        rw [mul_sum]; refine sum_congr rfl fun n _ => ?_; ring]
    rw [← hc, G, map_sub, coeff_C_mul, coeff_sin_even, mul_zero, sub_zero]
    rw [a]
    push_cast
    congr 1
    rw [← map_sin (algebraMap ℚ ℂ), ← map_cosQ, ← map_mul, ← map_mul, coeff_map]
    simp

end OMA.S_oeis_a009744

theorem OMA.solution : type_of% @OMA.S_oeis_a009744.main := OMA.S_oeis_a009744.solution_main
