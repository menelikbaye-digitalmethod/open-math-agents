import OMAStatements.S_oeis_a009843
namespace Claude009843
open PowerSeries

lemma coeff_cos_even (q : ℕ) : coeff (2 * q) (cos ℚ) = (-1) ^ q / ((2 * q).factorial : ℚ) := by
  simp [cos]

lemma coeff_cos_odd (q : ℕ) : coeff (2 * q + 1) (cos ℚ) = 0 := by
  simp [cos]

lemma coeff_sin_even (q : ℕ) : coeff (2 * q) (sin ℚ) = 0 := by
  simp [sin]

lemma coeff_sin_odd (q : ℕ) :
    coeff (2 * q + 1) (sin ℚ) = (-1) ^ q / ((2 * q + 1).factorial : ℚ) := by
  have h2 : (2 * q + 1) / 2 = q := by omega
  simp [sin, h2]

lemma dsin : derivative ℚ (sin ℚ) = cos ℚ := by
  ext n
  rw [coeff_derivative]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [coeff_sin_odd, coeff_cos_even, Nat.factorial_succ]
    push_cast
    field_simp
  · rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, coeff_sin_even, coeff_cos_odd]
    simp

lemma dcos : derivative ℚ (cos ℚ) = -sin ℚ := by
  ext n
  rw [coeff_derivative, map_neg]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [coeff_sin_even, coeff_cos_odd]
    simp
  · rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, coeff_sin_odd, coeff_cos_even,
      show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Nat.factorial_succ]
    push_cast
    field_simp
    ring

lemma cc_sin : constantCoeff (sin ℚ) = 0 := by
  have := coeff_sin_even 0
  simpa using this

lemma cc_cos : constantCoeff (cos ℚ) = 1 := by
  have := coeff_cos_even 0
  simpa using this

lemma sin_sq_add_cos_sq : sin ℚ * sin ℚ + cos ℚ * cos ℚ = 1 := by
  apply derivative.ext
  · simp [Derivation.leibniz, dsin, dcos]
    ring
  · simp [cc_sin, cc_cos]

lemma u_mul_cos : (cos ℚ)⁻¹ * cos ℚ = 1 :=
  PowerSeries.inv_mul_cancel _ (by simp [cc_cos])

lemma du : derivative ℚ (cos ℚ)⁻¹ = (cos ℚ)⁻¹ * (sin ℚ * (cos ℚ)⁻¹) := by
  rw [derivative_inv', dcos]
  ring

lemma dt : derivative ℚ (sin ℚ * (cos ℚ)⁻¹) = (cos ℚ)⁻¹ * (cos ℚ)⁻¹ := by
  rw [Derivation.leibniz, du, dsin]
  simp only [smul_eq_mul]
  linear_combination ((cos ℚ)⁻¹ * (cos ℚ)⁻¹) * sin_sq_add_cos_sq
    - ((cos ℚ)⁻¹ * cos ℚ) * u_mul_cos

lemma step (k : ℕ) (f g h : ℚ⟦X⟧) (hf : ∀ i ≤ k, 0 ≤ coeff i f) (hg : ∀ i ≤ k, 0 ≤ coeff i g)
    (hd : derivative ℚ h = f * g) : 0 ≤ coeff (k + 1) h := by
  have h1 : coeff (k + 1) h * (k + 1) = coeff k (f * g) := by rw [← coeff_derivative, hd]
  have h2 : 0 ≤ coeff k (f * g) := by
    rw [coeff_mul]
    apply Finset.sum_nonneg
    intro p hp
    have h3 := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    exact mul_nonneg (hf _ (by omega)) (hg _ (by omega))
  have h3 : (0 : ℚ) < k + 1 := by positivity
  rw [← h1] at h2
  exact nonneg_of_mul_nonneg_left h2 h3

lemma nonneg_aux : ∀ k : ℕ, 0 ≤ coeff k (cos ℚ)⁻¹ ∧ 0 ≤ coeff k (sin ℚ * (cos ℚ)⁻¹) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => simp [cc_sin, cc_cos]
    | succ k =>
      have hu : ∀ i ≤ k, 0 ≤ coeff i (cos ℚ)⁻¹ := fun i hi => (ih i (by omega)).1
      have ht : ∀ i ≤ k, 0 ≤ coeff i (sin ℚ * (cos ℚ)⁻¹) := fun i hi => (ih i (by omega)).2
      exact ⟨step k _ _ _ hu ht du, step k _ _ _ hu hu dt⟩

noncomputable def S (j : ℕ) : ℚ := ((2 * j).factorial : ℚ) * coeff (2 * j) (cos ℚ)⁻¹

lemma S_nonneg (j : ℕ) : 0 ≤ S j :=
  mul_nonneg (by positivity) (nonneg_aux _).1

lemma sum_even_odd {M : Type*} [AddCommMonoid M] (f : ℕ → M) (j : ℕ) :
    ∑ k ∈ Finset.range (2 * j), f k = ∑ p ∈ Finset.range j, (f (2 * p) + f (2 * p + 1)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ, add_assoc]

lemma S_rec (i : ℕ) : S (i + 1) = -∑ p ∈ Finset.range (i + 1),
    ((2 * i + 2).choose (2 * p) : ℚ) * (-1) ^ (i + 1 - p) * S p := by
  have h := congrArg (coeff (2 * (i + 1))) u_mul_cos
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    sum_even_odd] at h
  have e : ∑ p ∈ Finset.range (i + 1), (coeff (2 * p) (cos ℚ)⁻¹ * coeff (2 * (i + 1) - 2 * p) (cos ℚ)
      + coeff (2 * p + 1) (cos ℚ)⁻¹ * coeff (2 * (i + 1) - (2 * p + 1)) (cos ℚ))
      = ∑ p ∈ Finset.range (i + 1), coeff (2 * p) (cos ℚ)⁻¹ *
        ((-1) ^ (i + 1 - p) / ((2 * (i + 1 - p)).factorial : ℚ)) := by
    apply Finset.sum_congr rfl
    intro p hp
    have hp' := Finset.mem_range.mp hp
    rw [show 2 * (i + 1) - 2 * p = 2 * (i + 1 - p) by omega,
      show 2 * (i + 1) - (2 * p + 1) = 2 * (i - p) + 1 by omega, coeff_cos_even, coeff_cos_odd]
    ring
  rw [e] at h
  simp only [Nat.sub_self, coeff_zero_eq_constantCoeff, cc_cos, mul_one] at h
  have h0 : coeff (2 * (i + 1)) (1 : ℚ⟦X⟧) = 0 := by
    rw [coeff_one]; simp
  rw [h0] at h
  unfold S
  rw [eq_neg_of_add_eq_zero_right h, mul_neg, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  have hp' := Finset.mem_range.mp hp
  have hc := Nat.choose_mul_factorial_mul_factorial (show 2 * p ≤ 2 * i + 2 by omega)
  rw [show 2 * i + 2 - 2 * p = 2 * (i + 1 - p) by omega] at hc
  rw [show 2 * (i + 1) = 2 * i + 2 by ring, ← hc]
  push_cast
  have : ((2 * (i + 1 - p)).factorial : ℚ) ≠ 0 := by positivity
  field_simp

lemma choose_sum_odd (i : ℕ) : Odd (∑ p ∈ Finset.range (i + 1), (2 * i + 2).choose (2 * p)) := by
  have h1 := Nat.sum_range_choose (2 * i + 1)
  rw [Finset.sum_range_succ', Finset.sum_range_succ, sum_even_odd] at h1
  rw [Finset.sum_range_succ']
  have e : ∑ p ∈ Finset.range i, (2 * i + 2).choose (2 * (p + 1))
      = ∑ p ∈ Finset.range i, ((2 * i + 1).choose (2 * p + 1) + (2 * i + 1).choose (2 * p + 1 + 1)) := by
    apply Finset.sum_congr rfl
    intro p _
    rw [show 2 * (p + 1) = 2 * p + 1 + 1 by ring, Nat.choose_succ_succ']
  rw [e]
  simp only [Nat.choose_self, Nat.choose_zero_right, mul_zero] at h1 ⊢
  have h2 : 2 ^ (2 * i + 1) = 2 * 2 ^ (2 * i) := by ring
  have h3 : 1 ≤ 2 ^ (2 * i) := Nat.one_le_two_pow
  rw [Nat.odd_iff]
  omega

lemma S_floor : ∀ j : ℕ, S j = (⌊S j⌋ : ℚ) ∧ Odd ⌊S j⌋ := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    cases j with
    | zero =>
      have : S 0 = 1 := by simp [S, cc_cos]
      rw [this]; simp
    | succ i =>
      have e : S (i + 1) = ((-∑ p ∈ Finset.range (i + 1),
          ((2 * i + 2).choose (2 * p) : ℤ) * (-1) ^ (i + 1 - p) * ⌊S p⌋ : ℤ) : ℚ) := by
        rw [S_rec]
        push_cast
        congr 1
        apply Finset.sum_congr rfl
        intro p hp
        rw [← (ih p (by have := Finset.mem_range.mp hp; omega)).1]
      have hodd : Odd (∑ p ∈ Finset.range (i + 1),
          ((2 * i + 2).choose (2 * p) : ℤ) * (-1) ^ (i + 1 - p) * ⌊S p⌋) := by
        have e2 : ∑ p ∈ Finset.range (i + 1),
            ((2 * i + 2).choose (2 * p) : ℤ) * (-1) ^ (i + 1 - p) * ⌊S p⌋
            = ((∑ p ∈ Finset.range (i + 1), (2 * i + 2).choose (2 * p) : ℕ) : ℤ)
              + ∑ p ∈ Finset.range (i + 1),
                ((2 * i + 2).choose (2 * p) : ℤ) * ((-1) ^ (i + 1 - p) * ⌊S p⌋ - 1) := by
          push_cast
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro p _
          ring
        rw [e2]
        apply Odd.add_even
        · exact_mod_cast choose_sum_odd i
        · apply Finset.even_sum
          intro p hp
          apply Even.mul_left
          apply Odd.sub_odd _ odd_one
          exact (Odd.pow odd_neg_one).mul (ih p (by have := Finset.mem_range.mp hp; omega)).2
      rw [e, Int.floor_intCast]
      exact ⟨rfl, hodd.neg⟩

noncomputable def E (c : ℚ) : ℚ⟦X⟧ := rescale c (exp ℚ)

lemma E_add' (a b c : ℚ) (h : a + b = c) : E a * E b = E c := by
  rw [← h]
  exact exp_mul_exp_eq_exp_add a b

lemma E_zero : E 0 = 1 := by simp [E]

lemma rescale_E (a b : ℚ) : rescale a (E b) = E (b * a) := rescale_rescale _ _ _

noncomputable def F : ℚ⟦X⟧ :=
  mk fun k => (1 / (k.factorial : ℚ)) * (Polynomial.bernoulli k).eval (1 / 4)

lemma hF : F * (E 1 - 1) = X * E (1 / 4) := by
  have h := Polynomial.bernoulli_generating_function (1 / 4 : ℚ)
  have e : F = mk fun n => Polynomial.aeval (1 / 4 : ℚ)
      ((1 / (n.factorial : ℚ)) • Polynomial.bernoulli n) := by
    ext n
    simp [F]
  rw [e, E, E, rescale_one, RingHom.id_apply]
  exact h

noncomputable def H : ℚ⟦X⟧ := rescale 4 F - rescale (-4) F

lemma key_Q : H * (E 1 + E (-1)) = -(C 4 * X) := by
  have h1 : rescale 4 F * (E 4 - 1) = rescale 4 X * E 1 := by
    have h := congrArg (rescale (4 : ℚ)) hF
    rw [map_mul, map_sub, map_one, map_mul, rescale_E, rescale_E,
      show (1 : ℚ) * 4 = 4 by norm_num, show (1 / 4 : ℚ) * 4 = 1 by norm_num] at h
    exact h
  have h2 : rescale (-4) F * (E (-4) - 1) = rescale (-4) X * E (-1) := by
    have h := congrArg (rescale (-1 : ℚ)) h1
    rw [map_mul, map_sub, map_one, map_mul, rescale_E, rescale_E, rescale_rescale, rescale_rescale,
      show (4 : ℚ) * -1 = -4 by norm_num, show (1 : ℚ) * -1 = -1 by norm_num] at h
    exact h
  rw [rescale_X] at h1 h2
  rw [map_neg, neg_mul] at h2
  have h44 : E (-4) * E 4 = 1 := (E_add' (-4) 4 0 (by norm_num)).trans E_zero
  have h3 : E (-1) * E 4 = E 3 := E_add' _ _ _ (by norm_num)
  have h11 : E 1 * E 1 = E 2 := E_add' _ _ _ (by norm_num)
  have hm11 : E (-1) * E 1 = 1 := (E_add' (-1) 1 0 (by norm_num)).trans E_zero
  have h13 : E 1 * E 3 = E 4 := E_add' _ _ _ (by norm_num)
  have hm13 : E (-1) * E 3 = E 2 := E_add' _ _ _ (by norm_num)
  have h2' : rescale (-4) F * (E 4 - 1) = C 4 * X * E 3 := by
    linear_combination (-(E 4)) * h2 + rescale (-4) F * h44 + (C 4 * X) * h3
  have hne : E 4 - 1 ≠ 0 := by
    intro h
    have h' := congrArg (coeff 1) h
    simp [E, coeff_rescale, coeff_one] at h'
  apply mul_right_cancel₀ hne
  unfold H
  linear_combination (E 1 + E (-1)) * h1 - (E 1 + E (-1)) * h2' + (C 4 * X) * h11
    + (C 4 * X) * hm11 - (C 4 * X) * h13 - (C 4 * X) * hm13

lemma coeff_H (m : ℕ) : coeff m H = (4 : ℚ) ^ m * ((1 / (m.factorial : ℚ)) *
    (Polynomial.bernoulli m).eval (1 / 4)) - (-4 : ℚ) ^ m * ((1 / (m.factorial : ℚ)) *
    (Polynomial.bernoulli m).eval (1 / 4)) := by
  simp only [H, F, map_sub, coeff_rescale, coeff_mk]

lemma EI : rescale Complex.I (map (algebraMap ℚ ℂ) (E 1 + E (-1))) = C 2 * cos ℂ := by
  ext k
  rcases Nat.even_or_odd' k with ⟨p, rfl | rfl⟩
  · simp [E, coeff_rescale, cos, pow_mul]
    ring
  · simp [E, coeff_rescale, cos, pow_succ, pow_mul]

lemma YI : rescale Complex.I (map (algebraMap ℚ ℂ) (-(C 4 * X))) = -(C (4 * Complex.I) * X) := by
  have hc : rescale Complex.I (C (4 : ℂ)) = C 4 := by
    ext k
    cases k with
    | zero => simp [coeff_rescale]
    | succ k => simp [coeff_rescale]
  rw [map_neg, map_neg, map_mul, map_mul, map_C, map_X, rescale_X, map_ofNat, hc, map_mul]
  ring

lemma cc_cosC : constantCoeff (cos ℂ) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [cos]

lemma inv_cosC : (cos ℂ)⁻¹ = map (algebraMap ℚ ℂ) (cos ℚ)⁻¹ := by
  rw [inv_eq_iff_mul_eq_one (by simp [cc_cosC]), ← map_cos (algebraMap ℚ ℂ), ← map_mul,
    u_mul_cos, map_one]

lemma part1Q (n : ℕ) : (-1 : ℚ) ^ n * coeff (2 * n + 1) H * 2 = -4 * coeff (2 * n) (cos ℚ)⁻¹ := by
  have hD : rescale Complex.I (map (algebraMap ℚ ℂ) (H * (E 1 + E (-1))))
      = rescale Complex.I (map (algebraMap ℚ ℂ) (-(C 4 * X))) := by rw [key_Q]
  rw [YI, map_mul, map_mul, EI] at hD
  have hcu : cos ℂ * (cos ℂ)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp [cc_cosC])
  have h5 : rescale Complex.I (map (algebraMap ℚ ℂ) H) * C 2 = -(C (4 * Complex.I) * X) * (cos ℂ)⁻¹ := by
    linear_combination (cos ℂ)⁻¹ * hD - (rescale Complex.I (map (algebraMap ℚ ℂ) H) * C 2) * hcu
  have h6 := congrArg (coeff (2 * n + 1)) h5
  rw [coeff_mul_C, coeff_rescale, coeff_map, neg_mul, mul_assoc (C _) X _, map_neg, coeff_C_mul,
    coeff_succ_X_mul, inv_cosC, coeff_map, pow_succ, pow_mul, Complex.I_sq] at h6
  have h7 : ((-1 : ℂ) ^ n * ((coeff (2 * n + 1) H : ℚ) : ℂ) * 2
      - -4 * ((coeff (2 * n) (cos ℚ)⁻¹ : ℚ) : ℂ)) * Complex.I = 0 := by
    simp only [eq_ratCast] at h6
    linear_combination h6
  have h8 := (mul_eq_zero.mp h7).resolve_right Complex.I_ne_zero
  have h9 := sub_eq_zero.mp h8
  exact_mod_cast h9

lemma part1 (n : ℕ) : (Polynomial.bernoulli (2 * n + 1)).eval (1 / 4 : ℚ)
    = (-(-1) ^ n) * (((2 * n + 1) * S n) / (4 : ℚ) ^ (2 * n + 1)) := by
  have h := part1Q n
  rw [coeff_H] at h
  unfold S
  rw [Nat.factorial_succ] at h
  have e : (-4 : ℚ) ^ (2 * n + 1) = -4 ^ (2 * n + 1) := Odd.neg_pow (odd_two_mul_add_one n) 4
  have e' : (-1 : ℚ) ^ (2 * n + 1) = -1 := by rw [pow_succ, pow_mul]; simp
  rw [e] at h
  have h1 : (-1 : ℚ) ^ n * (-1) ^ n = 1 := by rw [← mul_pow]; simp
  have hf : ((2 * n).factorial : ℚ) ≠ 0 := by positivity
  have hn : ((2 * n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  push_cast at h hn
  field_simp at h
  rw [mul_div_assoc', eq_div_iff (by positivity)]
  linear_combination ((-1 : ℚ) ^ n / 4) * h
    - ((Polynomial.bernoulli (2 * n + 1)).eval (1 / 4 : ℚ) * 4 ^ (2 * n + 1)) * h1

lemma a_eq (n : ℕ) : OMA.S_oeis_a009843.a n = (2 * n + 1) * S n := by
  unfold OMA.S_oeis_a009843.a S
  rw [coeff_succ_X_mul, Nat.factorial_succ]
  push_cast
  ring

end Claude009843

theorem OMA.solution : type_of% @OMA.S_oeis_a009843.main := by
  intro n
  obtain ⟨hz, hodd⟩ := Claude009843.S_floor n
  have hz0 : 0 ≤ ⌊Claude009843.S n⌋ := Int.floor_nonneg.mpr (Claude009843.S_nonneg n)
  rw [Claude009843.part1, Claude009843.a_eq, hz]
  have hN : 0 ≤ (2 * (n : ℤ) + 1) * ⌊Claude009843.S n⌋ := mul_nonneg (by positivity) hz0
  have hNodd : Odd ((2 * (n : ℤ) + 1) * ⌊Claude009843.S n⌋) :=
    Odd.mul (odd_two_mul_add_one _) hodd
  have e : |(-(-1 : ℚ) ^ n) * (((2 * n + 1) * (⌊Claude009843.S n⌋ : ℚ)) / (4 : ℚ) ^ (2 * n + 1))|
      = (((2 * (n : ℤ) + 1) * ⌊Claude009843.S n⌋ : ℤ) : ℚ) / (((4 : ℤ) ^ (2 * n + 1) : ℤ) : ℚ) := by
    rw [abs_mul, abs_neg, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg]
    · push_cast
      ring
    · apply div_nonneg _ (by positivity)
      exact_mod_cast hN
  rw [e, Rat.num_div_eq_of_coprime (by positivity)]
  · push_cast
    ring
  · rw [Int.natAbs_pow]
    apply Nat.Coprime.pow_right
    have h4 : Int.natAbs 4 = 2 ^ 2 := by norm_num
    rw [h4]
    apply Nat.Coprime.pow_right
    exact (Int.natAbs_odd.mpr hNodd).coprime_two_right
