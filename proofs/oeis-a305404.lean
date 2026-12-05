import OMAStatements.S_oeis_a305404
import Mathlib

namespace A305404

open PowerSeries in
theorem key (k : ℕ) :
    ((X : PowerSeries ℚ) ^ (k + 1) * (∏ j ∈ Finset.Icc 1 (k + 1), (1 - (j : ℚ) • X))⁻¹) *
      (1 - ((k + 1 : ℕ) : ℚ) • X) =
    X * ((X : PowerSeries ℚ) ^ k * (∏ j ∈ Finset.Icc 1 k, (1 - (j : ℚ) • X))⁻¹) := by
  rw [Finset.prod_Icc_succ_top (by omega), PowerSeries.mul_inv_rev]
  have h : (1 - ((k + 1 : ℕ) : ℚ) • (X : PowerSeries ℚ))⁻¹ * (1 - ((k + 1 : ℕ) : ℚ) • X) = 1 := by
    apply PowerSeries.inv_mul_cancel
    simp
  calc _ = X * (X ^ k * (∏ j ∈ Finset.Icc 1 k, (1 - (j : ℚ) • X))⁻¹) *
        ((1 - ((k + 1 : ℕ) : ℚ) • (X : PowerSeries ℚ))⁻¹ * (1 - ((k + 1 : ℕ) : ℚ) • X)) := by ring
    _ = _ := by rw [h, mul_one]

open PowerSeries in
theorem coeff_H (n : ℕ) : ∀ k : ℕ,
    coeff n ((X : PowerSeries ℚ) ^ k * (∏ j ∈ Finset.Icc 1 k, (1 - (j : ℚ) • X))⁻¹) =
      (Nat.stirlingSecond n k : ℚ) := by
  induction n with
  | zero =>
    intro k
    cases k with
    | zero => simp [Nat.stirlingSecond_zero]
    | succ k => simp [Nat.stirlingSecond_zero_succ, pow_succ]
  | succ n ih =>
    intro k
    cases k with
    | zero => simp [Nat.stirlingSecond_succ_zero]
    | succ k =>
      have h := congrArg (coeff (n + 1)) (key k)
      rw [mul_sub, mul_one, map_sub, mul_smul_comm, coeff_smul, coeff_succ_mul_X,
        coeff_succ_X_mul, ih, ih] at h
      rw [Nat.stirlingSecond_succ_succ]
      push_cast
      push_cast at h
      rw [smul_eq_mul] at h
      linarith

theorem desc_mul (k j : ℕ) : k.descFactorial j * k = k.descFactorial (j + 1) + j * k.descFactorial j := by
  rw [Nat.descFactorial_succ]
  rcases le_or_gt j k with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    simp; ring
  · simp [Nat.descFactorial_of_lt h]

theorem pow_eq (k n : ℕ) :
    k ^ n = ∑ j ∈ Finset.range (n + 1), Nat.stirlingSecond n j * k.descFactorial j := by
  induction n with
  | zero => simp [Nat.stirlingSecond_zero]
  | succ n ih =>
    rw [pow_succ, ih, Finset.sum_mul, Finset.sum_range_succ' _ (n + 1)]
    simp only [Nat.stirlingSecond_succ_succ, Nat.stirlingSecond_succ_zero, zero_mul, add_zero]
    have e1 : ∑ j ∈ Finset.range (n + 1), Nat.stirlingSecond n j * (j * k.descFactorial j) =
        ∑ j ∈ Finset.range (n + 1), (j + 1) * Nat.stirlingSecond n (j + 1) * k.descFactorial (j + 1) := by
      rw [Finset.sum_range_succ' _ n, Finset.sum_range_succ _ n,
        Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self n)]
      simp
      apply Finset.sum_congr rfl
      intro j _
      ring
    calc _ = ∑ j ∈ Finset.range (n + 1), (Nat.stirlingSecond n j * k.descFactorial (j + 1) +
          Nat.stirlingSecond n j * (j * k.descFactorial j)) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [mul_assoc, desc_mul]; ring
      _ = _ := by
          rw [Finset.sum_add_distrib, e1, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro j _
          ring

noncomputable def c (k : ℕ) : ℝ := (Nat.centralBinom k : ℝ) / 6 ^ k

theorem c_nonneg (k : ℕ) : 0 ≤ c k := by unfold c; positivity

theorem c_le (k : ℕ) : c k ≤ (2 / 3 : ℝ) ^ k := by
  unfold c
  rw [div_le_iff₀ (by positivity)]
  have h : ((Nat.centralBinom k : ℕ) : ℝ) ≤ ((4 ^ k : ℕ) : ℝ) := by
    exact_mod_cast Nat.centralBinom_le_four_pow k
  have e : (2 / 3 : ℝ) ^ k * 6 ^ k = 4 ^ k := by
    rw [← mul_pow]; norm_num
  rw [e]; exact_mod_cast h

theorem c_succ (k : ℕ) : ((k : ℝ) + 1) * c (k + 1) = (4 * k + 2) / 6 * c k := by
  unfold c
  have h : (((k + 1) * Nat.centralBinom (k + 1) : ℕ) : ℝ) = ((2 * (2 * k + 1) * Nat.centralBinom k : ℕ) : ℝ) := by
    exact_mod_cast congrArg (Nat.cast : ℕ → ℝ) (Nat.succ_mul_centralBinom_succ k)
  push_cast at h
  field_simp
  rw [pow_succ]
  linear_combination 6 ^ k * 6 * h

theorem summ_pow (n : ℕ) : Summable (fun k : ℕ => (k : ℝ) ^ n * c k) := by
  have h := summable_pow_mul_geometric_of_norm_lt_one n (r := (2 / 3 : ℝ)) (by norm_num)
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (by positivity) (c_nonneg k)) (fun k => ?_) h
  exact mul_le_mul_of_nonneg_left (c_le k) (by positivity)

noncomputable def f (m k : ℕ) : ℝ := (k.descFactorial m : ℝ) * c k

theorem summ_f (m : ℕ) : Summable (f m) := by
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (by positivity) (c_nonneg k)) (fun k => ?_)
    (summ_pow m)
  refine mul_le_mul_of_nonneg_right ?_ (c_nonneg k)
  exact_mod_cast Nat.descFactorial_le_pow k m

theorem f_rec (m k : ℕ) : f (m + 1) (k + 1) = (4 * f (m + 1) k + (4 * m + 2) * f m k) / 6 := by
  unfold f
  have h1 : ((k + 1).descFactorial (m + 1) : ℝ) = (k + 1) * k.descFactorial m := by
    rw [Nat.succ_descFactorial_succ]; push_cast; ring
  have h2 : (k.descFactorial m : ℝ) * k = k.descFactorial (m + 1) + m * k.descFactorial m := by
    exact_mod_cast congrArg (Nat.cast : ℕ → ℝ) (desc_mul k m)
  rw [h1]
  linear_combination (k.descFactorial m : ℝ) * c_succ k + (4 / 6 * c k) * h2

theorem smeval_desc (r : ℝ) (n : ℕ) :
    (descPochhammer ℤ n).smeval r = ∏ j ∈ Finset.range n, (r - j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [descPochhammer_succ_right, Polynomial.smeval_mul, ih, Finset.prod_range_succ]
    simp [Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast]

theorem prod_half (k : ℕ) :
    (∏ j ∈ Finset.range k, ((j : ℝ) + 1 / 2)) * 4 ^ k = Nat.centralBinom k * k.factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : (((k + 1) * Nat.centralBinom (k + 1) : ℕ) : ℝ) = ((2 * (2 * k + 1) * Nat.centralBinom k : ℕ) : ℝ) := by
      exact_mod_cast congrArg (Nat.cast : ℕ → ℝ) (Nat.succ_mul_centralBinom_succ k)
    push_cast at h
    rw [Finset.prod_range_succ, Nat.factorial_succ, pow_succ]
    push_cast
    linear_combination (4 * (k + 1 / 2 : ℝ)) * ih - (k.factorial : ℝ) * h

theorem choose_half (k : ℕ) : Ring.choose ((1 / 2 : ℝ) + k - 1) k = Nat.centralBinom k / 4 ^ k := by
  rw [Ring.choose_eq_smul, smeval_desc, ← Finset.prod_range_reflect]
  have e : ∏ j ∈ Finset.range k, ((1 / 2 : ℝ) + k - 1 - ((k - 1 - j : ℕ) : ℝ)) =
      ∏ j ∈ Finset.range k, ((j : ℝ) + 1 / 2) := by
    apply Finset.prod_congr rfl
    intro j hj
    have : j + 1 ≤ k := Finset.mem_range.mp hj
    rw [Nat.sub_sub, Nat.cast_sub (by omega)]
    push_cast; ring
  rw [e, smul_eq_mul, eq_div_iff (by positivity), mul_assoc, prod_half]
  have : (k.factorial : ℝ) ≠ 0 := by positivity
  field_simp

theorem D0 : HasSum c (Real.sqrt 3) := by
  have h := Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (1 / 2)
  have h2 := h.hasSum (y := (2 / 3 : ℝ)) (by
    simp [enorm_eq_nnnorm]
    rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num)
  simp at h2
  have e1 : ((1 - 2 / 3 : ℝ) ^ (2⁻¹ : ℝ))⁻¹ = Real.sqrt 3 := by
    rw [Real.sqrt_eq_rpow, ← Real.inv_rpow (by norm_num)]
    norm_num
  have h3 : ∀ n : ℕ, (2 : ℝ) ^ n / 3 ^ n * Ring.choose ((2⁻¹ : ℝ) + n - 1) n = c n := by
    intro n
    have e : (2 / 3 : ℝ) ^ n * 6 ^ n = 4 ^ n := by
      rw [← mul_pow]; norm_num
    rw [← one_div, choose_half, ← div_pow, mul_div_assoc']
    unfold c
    rw [div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (Nat.centralBinom n : ℝ) * e
  rw [e1] at h2
  simpa [h3] using h2

theorem df_succ (m : ℕ) :
    Nat.doubleFactorial (2 * (m + 1) - 1) = (2 * m + 1) * Nat.doubleFactorial (2 * m - 1) := by
  cases m with
  | zero => rfl
  | succ m =>
    have e : 2 * (m + 1 + 1) - 1 = (2 * (m + 1) - 1) + 2 := by omega
    rw [e, Nat.doubleFactorial_add_two]
    congr 1

theorem Dm (m : ℕ) : HasSum (f m) ((Nat.doubleFactorial (2 * m - 1) : ℝ) * Real.sqrt 3) := by
  induction m with
  | zero =>
    have e : f 0 = c := by
      funext k
      simp [f]
    rw [e]
    simpa using D0
  | succ m ih =>
    have hs := (summ_f (m + 1)).hasSum
    have h1 : HasSum (fun k => f (m + 1) (k + 1)) (∑' k, f (m + 1) k) := by
      have := (hasSum_nat_add_iff' 1).mpr hs
      simpa [f] using this
    have h2 : HasSum (fun k => (4 * f (m + 1) k + (4 * m + 2) * f m k) / 6)
        ((4 * (∑' k, f (m + 1) k) + (4 * m + 2) * ((Nat.doubleFactorial (2 * m - 1) : ℝ) * Real.sqrt 3)) / 6) :=
      ((hs.mul_left 4).add (ih.mul_left (4 * (m : ℝ) + 2))).div_const 6
    have h3 : (fun k => f (m + 1) (k + 1)) = fun k => (4 * f (m + 1) k + (4 * m + 2) * f m k) / 6 := by
      funext k
      exact f_rec m k
    rw [h3] at h1
    have h4 := h1.unique h2
    have h5 : (∑' k, f (m + 1) k) = (Nat.doubleFactorial (2 * (m + 1) - 1) : ℝ) * Real.sqrt 3 := by
      rw [df_succ]
      push_cast
      linarith
    rw [← h5]
    exact hs

theorem final (n : ℕ) : HasSum (fun k : ℕ => (k : ℝ) ^ n * c k)
    ((∑ j ∈ Finset.range (n + 1), (Nat.stirlingSecond n j : ℝ) * (Nat.doubleFactorial (2 * j - 1) : ℝ)) *
      Real.sqrt 3) := by
  have h := hasSum_sum (s := Finset.range (n + 1))
    (fun j _ => (Dm j).mul_left (Nat.stirlingSecond n j : ℝ))
  have e1 : (fun k : ℕ => (k : ℝ) ^ n * c k) =
      fun k => ∑ j ∈ Finset.range (n + 1), (Nat.stirlingSecond n j : ℝ) * f j k := by
    funext k
    have e := congrArg (Nat.cast : ℕ → ℝ) (pow_eq k n)
    push_cast at e
    rw [e, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    unfold f
    ring
  have e2 : (∑ j ∈ Finset.range (n + 1), (Nat.stirlingSecond n j : ℝ) *
      (Nat.doubleFactorial (2 * j - 1) : ℝ)) * Real.sqrt 3 =
      ∑ j ∈ Finset.range (n + 1), (Nat.stirlingSecond n j : ℝ) *
        ((Nat.doubleFactorial (2 * j - 1) : ℝ) * Real.sqrt 3) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [e1, e2]
  exact h

open PowerSeries in
theorem a_eq (n : ℕ) : OMA.S_oeis_a305404.a n =
    ∑ j ∈ Finset.range (n + 1), (Nat.stirlingSecond n j : ℚ) * (Nat.doubleFactorial (2 * j - 1) : ℚ) := by
  unfold OMA.S_oeis_a305404.a OMA.S_oeis_a305404.summand
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_mul_assoc, coeff_smul, coeff_H, smul_eq_mul, mul_comm]

theorem term_eq (n k : ℕ) : (k : ℝ) ^ n * (Nat.choose (2 * k) k : ℝ) /
      (2 ^ k * (3 : ℝ) ^ ((k : ℝ) + 1 / 2)) = (k : ℝ) ^ n * c k / Real.sqrt 3 := by
  have e : (3 : ℝ) ^ ((k : ℝ) + 1 / 2) = 3 ^ k * Real.sqrt 3 := by
    rw [Real.rpow_add (by norm_num), Real.rpow_natCast, Real.sqrt_eq_rpow]
  have e6 : (6 : ℝ) ^ k = 2 ^ k * 3 ^ k := by
    rw [← mul_pow]; norm_num
  have hs : Real.sqrt 3 ≠ 0 := by positivity
  rw [e]
  unfold c
  rw [Nat.centralBinom, e6]
  field_simp

end A305404

theorem OMA.solution : type_of% @OMA.S_oeis_a305404.main := by
  intro n
  have h := (A305404.final n).div_const (Real.sqrt 3)
  have hs : Real.sqrt 3 ≠ 0 := by positivity
  have e : ((OMA.S_oeis_a305404.a n : ℚ) : ℝ) =
      (∑ j ∈ Finset.range (n + 1), (Nat.stirlingSecond n j : ℝ) * (Nat.doubleFactorial (2 * j - 1) : ℝ)) *
        Real.sqrt 3 / Real.sqrt 3 := by
    rw [A305404.a_eq, mul_div_assoc, div_self hs, mul_one]
    push_cast
    rfl
  have e2 : (fun k : ℕ => (k : ℝ) ^ n * (Nat.choose (2 * k) k : ℝ) /
      (2 ^ k * (3 : ℝ) ^ ((k : ℝ) + 1 / 2))) = fun k : ℕ => (k : ℝ) ^ n * A305404.c k / Real.sqrt 3 :=
    funext (A305404.term_eq n)
  rw [e, e2]
  exact h
