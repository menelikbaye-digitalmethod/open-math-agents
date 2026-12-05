import OMAReductions.R_oeis_a258328_R1
import Mathlib

open PowerSeries Finset

namespace OMA.ThetaEulerProduct

private abbrev PositiveResidue (d : ℕ) : Prop :=
  d % 12 = 1 ∨ d % 12 = 3 ∨ d % 12 = 9 ∨ d % 12 = 11

private abbrev NegativeResidue (d : ℕ) : Prop := d % 4 = 2 ∨ d % 12 = 0

private noncomputable def factor (d : ℕ) : ℚ⟦X⟧ :=
  if PositiveResidue d then (1 - X ^ d)⁻¹ else if NegativeResidue d then 1 - X ^ d else 1

private def weight (d : ℕ) : ℚ :=
  if PositiveResidue d then (d : ℚ) else if NegativeResidue d then -(d : ℚ) else 0

private noncomputable def logDerivative (f : ℚ⟦X⟧) : ℚ⟦X⟧ := X * derivative ℚ f * f⁻¹

private lemma logDerivative_one : logDerivative 1 = 0 := by
  simp [logDerivative]

private lemma logDerivative_mul {f g : ℚ⟦X⟧}
    (hf : constantCoeff f = 1) (hg : constantCoeff g = 1) :
    logDerivative (f * g) = logDerivative f + logDerivative g := by
  have hf' : f * f⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp [hf])
  have hg' : g * g⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp [hg])
  simp only [logDerivative, PowerSeries.mul_inv_rev, Derivation.leibniz, smul_eq_mul]
  calc
    _ = (X * derivative ℚ f * f⁻¹) * (g * g⁻¹) +
        (X * derivative ℚ g * g⁻¹) * (f * f⁻¹) := by ring
    _ = _ := by rw [hf', hg', mul_one, mul_one]

private lemma logDerivative_inv {f : ℚ⟦X⟧} (hf : constantCoeff f = 1) :
    logDerivative f⁻¹ = -logDerivative f := by
  have h := logDerivative_mul hf (show constantCoeff f⁻¹ = 1 by simp [hf])
  rw [PowerSeries.mul_inv_cancel _ (by simp [hf]), logDerivative_one] at h
  exact eq_neg_of_add_eq_zero_right h.symm

private lemma constantCoeff_one_sub_X_pow {d : ℕ} (hd : 0 < d) :
    constantCoeff (1 - (X : ℚ⟦X⟧) ^ d) = 1 := by
  simp [hd.ne']

/-- The reciprocal of `1 - X ^ d` has coefficient one at the multiples of `d`. -/
private lemma inv_one_sub_X_pow {d : ℕ} (hd : 0 < d) :
    (1 - (X : ℚ⟦X⟧) ^ d)⁻¹ = mk (fun n => if d ∣ n then 1 else 0) := by
  refine (PowerSeries.inv_eq_iff_mul_eq_one
    (by rw [constantCoeff_one_sub_X_pow hd]; exact one_ne_zero)).2 ?_
  apply PowerSeries.ext
  intro n
  rw [mul_sub, mul_one, map_sub, coeff_mk, coeff_mul_X_pow', coeff_one]
  by_cases hn : d ≤ n
  · have hdvd : d ∣ n - d ↔ d ∣ n := by
      constructor
      · intro h
        simpa [Nat.sub_add_cancel hn] using dvd_add h (dvd_refl d)
      · exact fun h => Nat.dvd_sub h (dvd_refl d)
    simp [hn, hdvd, show n ≠ 0 by omega]
  · have hdvd : d ∣ n ↔ n = 0 := by
      constructor
      · intro h
        by_contra hn0
        exact hn (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) h)
      · rintro rfl
        exact dvd_zero d
    simp [hn, hdvd]

private lemma logDerivative_one_sub_X_pow (d : ℕ) (hd : 0 < d) :
    logDerivative (1 - (X : ℚ⟦X⟧) ^ d) =
      -(C (d : ℚ) * (X ^ d * (1 - X ^ d)⁻¹)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  simp only [logDerivative, map_sub, derivative_one, derivative_pow, derivative_X, mul_one,
    zero_sub, mul_neg, neg_mul, Nat.succ_sub_one, map_natCast, neg_inj]
  rw [pow_succ']
  ac_rfl

private lemma constantCoeff_factor {d : ℕ} (hd : 0 < d) : constantCoeff (factor d) = 1 := by
  unfold factor
  split_ifs <;> simp [constantCoeff_one_sub_X_pow hd]

private lemma coeff_logDerivative_factor {d n : ℕ} (hd : 0 < d) (hn : 0 < n) :
    coeff n (logDerivative (factor d)) = if d ∣ n then weight d else 0 := by
  have hshift : (X : ℚ⟦X⟧) ^ d * (1 - X ^ d)⁻¹ = (1 - X ^ d)⁻¹ - 1 := by
    have h := PowerSeries.mul_inv_cancel (1 - (X : ℚ⟦X⟧) ^ d)
      (by simp [constantCoeff_one_sub_X_pow hd])
    rw [sub_mul, one_mul] at h
    linear_combination -h
  have hbase : coeff n (logDerivative (1 - (X : ℚ⟦X⟧) ^ d)) =
      if d ∣ n then -(d : ℚ) else 0 := by
    rw [logDerivative_one_sub_X_pow d hd, map_neg, coeff_C_mul, hshift, map_sub, coeff_one,
      if_neg hn.ne', sub_zero, inv_one_sub_X_pow hd, coeff_mk]
    split_ifs <;> simp
  by_cases hp : PositiveResidue d
  · rw [factor, if_pos hp, logDerivative_inv (constantCoeff_one_sub_X_pow hd), map_neg, hbase]
    by_cases h : d ∣ n <;> simp [weight, hp, h]
  · by_cases h : NegativeResidue d <;> simp [factor, weight, hp, h, hbase, logDerivative_one]

private lemma logDerivative_prod (s : Finset ℕ) (hs : ∀ d ∈ s, 0 < d) :
    logDerivative (∏ d ∈ s, factor d) = ∑ d ∈ s, logDerivative (factor d) := by
  induction s using Finset.induction_on with
  | empty => simp [logDerivative_one]
  | insert d s hd ih =>
    have hs' (j : ℕ) (hj : j ∈ s) : 0 < j := hs j (mem_insert_of_mem hj)
    have hprod : constantCoeff (∏ j ∈ s, factor j) = 1 := by
      rw [map_prod]
      exact prod_eq_one fun j hj => constantCoeff_factor (hs' j hj)
    rw [prod_insert hd, sum_insert hd,
      logDerivative_mul (constantCoeff_factor (hs d (mem_insert_self _ _))) hprod, ih hs']

/-- Each factor contributes its signed index to every positive degree that it divides. -/
private lemma coeff_logDerivative_product {n : ℕ} (hn : 0 < n) :
    coeff n (logDerivative (∏ d ∈ Icc 1 n, factor d)) = ∑ d ∈ n.divisors, weight d := by
  have hd (d : ℕ) (he : d ∈ Icc 1 n) : 0 < d := (mem_Icc.mp he).1
  rw [logDerivative_prod _ hd, map_sum]
  calc
    _ = ∑ d ∈ Icc 1 n, if d ∣ n then weight d else 0 :=
      sum_congr rfl fun d he => coeff_logDerivative_factor (hd d he) hn
    _ = _ := by rw [← sum_filter, Nat.divisors, Ico_add_one_right_eq_Icc]

private lemma weight_odd {d : ℕ} (hd : Odd d) :
    weight d = if PositiveResidue d then (d : ℚ) else 0 := by
  have h := Nat.odd_iff.mp hd
  have hn : ¬ NegativeResidue d := by
    unfold NegativeResidue
    omega
  simp [weight, hn]

private lemma weight_twice {d : ℕ} (hd : Odd d) : weight (2 * d) = -(2 * (d : ℚ)) := by
  have h := Nat.odd_iff.mp hd
  have hp : ¬ PositiveResidue (2 * d) := by
    unfold PositiveResidue
    omega
  have hn : NegativeResidue (2 * d) := Or.inl (by omega)
  simp [weight, hp, hn]

private lemma weight_four_dvd {d : ℕ} (h4 : 4 ∣ d) :
    weight d = if 3 ∣ d then -(d : ℚ) else 0 := by
  have hp : ¬ PositiveResidue d := by
    unfold PositiveResidue
    omega
  have hn : NegativeResidue d ↔ 3 ∣ d := by
    unfold NegativeResidue
    omega
  simp [weight, hp, hn]

private lemma weight_high_pow_mul (j d : ℕ) :
    weight (2 ^ (j + 2) * d) = -((2 : ℚ) ^ (j + 2)) * (if 3 ∣ d then (d : ℚ) else 0) := by
  have h4 : 4 ∣ (2 : ℕ) ^ (j + 2) := by
    rw [pow_add]
    exact dvd_mul_left 4 (2 ^ j)
  have primeThree : Nat.Prime 3 := by decide
  have h3 : ¬ 3 ∣ (2 : ℕ) ^ (j + 2) :=
    fun h => (by decide : ¬ (3 : ℕ) ∣ 2) (primeThree.dvd_of_dvd_pow h)
  rw [weight_four_dvd (dvd_mul_of_dvd_left h4 d)]
  simp only [primeThree.dvd_mul, h3, false_or]
  push_cast
  split_ifs <;> ring

private lemma sum_geometric_two (e : ℕ) :
    (∑ j ∈ range e, (2 : ℚ) ^ (j + 2)) = (2 : ℚ) ^ (e + 2) - 4 := by
  induction e with
  | zero => norm_num
  | succ e ih =>
    rw [sum_range_succ, ih, show e.succ + 2 = (e + 2) + 1 by omega, pow_succ]
    ring

/-- Above `2 * d`, the powers of two multiplying an odd `d` contribute only when `3 ∣ d`. -/
private lemma sum_weight_for_odd {d : ℕ} (e : ℕ) (hd : Odd d) :
    (∑ j ∈ range (e + 1 + 1), weight (2 ^ j * d)) =
      (if PositiveResidue d then (d : ℚ) else 0) - 2 * (d : ℚ) -
        ((2 : ℚ) ^ (e + 2) - 4) * (if 3 ∣ d then (d : ℚ) else 0) := by
  have htail : (∑ j ∈ range e, weight (2 ^ (j + 2) * d)) =
      -((2 : ℚ) ^ (e + 2) - 4) * (if 3 ∣ d then (d : ℚ) else 0) := by
    simp_rw [weight_high_pow_mul]
    rw [← sum_mul, sum_neg_distrib, sum_geometric_two]
  rw [sum_range_succ', sum_range_succ']
  change (∑ j ∈ range e, weight (2 ^ (j + 2) * d)) + weight (2 ^ 1 * d) +
    weight (2 ^ 0 * d) = _
  rw [htail, pow_one, pow_zero, one_mul, weight_twice hd, weight_odd hd]
  ring

private lemma sum_weight_two_pow_mul (k m : ℕ) (hm : Odd m) :
    (∑ d ∈ (2 ^ k * m).divisors, weight d) =
      ∑ d ∈ m.divisors, ∑ j ∈ range (k + 1), weight (2 ^ j * d) := by
  have hc : Nat.Coprime (2 ^ k) m := (Nat.coprime_two_left.mpr hm).pow_left k
  rw [hc.divisors_mul, sum_map]
  change (∑ p ∈ ((2 ^ k).divisors ×ˢ m.divisors).attach, weight (p.val.1 * p.val.2)) = _
  rw [sum_attach _ (fun p : ℕ × ℕ => weight (p.1 * p.2)), sum_product_right]
  exact sum_congr rfl fun d _ =>
    Nat.sum_divisors_prime_pow (f := fun c => weight (c * d)) Nat.prime_two

private lemma sum_weight_odd {m : ℕ} (hm : Odd m) :
    (∑ d ∈ m.divisors, weight d) = ((∑ d ∈ m.divisors.filter PositiveResidue, d) : ℕ) := by
  push_cast
  rw [sum_filter]
  exact sum_congr rfl fun d hd => weight_odd (hm.of_dvd_nat (Nat.dvd_of_mem_divisors hd))

private lemma sum_weight_even (e : ℕ) {m : ℕ} (hm : Odd m) :
    (∑ d ∈ (2 ^ (e + 1) * m).divisors, weight d) =
      ((∑ d ∈ m.divisors.filter PositiveResidue, d) : ℕ) -
        2 * ((∑ d ∈ m.divisors, d) : ℕ) -
        ((2 : ℚ) ^ (e + 2) - 4) * ((∑ d ∈ m.divisors.filter (fun d => 3 ∣ d), d) : ℕ) := by
  rw [sum_weight_two_pow_mul (e + 1) m hm]
  push_cast
  rw [sum_filter, sum_filter, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun d hd => sum_weight_for_odd e (hm.of_dvd_nat (Nat.dvd_of_mem_divisors hd))

end OMA.ThetaEulerProduct

open OMA.ThetaEulerProduct in
theorem OMA.solution : OMA.R_oeis_a258328_R1.H2 := by
  constructor
  · intro m hm
    exact (coeff_logDerivative_product hm.pos).trans (sum_weight_odd hm)
  · intro e m hm
    have hn : 0 < (2 : ℕ) ^ (e + 1) * m := Nat.mul_pos (pow_pos (by decide) _) hm.pos
    exact (coeff_logDerivative_product hn).trans (sum_weight_even e hm)
