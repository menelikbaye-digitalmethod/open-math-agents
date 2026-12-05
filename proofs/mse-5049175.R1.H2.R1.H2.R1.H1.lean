import OMAReductions.R_mse_5049175_R1_H2_R1_H2_R1

-- Credit: @thesky1231
/-!
# Common divisors with the fourth and fifth power sums

The cos/sin Fourier sums for the Bernoulli polynomials give a zero-free
interval for every degree at least seven and a shorter interval for degree
six. The nontrivial quadratic factors in degrees four and five have roots
in these windows. The only finite boundary evaluations are exact.
-/

open Real Polynomial Set

namespace FaulhaberWindow

/-- Compare the shift term with the first Fourier mode. -/
private theorem factorial_bound {m : ℕ} (hm : 6 ≤ m) : 10 * 2 ^ m ≤ m.factorial := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [Nat.factorial_succ, pow_succ]
    calc
      10 * (2 ^ m * 2) = 2 * (10 * 2 ^ m) := by ring
      _ ≤ 2 * m.factorial := Nat.mul_le_mul_left _ ih
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

private theorem small_scale_narrow {x : ℝ} {m : ℕ} (hm : 6 ≤ m) (hx : x ∈ Icc (1/4) (2/7)) :
    π * (2*π*x)^m / m.factorial < 2/5 := by
  have hx0 : 0 ≤ x := by linarith [hx.1]
  have hx2 : 2*π*x ≤ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (show 0 ≤ 2*π by positivity), Real.pi_lt_d2]
  have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ 2*π*x) hx2 m
  have hf : (10 : ℝ) * 2 ^ m ≤ m.factorial := by exact_mod_cast factorial_bound hm
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [mul_pos (sub_pos.mpr Real.pi_lt_four) (pow_pos (by norm_num : (0:ℝ)<2) m),
    mul_le_mul_of_nonneg_left hpow Real.pi_pos.le]

private theorem wide_factorial_bound {m : ℕ} (hm : 7 ≤ m) :
    8 * (5/2 : ℝ)^m ≤ m.factorial := by
  induction m, hm using Nat.le_induction with
  | base => norm_num [Nat.factorial]
  | succ m hm ih =>
    rw [Nat.factorial_succ, pow_succ]
    push_cast
    have hmR : (7:ℝ) ≤ m := by exact_mod_cast hm
    calc
      _ = (5/2 : ℝ) * (8*(5/2)^m) := by ring
      _ ≤ (5/2 : ℝ) * m.factorial := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith)
        (by positivity)

private theorem small_scale {x : ℝ} {m : ℕ} (hm : 6 ≤ m) (hx : x ∈ Icc (1/4) (3/8))
    (hwide : 7 ≤ m ∨ x ≤ 2/7) :
    π * (2*π*x)^m / m.factorial < 2/5 := by
  rcases hwide with hm7 | hxsmall
  · have hx0 : 0 ≤ x := by linarith [hx.1]
    have hx2 : 2*π*x ≤ 5/2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (show 0 ≤ 2*π by positivity), Real.pi_lt_d2]
    have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ 2*π*x) hx2 m
    have hf := wide_factorial_bound hm7
    rw [div_lt_iff₀ (by positivity)]
    have hp : π < 16/5 := by linarith [Real.pi_lt_d2]
    nlinarith [mul_pos (sub_pos.mpr hp) (pow_pos (by norm_num : (0:ℝ)<5/2) m),
      mul_le_mul_of_nonneg_left hpow Real.pi_pos.le]
  · exact small_scale_narrow hm ⟨hx.1,hxsmall⟩

private theorem first_sine {x : ℝ} (hx : x ∈ Icc (1/4) (3/8)) : 1/2 ≤ sin (2*π*x) := by
  have h1 : π/2 ≤ 2*π*x := by nlinarith [mul_nonneg (sub_nonneg.mpr hx.1) Real.pi_pos.le]
  have h2 : 2*π*x ≤ 5*π/6 := by nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) Real.pi_pos.le, Real.pi_pos]
  rw [← Real.sin_pi_sub (2*π*x), ← Real.sin_pi_div_six]
  exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) (by linarith)

private theorem first_cosine {x : ℝ} (hx : x ∈ Icc (1/4) (3/8)) : cos (2*π*x) ≤ 0 := by
  apply Real.cos_nonpos_of_pi_div_two_le_of_le
  · nlinarith [mul_nonneg (sub_nonneg.mpr hx.1) Real.pi_pos.le]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) Real.pi_pos.le, Real.pi_pos]

/-- Bound the contribution of all later sine modes by a scaled zeta(2) tail. -/
private theorem sine_sum_lower {x S : ℝ} {k : ℕ} (hk : 6 ≤ k) (hx : x ∈ Icc (1/4) (3/8))
    (hh : HasSum (fun n : ℕ => 1 / (n : ℝ)^k * sin (2*π*n*x)) S) : 2/5 < S := by
  have hsum := hh.add (hasSum_zeta_two.div_const 16)
  have hl := hasSum_ite_eq (1 : ℕ) (sin (2*π*x) + 1/16)
  have lower : sin (2*π*x) + 1/16 ≤ S + (π^2/6)/16 := by
    apply hasSum_le _ hl hsum
    intro n
    by_cases hn0 : n=0
    · subst n; simp [show k ≠ 0 by omega]
    by_cases hn1 : n=1
    · subst n; simp
    simp only [if_neg hn1]
    have hn : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    have hnpos : (0:ℝ)<n := by positivity
    have hpow : (16:ℝ) * (n:ℝ)^2 ≤ (n:ℝ)^k := by
      obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hk
      rw [he, pow_add]
      have h4 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) hn 4
      have htop : (16:ℝ) * (n:ℝ)^2 ≤ (n:ℝ)^6 := by nlinarith [mul_le_mul_of_nonneg_right h4 (sq_nonneg (n:ℝ))]
      exact htop.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith)))
    have hrec : 1 / (n:ℝ)^k ≤ 1 / (n:ℝ)^2 / 16 := by
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hsin := mul_le_mul_of_nonneg_left (Real.neg_one_le_sin (2*π*n*x))
      (show 0 ≤ 1 / (n:ℝ)^k by positivity)
    linarith
  have hp : π^2 < 12 := by nlinarith [Real.pi_lt_d2, Real.pi_pos, mul_pos (sub_pos.mpr Real.pi_lt_d2) (show 0<3.15+π by positivity)]
  linarith [first_sine hx]


private theorem cosine_difference {x A : ℝ} {k : ℕ} (hx : x ∈ Icc (1/4) (3/8))
    (hh : HasSum (fun n : ℕ => 1 / (n:ℝ)^k * cos (2*π*n*0) - 1 / (n:ℝ)^k * cos (2*π*n*x)) A) :
    1 ≤ A := by
  apply hasSum_le _ (hasSum_ite_eq (1 : ℕ) (1 : ℝ)) hh
  intro n
  by_cases hn : n = 1
  · subst n
    simp
    linarith [first_cosine hx]
  · simp only [if_neg hn, mul_zero, Real.cos_zero, mul_one]
    exact sub_nonneg.mpr (mul_le_of_le_one_right (by positivity) (Real.cos_le_one _))

private theorem real_shift (m : ℕ) (x : ℝ) :
    bernoulliFun (m+1) (1+x) = bernoulliFun (m+1) x + ((m:ℝ)+1)*x^m := by
  have h := congrArg (fun p : ℚ[X] => (p.map (algebraMap ℚ ℝ)).eval x)
    (Polynomial.bernoulli_comp_one_add_X (m+1))
  simpa [Polynomial.map_comp, Polynomial.eval_comp, bernoulliFun, nsmul_eq_mul] using h

private theorem zero_at_odd (k : ℕ) (hk : k ≠ 0) : bernoulliFun (2*k+1) 0 = 0 := by
  rw [bernoulliFun_eval_zero, bernoulli_eq_zero_of_odd (by exact ⟨k, by omega⟩) (by omega)]
  norm_num

private theorem scaled_abs (s m : ℕ) (x : ℝ) (hx : x ∈ Icc (1/4) (3/8)) :
    |(-1 : ℝ) ^ s * (2*π)^(m+1) / 2 / (m+1).factorial * (((m:ℝ)+1)*x^m)| =
    π * (2*π*x)^m / m.factorial := by
  rw [abs_mul, abs_div, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (by positivity : 0 ≤ (2 * π) ^ (m+1))]
  have hx0 : 0 ≤ x := by linarith [hx.1]
  rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
    abs_of_nonneg (by positivity : (0:ℝ) ≤ (m+1).factorial),
    abs_of_nonneg (by positivity : 0 ≤ ((m:ℝ)+1)*x^m), Nat.factorial_succ]
  push_cast
  rw [pow_succ (2*π), mul_pow (2*π) x]
  field_simp

/-- Exclude the wide interval in degree at least seven, and its lower subinterval in degree six. -/
theorem no_zero_window (m : ℕ) (hm : 6 ≤ m) (x : ℝ) (hx : x ∈ Icc (1/4) (3/8)) (hwide : 7 ≤ m ∨ x ≤ 2/7) :
    bernoulliFun (m+1) (1+x) ≠ bernoulliFun (m+1) 0 := by
  intro he
  have hshift := real_shift m x
  have hunit : x ∈ Icc (0:ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hsmall := small_scale hm hx hwide
  rcases Nat.even_or_odd (m+1) with ⟨k,hk⟩ | ⟨k,hk⟩
  · have e : 2*k = m+1 := by omega
    have hk0 : k ≠ 0 := by omega
    have hs := (hasSum_one_div_nat_pow_mul_cos hk0 (x := 0) (by simp)).sub
      (hasSum_one_div_nat_pow_mul_cos hk0 hunit)
    have hlo := cosine_difference hx hs
    change 1 ≤ _ * bernoulliFun (2*k) 0 - _ * bernoulliFun (2*k) x at hlo
    rw [← mul_sub, e] at hlo
    have hd : bernoulliFun (m+1) 0 - bernoulliFun (m+1) x = ((m:ℝ)+1)*x^m := by linarith
    rw [hd] at hlo
    have ha := scaled_abs (k+1) m x hx
    linarith [le_abs_self ((-1:ℝ)^(k+1)*(2*π)^(m+1)/2/(m+1).factorial*(((m:ℝ)+1)*x^m))]
  · have e : 2*k+1 = m+1 := by omega
    have hk0 : k ≠ 0 := by omega
    have hs := hasSum_one_div_nat_pow_mul_sin hk0 hunit
    have hlo := sine_sum_lower (by omega : 6 ≤ 2*k+1) hx hs
    change 2/5 < _ * bernoulliFun (2*k+1) x at hlo
    have hz := zero_at_odd k hk0
    rw [e] at hz hlo
    have hd : bernoulliFun (m+1) x = -(((m:ℝ)+1)*x^m) := by linarith
    rw [hd, mul_neg] at hlo
    have ha := scaled_abs (k+1) m x hx
    linarith [neg_abs_le ((-1:ℝ)^(k+1)*(2*π)^(m+1)/2/(m+1).factorial*(((m:ℝ)+1)*x^m))]

theorem mapped_powerSum_nonzero (m : ℕ) (hm : 6 ≤ m) (x : ℝ)
    (hx : x ∈ Icc (1/4) (3/8)) (hwide : 7 ≤ m ∨ x ≤ 2/7) : ((OMA.S_mse_5049175.f m).map (algebraMap ℚ ℝ)).eval x ≠ 0 := by
  have hh := no_zero_window m hm x hx hwide
  have hnz : (m:ℝ)+1 ≠ 0 := by positivity
  simp only [OMA.S_mse_5049175.f, Polynomial.smul_eq_C_mul, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_sub, Polynomial.map_comp, Polynomial.map_add,
    Polynomial.map_X, Polynomial.map_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_one, map_div₀, map_one, map_add, map_natCast]
  apply mul_ne_zero (one_div_ne_zero hnz)
  rw [bernoulliFun_eval_zero] at hh
  unfold bernoulliFun at hh
  rw [add_comm x 1]
  simpa [Polynomial.bernoulli_eval_zero] using sub_ne_zero.mpr hh

end FaulhaberWindow



/-!
For fourth power sums, the quadratic complementary factor is irreducible
over the rationals. Its positive real root tests whether it divides any
other power sum. The half-integer calculation for odd indices below is
adapted from dogaozden's merged low-index argument, PR #85309.
-/

namespace FaulhaberFour

open Polynomial OMA.S_mse_5049175

noncomputable def alpha : ℝ := (Real.sqrt 21 - 3) / 6

noncomputable def quadratic : ℚ[X] := C 3 * X ^ 2 + C 3 * X - 1

theorem alpha_product : alpha * (alpha + 1) = 1 / 3 := by
  unfold alpha
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 21)]

theorem alpha_mem_window : alpha ∈ Set.Icc (1 / 4 : ℝ) (2 / 7) := by
  have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 21)
  have hp := Real.sqrt_nonneg 21
  have hlo : 9 / 2 ≤ Real.sqrt 21 := by
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) (show (0 : ℝ) < 9 / 2 + Real.sqrt 21 by positivity)]
  have hhi : Real.sqrt 21 ≤ 33 / 7 := by
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) (show (0 : ℝ) < Real.sqrt 21 + 33 / 7 by positivity)]
  exact ⟨by dsimp [alpha]; linarith, by dsimp [alpha]; linarith⟩

theorem alpha_mem_wide : alpha ∈ Set.Icc (1 / 4 : ℝ) (3 / 8) :=
  ⟨alpha_mem_window.1, alpha_mem_window.2.trans (by norm_num)⟩

theorem quadratic_alpha : (quadratic.map (algebraMap ℚ ℝ)).eval alpha = 0 := by
  norm_num [quadratic]
  nlinarith [alpha_product]

theorem quadratic_irreducible : Irreducible quadratic := by
  have hdegree : quadratic.natDegree = 2 := by unfold quadratic; compute_degree!
  apply irreducible_of_degree_le_three_of_not_isRoot (by simp [hdegree])
  intro x hx
  have hx' : 3 * x ^ 2 + 3 * x - 1 = 0 := by simpa [IsRoot, quadratic] using hx
  have hsq : (6 * x + 3) ^ 2 = 21 := by nlinarith
  have hsq' : (6 * (x : ℝ) + 3) ^ 2 = 21 := by exact_mod_cast hsq
  have hirr : Irrational (Real.sqrt 21) := irrational_sqrt_ofNat_iff.mpr (by decide +kernel)
  have habs : |6 * (x : ℝ) + 3| = Real.sqrt 21 := by rw [← Real.sqrt_sq_eq_abs, hsq']
  exact hirr.ne_rat (|6 * x + 3|) (by simpa using habs.symm)

theorem four_factor : f 4 * C 5 = f 2 * quadratic := by
  apply Polynomial.funext
  intro x
  have hb4 : _root_.bernoulli 4 = -1 / 30 := by decide +kernel
  norm_num [f, quadratic, Polynomial.bernoulli, Finset.sum_range_succ, Polynomial.eval_comp, Nat.choose, hb4]
  ring

theorem five_form : f 5 = C (1 / 12) * (X * (X + 1)) ^ 2 * (C 2 * (X * (X + 1)) - 1) := by
  apply Polynomial.funext
  intro x
  have hb4 : _root_.bernoulli 4 = -1 / 30 := by decide +kernel
  norm_num [f, Polynomial.bernoulli, Finset.sum_range_succ, Polynomial.eval_comp, Nat.choose, hb4]
  ring

theorem five_at_alpha : ((f 5).map (algebraMap ℚ ℝ)).eval alpha = -(1 / 324) := by
  rw [five_form]
  norm_num [alpha_product]

theorem five_at_alpha_ne_zero : ((f 5).map (algebraMap ℚ ℝ)).eval alpha ≠ 0 := by
  rw [five_at_alpha]
  norm_num

private theorem even_bernoulli_ne_zero {n : ℕ} (h : Even n) (hn : 0 < n) :
    _root_.bernoulli n ≠ 0 := by
  obtain ⟨k, hk⟩ := h
  have he : n = 2 * k := by omega
  rw [he]
  intro hb
  have hs := hasSum_zeta_nat (k := k) (by omega)
  have hp := hs.summable.tsum_pos (fun i => by positivity) 1 (by norm_num)
  rw [hs.tsum_eq, hb] at hp
  norm_num at hp

private theorem odd_half_ne_zero {n : ℕ} (h : Odd n) (hn : 1 < n) : (f n).eval (-1 / 2) ≠ 0 := by
  have hb := even_bernoulli_ne_zero (n := n + 1)
    (by obtain ⟨k, hk⟩ := h; exact ⟨k + 1, by omega⟩) (by omega)
  intro hz
  have hh : (Polynomial.bernoulli (n + 1)).eval (2 : ℚ)⁻¹ = _root_.bernoulli (n + 1) := by
    simpa [f, eval_comp, show (-1 / 2 : ℚ) + 1 = 2⁻¹ by norm_num, sub_eq_zero, Nat.cast_add_one,
      show (n : ℚ) + 1 ≠ 0 by positivity] using hz
  have hr := bernoulliFun_eval_half (n + 1)
  rw [bernoulliFun, show (2 : ℝ)⁻¹ = (algebraMap ℚ ℝ) (2 : ℚ)⁻¹ by norm_num, eval_map_apply, hh] at hr
  change (_root_.bernoulli (n + 1) : ℝ) = _ at hr
  have hb' : (_root_.bernoulli (n + 1) : ℝ) ≠ 0 := by exact_mod_cast hb
  have hp : (1 : ℝ) < 2 ^ (n + 1) := one_lt_pow₀ (by norm_num) (by omega)
  have hfactor : 2 / (2 : ℝ) ^ (n + 1) - 1 = 1 :=
    mul_right_cancel₀ hb' (by linarith [hr] :
      (2 / (2 : ℝ) ^ (n + 1) - 1) * (_root_.bernoulli (n + 1) : ℝ) =
        1 * (_root_.bernoulli (n + 1) : ℝ))
  field_simp at hfactor
  linarith

private theorem two_factor : f 2 * C (3 / 2) = f 1 * (X - C (-1 / 2)) := by
  apply Polynomial.funext
  intro x
  norm_num [f, Polynomial.bernoulli, Finset.sum_range_succ, Polynomial.eval_comp, Nat.choose]
  ring

private theorem two_odd_bound {m : ℕ} (hm : 1 < m) (ho : Odd m) : gcd (f 2) (f m) ∣ f 1 := by
  have hc : IsCoprime (f m) (X - C (-1 / 2)) := by
    rcases (irreducible_X_sub_C (-1 / 2 : ℚ)).isCoprime_or_dvd (f m) with hc | hd
    · exact hc.symm
    · exact (odd_half_ne_zero ho hm (dvd_iff_isRoot.mp hd)).elim
  exact (hc.of_isCoprime_of_dvd_left (gcd_dvd_right _ _)).dvd_of_dvd_mul_right
    (two_factor ▸ (gcd_dvd_left (f 2) (f m)).mul_right (C (3 / 2)))

theorem gcd_four_dvd_two (m : ℕ) (h : ((f m).map (algebraMap ℚ ℝ)).eval alpha ≠ 0) :
    gcd (f 4) (f m) ∣ f 2 := by
  have hc : IsCoprime quadratic (f m) := by
    rcases quadratic_irreducible.isCoprime_or_dvd (f m) with hc | hd
    · exact hc
    · obtain ⟨q, hq⟩ := hd
      exact (h (by rw [hq, Polynomial.map_mul, eval_mul, quadratic_alpha, zero_mul])).elim
  exact (hc.symm.of_isCoprime_of_dvd_left (gcd_dvd_right _ _)).dvd_of_dvd_mul_right
    (four_factor ▸ (gcd_dvd_left (f 4) (f m)).mul_right (C 5))

theorem gcd_four_bound (m : ℕ) (hm : 1 < m)
    (h : ((f m).map (algebraMap ℚ ℝ)).eval alpha ≠ 0) :
    gcd (f 4) (f m) ∣ (if Odd 4 ∧ Odd m then f 3 else if Even 4 ∧ Even m then f 2 else f 1) := by
  have hd := gcd_four_dvd_two m h
  rcases Nat.even_or_odd m with he | ho
  · simpa [show ¬ Odd (4 : ℕ) by decide, show Even (4 : ℕ) by decide, he] using hd
  · have hg : gcd (f 4) (f m) ∣ gcd (f 2) (f m) := dvd_gcd hd (gcd_dvd_right _ _)
    simpa [show ¬ Odd (4 : ℕ) by decide, show Even (4 : ℕ) by decide, Nat.not_even_iff_odd.mpr ho] using
      hg.trans (two_odd_bound hm ho)

/-- The remaining nonvanishing conditions imply the gcd upper bound for both index orders. -/
theorem min_four_bridge (h : ∀ m : ℕ, 6 ≤ m → ((f m).map (algebraMap ℚ ℝ)).eval alpha ≠ 0)
    (n m : ℕ) (hmin : min n m = 4) (hne : n ≠ m) :
    gcd (f n) (f m) ∣ (if Odd n ∧ Odd m then f 3 else if Even n ∧ Even m then f 2 else f 1) := by
  have root_ne (x : ℕ) (hx : 5 ≤ x) : ((f x).map (algebraMap ℚ ℝ)).eval alpha ≠ 0 := by
    by_cases hh : x = 5
    · simpa [hh] using five_at_alpha_ne_zero
    · exact h x (by omega)
  rcases le_total n m with hnm | hmn
  · have hn : n = 4 := by simpa [Nat.min_eq_left hnm] using hmin
    subst n
    exact gcd_four_bound m (by omega) (root_ne m (by omega))
  · have hm : m = 4 := by simpa [Nat.min_eq_right hmn] using hmin
    subst m
    simpa only [gcd_comm, and_comm] using gcd_four_bound n (by omega) (root_ne n (by omega))

noncomputable def beta : ℝ := (Real.sqrt 3 - 1) / 2

noncomputable def quadraticFive : ℚ[X] := C 2 * (X * (X + 1)) - 1

theorem beta_product : beta * (beta + 1) = 1 / 2 := by
  unfold beta
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

theorem beta_mem_window : beta ∈ Set.Icc (1 / 4 : ℝ) (3 / 8) := by
  have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hp := Real.sqrt_nonneg 3
  have hlo : 3 / 2 ≤ Real.sqrt 3 := by
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) (show (0 : ℝ) < 3 / 2 + Real.sqrt 3 by positivity)]
  have hhi : Real.sqrt 3 ≤ 7 / 4 := by
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) (show (0 : ℝ) < Real.sqrt 3 + 7 / 4 by positivity)]
  exact ⟨by dsimp [beta]; linarith, by dsimp [beta]; linarith⟩

theorem quadratic_five_beta : (quadraticFive.map (algebraMap ℚ ℝ)).eval beta = 0 := by
  norm_num [quadraticFive, beta_product]

theorem quadratic_five_irreducible : Irreducible quadraticFive := by
  have hdegree : quadraticFive.natDegree = 2 := by unfold quadraticFive; compute_degree!
  apply irreducible_of_degree_le_three_of_not_isRoot (by simp [hdegree])
  intro x hx
  have hx' : 2 * (x * (x + 1)) - 1 = 0 := by simpa [IsRoot, quadraticFive] using hx
  have hsq : (2 * x + 1) ^ 2 = 3 := by nlinarith
  have hsq' : (2 * (x : ℝ) + 1) ^ 2 = 3 := by exact_mod_cast hsq
  have hirr : Irrational (Real.sqrt 3) := irrational_sqrt_ofNat_iff.mpr (by decide +kernel)
  have habs : |2 * (x : ℝ) + 1| = Real.sqrt 3 := by rw [← Real.sqrt_sq_eq_abs, hsq']
  exact hirr.ne_rat (|2 * x + 1|) (by simpa using habs.symm)

theorem five_factor : f 5 * C 3 = f 3 * quadraticFive := by
  rw [five_form]
  apply Polynomial.funext
  intro x
  have hb4 : _root_.bernoulli 4 = -1 / 30 := by decide +kernel
  norm_num [f, quadraticFive, Polynomial.bernoulli, Finset.sum_range_succ, Polynomial.eval_comp, Nat.choose, hb4]
  ring

theorem six_form : f 6 = C (1 / 42) * (X * (X + 1)) * (C 2 * X + 1) *
    (C 3 * (X * (X + 1)) ^ 2 - C 3 * (X * (X + 1)) + 1) := by
  apply Polynomial.funext
  intro x
  have hb4 : _root_.bernoulli 4 = -1 / 30 := by decide +kernel
  have hb6 : _root_.bernoulli 6 = 1 / 42 := by decide +kernel
  norm_num [f, Polynomial.bernoulli, Finset.sum_range_succ, Polynomial.eval_comp, Nat.choose, hb4, hb6]
  ring

theorem six_at_beta : ((f 6).map (algebraMap ℚ ℝ)).eval beta = Real.sqrt 3 / 336 := by
  rw [six_form]
  norm_num [beta_product]
  unfold beta
  ring

theorem six_at_beta_ne_zero : ((f 6).map (algebraMap ℚ ℝ)).eval beta ≠ 0 := by
  rw [six_at_beta]
  exact ne_of_gt (by positivity)

private theorem coprime_linear {q : ℚ[X]} {r : ℚ} (h : q.eval r ≠ 0) : IsCoprime q (X - C r) := by
  rcases (irreducible_X_sub_C r).isCoprime_or_dvd q with hc | hd
  · exact hc.symm
  · exact (h (dvd_iff_isRoot.mp hd)).elim

/-- The simple endpoint roots for even indices are the remaining mixed-parity
case in the low-index proof of PR #85309. -/
private theorem three_even_bound {n : ℕ} (hn : 1 < n) (he : Even n) : gcd (f n) (f 3) ∣ f 1 := by
  let u : ℚ[X] := X * (X + 1)
  have one_form : f 1 = u * C (1 / 2) := by
    apply Polynomial.funext
    intro x
    norm_num [f, u, Polynomial.bernoulli, Finset.sum_range_succ, Polynomial.eval_comp, Nat.choose]
    ring
  have three_form : f 3 * C 4 = u * u := by
    apply Polynomial.funext
    intro x
    norm_num [f, u, Polynomial.bernoulli, Finset.sum_range_succ, Polynomial.eval_comp, Nat.choose]
    ring
  have ev (z : ℚ) (hz : z = 0 ∨ z = -1) : (f n).eval z = 0 := by
    rcases hz with rfl | rfl <;>
      simp [f, eval_comp, ← bernoulli_eq_bernoulli'_of_ne_one (show n + 1 ≠ 1 by omega)]
  have lin : IsCoprime (X : ℚ[X]) (X + 1) := by
    simpa using (isCoprime_X_sub_C_of_isUnit_sub (a := (0 : ℚ)) (b := -1) (by norm_num))
  obtain ⟨q, hq⟩ : u ∣ f n := lin.mul_dvd
    (by simpa using (dvd_iff_isRoot.mpr (ev 0 (Or.inl rfl))))
    (by simpa using (dvd_iff_isRoot.mpr (ev (-1) (Or.inr rfl))))
  have derivative_ne (z : ℚ) (hz : z = 0 ∨ z = -1) : (derivative (f n)).eval z ≠ 0 := by
    rcases hz with rfl | rfl <;>
      simp [f, derivative_comp, derivative_bernoulli_add_one, eval_comp,
        ← bernoulli_eq_bernoulli'_of_ne_one (show n ≠ 1 by omega),
        even_bernoulli_ne_zero he (by omega), show (n : ℚ) + 1 ≠ 0 by positivity]
  have q_ne (z : ℚ) (hz : z = 0 ∨ z = -1) : q.eval z ≠ 0 := by
    intro h
    apply derivative_ne z hz
    rw [hq, derivative_mul]
    rcases hz with rfl | rfl <;> simp [u, h]
  have hc : IsCoprime q u :=
    (show IsCoprime q X by simpa using coprime_linear (q_ne 0 (Or.inl rfl))).mul_right
      (show IsCoprime q (X + 1) by simpa using coprime_linear (q_ne (-1) (Or.inr rfl)))
  obtain ⟨s, t, hst⟩ := hc
  have d1 : gcd (f n) (f 3) ∣ u * q := hq ▸ gcd_dvd_left _ _
  have d2 : gcd (f n) (f 3) ∣ u * u := three_form ▸ (gcd_dvd_right (f n) (f 3)).mul_right (C 4)
  have hd : gcd (f n) (f 3) ∣ u := by
    have h := dvd_add (d1.mul_left s) (d2.mul_left t)
    convert h using 1
    linear_combination -u * hst
  rw [one_form]
  exact hd.mul_right _

theorem gcd_five_dvd_three (m : ℕ) (h : ((f m).map (algebraMap ℚ ℝ)).eval beta ≠ 0) :
    gcd (f 5) (f m) ∣ f 3 := by
  have hc : IsCoprime quadraticFive (f m) := by
    rcases quadratic_five_irreducible.isCoprime_or_dvd (f m) with hc | hd
    · exact hc
    · obtain ⟨q, hq⟩ := hd
      exact (h (by rw [hq, Polynomial.map_mul, eval_mul, quadratic_five_beta, zero_mul])).elim
  exact (hc.symm.of_isCoprime_of_dvd_left (gcd_dvd_right _ _)).dvd_of_dvd_mul_right
    (five_factor ▸ (gcd_dvd_left (f 5) (f m)).mul_right (C 3))

theorem gcd_five_bound (m : ℕ) (hm : 1 < m)
    (h : ((f m).map (algebraMap ℚ ℝ)).eval beta ≠ 0) :
    gcd (f 5) (f m) ∣ (if Odd 5 ∧ Odd m then f 3 else if Even 5 ∧ Even m then f 2 else f 1) := by
  have hd := gcd_five_dvd_three m h
  rcases Nat.even_or_odd m with he | ho
  · have hg : gcd (f 5) (f m) ∣ gcd (f m) (f 3) := dvd_gcd (gcd_dvd_right _ _) hd
    simpa [show ¬ Even (5 : ℕ) by decide, show Odd (5 : ℕ) by decide, Nat.not_odd_iff_even.mpr he] using
      hg.trans (three_even_bound hm he)
  · simpa [show Odd (5 : ℕ) by decide, ho] using hd

theorem min_five_bridge (h : ∀ m : ℕ, 7 ≤ m → ((f m).map (algebraMap ℚ ℝ)).eval beta ≠ 0)
    (n m : ℕ) (hmin : min n m = 5) (hne : n ≠ m) :
    gcd (f n) (f m) ∣ (if Odd n ∧ Odd m then f 3 else if Even n ∧ Even m then f 2 else f 1) := by
  have root_ne (x : ℕ) (hx : 6 ≤ x) : ((f x).map (algebraMap ℚ ℝ)).eval beta ≠ 0 := by
    by_cases hh : x = 6
    · simpa [hh] using six_at_beta_ne_zero
    · exact h x (by omega)
  rcases le_total n m with hnm | hmn
  · have hn : n = 5 := by simpa [Nat.min_eq_left hnm] using hmin
    subst n
    exact gcd_five_bound m (by omega) (root_ne m (by omega))
  · have hm : m = 5 := by simpa [Nat.min_eq_right hmn] using hmin
    subst m
    simpa only [gcd_comm, and_comm] using gcd_five_bound n (by omega) (root_ne n (by omega))

theorem min_four_or_five_bridge
    (ha : ∀ m : ℕ, 6 ≤ m → ((f m).map (algebraMap ℚ ℝ)).eval alpha ≠ 0)
    (hb : ∀ m : ℕ, 7 ≤ m → ((f m).map (algebraMap ℚ ℝ)).eval beta ≠ 0)
    (n m : ℕ) (hmin : min n m = 4 ∨ min n m = 5) (hne : n ≠ m) :
    gcd (f n) (f m) ∣ (if Odd n ∧ Odd m then f 3 else if Even n ∧ Even m then f 2 else f 1) := by
  rcases hmin with h | h
  · exact min_four_bridge ha n m h hne
  · exact min_five_bridge hb n m h hne

end FaulhaberFour

theorem OMA.solution : OMA.R_mse_5049175_R1_H2_R1_H2_R1.H1 := by
  intro n m hmin hne
  rcases hmin with hfour | hfive
  · refine FaulhaberFour.min_four_bridge ?_ n m hfour hne
    intro k hk
    have hx := FaulhaberFour.alpha_mem_window
    exact FaulhaberWindow.mapped_powerSum_nonzero k hk _ ⟨hx.1, by linarith [hx.2]⟩ (Or.inr hx.2)
  · refine FaulhaberFour.min_five_bridge ?_ n m hfive hne
    intro k hk
    exact FaulhaberWindow.mapped_powerSum_nonzero k (by omega) _ FaulhaberFour.beta_mem_window (Or.inl hk)
