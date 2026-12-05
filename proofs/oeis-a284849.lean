import OMAStatements.S_oeis_a284849
import Mathlib

-- Problem: A284849: Number of zeros strictly inside the unit circle of the Bernoulli polynomial B(n,x).
-- Upstream: formal-conjectures statements/oeis-a284849.lean:0 (declaration OMA.S_oeis_a284849.main)
-- Credit: @tmarkovich (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Polynomial Finset

namespace OMA.B284849

noncomputable def g (m : ℕ) : ℝ := -(2 * Real.pi) ^ m * (_root_.bernoulli m : ℝ) / (2 * m.factorial)

lemma g_even (k : ℕ) (hk : k ≠ 0) :
    |g (2 * k) - Real.cos (((2 * k : ℕ) : ℝ) * (Real.pi / 2))| ≤ 4 / 2 ^ (2 * k) := by
  have hz := hasSum_zeta_nat hk
  set Z : ℝ := (-1) ^ (k + 1) * 2 ^ (2 * k - 1) * Real.pi ^ (2 * k) * (_root_.bernoulli (2 * k) : ℝ) / (2 * k).factorial with hZ
  have h1 : 1 ≤ Z := by
    have := le_hasSum hz 1 (fun j _ => by positivity)
    simpa using this
  have h2 : Z ≤ (1 - 4 / 4 ^ k) + 4 / 4 ^ k * (Real.pi ^ 2 / 6) := by
    have hs1 : HasSum (fun n : ℕ => if n = 1 then (1 - 4 / 4 ^ k : ℝ) else 0) (1 - 4 / 4 ^ k) :=
      hasSum_ite_eq 1 _
    have hs2 := hasSum_zeta_two.mul_left (4 / 4 ^ k : ℝ)
    refine hasSum_le (fun n => ?_) hz (hs1.add hs2)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rcases Nat.lt_trichotomy n 1 with h | h | h
    · obtain rfl : n = 0 := by omega
      simp
    · subst h; simp
    · have hn : (2 : ℝ) ≤ n := by exact_mod_cast h
      rw [if_neg (by omega)]
      have : (4 : ℝ) ^ j ≤ (n : ℝ) ^ (2 * j) := by
        rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by nlinarith) j
      rw [Nat.succ_eq_add_one, pow_succ, mul_add, pow_add, mul_one, zero_add]
      have e : (4 : ℝ) / (4 ^ j * 4) * (1 / (n : ℝ) ^ 2) = 1 / (4 ^ j * (n : ℝ) ^ 2) := by
        field_simp
      rw [e]
      apply one_div_le_one_div_of_le (by positivity)
      exact mul_le_mul_of_nonneg_right this (by positivity)
  have hg : g (2 * k) = (-1) ^ k * Z := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rw [hZ, g, show 2 * j.succ - 1 = 2 * j + 1 by omega, mul_pow]
    have : ((-1 : ℝ)) ^ (j.succ) * (-1) ^ (j.succ + 1) = -1 := by
      rw [← pow_add, show j.succ + (j.succ + 1) = 2 * j.succ + 1 by ring, pow_succ, pow_mul]; simp
    have e2 : (2 : ℝ) ^ (2 * j.succ) = 2 * 2 ^ (2 * j + 1) := by
      rw [← pow_succ']; congr 1
    rw [e2]
    have hf : ((2 * j.succ).factorial : ℝ) ≠ 0 := by positivity
    rw [show (-1 : ℝ) ^ j.succ * ((-1) ^ (j.succ + 1) * 2 ^ (2 * j + 1) * Real.pi ^ (2 * j.succ) *
      (_root_.bernoulli (2 * j.succ) : ℝ) / ((2 * j.succ).factorial : ℝ)) =
      ((-1 : ℝ) ^ j.succ * (-1) ^ (j.succ + 1)) * (2 ^ (2 * j + 1) * Real.pi ^ (2 * j.succ) *
      (_root_.bernoulli (2 * j.succ) : ℝ) / ((2 * j.succ).factorial : ℝ)) by ring, this]
    field_simp
  have hc : Real.cos (((2 * k : ℕ) : ℝ) * (Real.pi / 2)) = (-1) ^ k := by
    rw [← Real.cos_nat_mul_pi]; congr 1; push_cast; ring
  rw [hg, hc, ← mul_sub_one, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (by linarith), pow_mul]
  have hpi : Real.pi ^ 2 / 6 ≤ 2 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have : (0 : ℝ) < 4 / 4 ^ k := by positivity
  rw [show (2 : ℝ) ^ 2 = 4 by norm_num]
  nlinarith

lemma g_bound (m : ℕ) : |g m - Real.cos ((m : ℝ) * (Real.pi / 2))| ≤ 4 / 2 ^ m := by
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · rcases eq_or_ne k 0 with rfl | hk
    · norm_num [g]
    · exact g_even k hk
  · have hc : Real.cos (((2 * k + 1 : ℕ) : ℝ) * (Real.pi / 2)) = 0 := by
      rw [Real.cos_eq_zero_iff]; exact ⟨k, by push_cast; ring⟩
    rw [hc, sub_zero]
    rcases eq_or_ne k 0 with rfl | hk
    · have : g 1 = Real.pi / 2 := by simp [g, _root_.bernoulli_one]; ring
      simp only [mul_zero, zero_add, this]
      rw [abs_of_pos (by positivity)]; nlinarith [Real.pi_lt_d2]
    · rw [g, bernoulli_eq_zero_of_odd ⟨k, rfl⟩ (by omega)]
      simp only [Rat.cast_zero, mul_zero, zero_div, abs_zero]
      positivity

lemma hasSum_cos (n : ℕ) (w : ℂ) :
    HasSum (fun k : ℕ => w ^ k / k.factorial * ((Real.cos (((n : ℝ) - k) * (Real.pi / 2)) : ℝ) : ℂ))
      (Complex.cos (w - n * (Real.pi / 2))) := by
  have e1 := (NormedSpace.expSeries_div_hasSum_exp (Complex.I * w)).mul_right
    (Complex.exp (-(n * (Real.pi / 2)) * Complex.I) / 2)
  have e2 := (NormedSpace.expSeries_div_hasSum_exp (-Complex.I * w)).mul_right
    (Complex.exp ((n * (Real.pi / 2)) * Complex.I) / 2)
  have e := e1.add e2
  rw [← Complex.exp_eq_exp_ℂ] at e
  have hcos : Complex.cos (w - n * (Real.pi / 2)) =
      Complex.exp (Complex.I * w) * (Complex.exp (-(n * (Real.pi / 2)) * Complex.I) / 2) +
      Complex.exp (-Complex.I * w) * (Complex.exp ((n * (Real.pi / 2)) * Complex.I) / 2) := by
    have h1 : Complex.exp ((w - n * (Real.pi / 2)) * Complex.I) =
        Complex.exp (Complex.I * w) * Complex.exp (-(n * (Real.pi / 2)) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; ring
    have h2 : Complex.exp (-(w - n * (Real.pi / 2)) * Complex.I) =
        Complex.exp (-Complex.I * w) * Complex.exp ((n * (Real.pi / 2)) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [Complex.cos, h1, h2]; ring
  rw [hcos]
  refine Eq.mpr (congrArg (fun f : ℕ → ℂ => HasSum f _) (funext fun k => ?_)) e
  have h1 : Complex.I ^ k = Complex.exp (k * (Real.pi / 2 * Complex.I)) := by
    rw [Complex.exp_nat_mul, Complex.exp_pi_div_two_mul_I]
  have h2 : (-Complex.I) ^ k = Complex.exp (k * (-(Real.pi / 2 * Complex.I))) := by
    rw [Complex.exp_nat_mul, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  rw [Complex.ofReal_cos, Complex.cos, mul_pow, mul_pow, h1, h2]
  have h3 : Complex.exp (((((n : ℝ) - k) * (Real.pi / 2) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (k * (-(Real.pi / 2 * Complex.I))) * Complex.exp ((n * (Real.pi / 2)) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have h4 : Complex.exp (-(((((n : ℝ) - k) * (Real.pi / 2) : ℝ) : ℂ)) * Complex.I) =
      Complex.exp (k * ((Real.pi / 2 * Complex.I))) * Complex.exp (-(n * (Real.pi / 2)) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [h3, h4]; ring

noncomputable def F (n : ℕ) (z : ℂ) : ℂ :=
  -(2 * Real.pi) ^ n / (2 * n.factorial) * ((Polynomial.bernoulli n).map (algebraMap ℚ ℂ)).eval z

lemma F_sum (n : ℕ) (z : ℂ) :
    F n z = ∑ k ∈ range (n + 1), (2 * Real.pi * z) ^ k / k.factorial * ((g (n - k) : ℝ) : ℂ) := by
  rw [F, Polynomial.bernoulli_def, Polynomial.map_sum, Polynomial.eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := by simpa [Nat.lt_succ_iff] using hk
  rw [Polynomial.map_monomial, Polynomial.eval_monomial, g]
  have hc : ((n.choose k : ℕ) : ℂ) = n.factorial / (k.factorial * (n - k).factorial) := by
    rw [Nat.cast_choose ℂ hk']
  have hp : (2 * (Real.pi : ℂ)) ^ n = (2 * Real.pi) ^ k * (2 * Real.pi) ^ (n - k) := by
    rw [← pow_add]; congr 1; omega
  have f1 : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have f2 : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have f3 : ((n - k).factorial : ℂ) ≠ 0 := by exact_mod_cast (n - k).factorial_ne_zero
  simp only [map_mul, map_natCast, eq_ratCast, hc, hp, mul_pow]
  push_cast
  field_simp

lemma F_approx (n : ℕ) (z : ℂ) :
    ‖F n z - Complex.cos (2 * Real.pi * z - n * (Real.pi / 2))‖ ≤ 4 / 2 ^ n * Real.exp (2 * ‖2 * Real.pi * z‖) := by
  set w := 2 * Real.pi * z with hw
  have hF : HasSum (fun k : ℕ => if k ∈ range (n + 1) then w ^ k / k.factorial * ((g (n - k) : ℝ) : ℂ) else 0) (F n z) := by
    rw [F_sum]
    have : HasSum _ _ := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ) (f := fun k : ℕ => if k ∈ range (n + 1) then w ^ k / k.factorial * ((g (n - k) : ℝ) : ℂ) else 0)
      (s := range (n + 1)) (fun b hb => by simp only [if_neg hb])
    convert this using 1
    exact Finset.sum_congr rfl fun k hk => by rw [if_pos hk]
  have hb := (NormedSpace.expSeries_div_hasSum_exp (2 * ‖w‖)).mul_left (4 / 2 ^ n : ℝ)
  rw [← Real.exp_eq_exp_ℝ] at hb
  refine (hF.sub (hasSum_cos n w)).norm_le_of_bounded hb fun k => ?_
  by_cases hk : k ∈ range (n + 1)
  · have hk' : k ≤ n := by simpa [Nat.lt_succ_iff] using hk
    rw [if_pos hk, ← mul_sub, ← Complex.ofReal_sub, norm_mul, norm_div, norm_pow, Complex.norm_natCast,
      Complex.norm_real, Real.norm_eq_abs]
    have := g_bound (n - k)
    rw [Nat.cast_sub hk'] at this
    have e : (4 : ℝ) / 2 ^ n * ((2 * ‖w‖) ^ k / k.factorial) = ‖w‖ ^ k / k.factorial * (4 / 2 ^ (n - k)) := by
      have : (2 : ℝ) ^ n = 2 ^ k * 2 ^ (n - k) := by rw [← pow_add]; congr 1; omega
      rw [this, mul_pow]; field_simp
    rw [e]; gcongr
  · have hk' : n ≤ k := by simp at hk; omega
    rw [if_neg hk, zero_sub, norm_neg, norm_mul, norm_div, norm_pow, Complex.norm_natCast,
      Complex.norm_real, Real.norm_eq_abs]
    have h2 : (2 : ℝ) ^ n ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk'
    have e : (4 : ℝ) / 2 ^ n * ((2 * ‖w‖) ^ k / k.factorial) = ‖w‖ ^ k / k.factorial * (4 * (2 ^ k / 2 ^ n)) := by
      rw [mul_pow]; field_simp
    rw [e]
    have h3 : (1 : ℝ) ≤ 2 ^ k / 2 ^ n := by rwa [le_div_iff₀ (by positivity), one_mul]
    gcongr
    linarith [Real.abs_cos_le_one (((n : ℝ) - k) * (Real.pi / 2))]


lemma csin_shift (x : ℂ) (m : ℤ) : Complex.sin (x + m * Real.pi) = (-1) ^ m * Complex.sin x := by
  have h1 : Complex.sin (m * Real.pi) = 0 := by
    rw [show (m * Real.pi : ℂ) = ((m * Real.pi : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_sin, Real.sin_int_mul_pi]
    rfl
  have h2 : Complex.cos (m * Real.pi) = (-1) ^ m := by
    rw [show (m * Real.pi : ℂ) = ((m * Real.pi : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cos, Real.cos_int_mul_pi]
    push_cast; rfl
  rw [Complex.sin_add, h1, h2]; ring

lemma ccos_shift (x : ℂ) (m : ℤ) : Complex.cos (x + m * Real.pi) = (-1) ^ m * Complex.cos x := by
  have h1 : Complex.sin (m * Real.pi) = 0 := by
    rw [show (m * Real.pi : ℂ) = ((m * Real.pi : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_sin, Real.sin_int_mul_pi]
    rfl
  have h2 : Complex.cos (m * Real.pi) = (-1) ^ m := by
    rw [show (m * Real.pi : ℂ) = ((m * Real.pi : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cos, Real.cos_int_mul_pi]
    push_cast; rfl
  rw [Complex.cos_add, h1, h2]; ring

lemma F_close (n : ℕ) (hn : 63 ≤ n) (z : ℂ) (hz : ‖z‖ ≤ 11 / 10) :
    ‖F n z - Complex.cos (2 * Real.pi * z - n * (Real.pi / 2))‖ ≤ 1 / 1000 := by
  refine (F_approx n z).trans ?_
  have h1 : 2 * ‖2 * Real.pi * z‖ ≤ 14 := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    norm_num
    nlinarith [Real.pi_lt_d2, Real.pi_pos, norm_nonneg z]
  have h2 : Real.exp (2 * ‖2 * Real.pi * z‖) ≤ 3 ^ 14 := by
    calc _ ≤ Real.exp 14 := Real.exp_le_exp.mpr h1
      _ = Real.exp 1 ^ 14 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ 3 ^ 14 := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 14
  have h3 : (2 : ℝ) ^ 63 ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
  calc (4 : ℝ) / 2 ^ n * Real.exp (2 * ‖2 * Real.pi * z‖) ≤ 4 / 2 ^ 63 * 3 ^ 14 := by gcongr
    _ ≤ 1 / 1000 := by norm_num

lemma small_sin (t : ℂ) (ha : |t.re| ≤ Real.pi / 2) (h : ‖Complex.sin t‖ ≤ 1 / 1000) : ‖t‖ ≤ 1 / 100 := by
  have hs := Complex.sin_eq t
  have hs' : Complex.sin t = ((Real.sin t.re * Real.cosh t.im : ℝ) : ℂ) +
      ((Real.cos t.re * Real.sinh t.im : ℝ) : ℂ) * Complex.I := by
    rw [hs]; push_cast; rfl
  have hre : (Complex.sin t).re = Real.sin t.re * Real.cosh t.im := by
    rw [hs']
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have him : (Complex.sin t).im = Real.cos t.re * Real.sinh t.im := by
    rw [hs']
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have h1 := (Complex.abs_re_le_norm (Complex.sin t)).trans h
  have h2 := (Complex.abs_im_le_norm (Complex.sin t)).trans h
  rw [hre, abs_mul, abs_of_pos (Real.cosh_pos _)] at h1
  rw [him, abs_mul] at h2
  have h3 : |Real.sin t.re| ≤ 1 / 1000 := by
    nlinarith [Real.one_le_cosh t.im, abs_nonneg (Real.sin t.re)]
  have h4 := Real.mul_abs_le_abs_sin ha
  have h5 : |t.re| ≤ 2 / 1000 := by
    have : 2 / Real.pi * |t.re| * Real.pi = 2 * |t.re| := by field_simp
    nlinarith [Real.pi_lt_d2, Real.pi_pos, abs_nonneg t.re]
  have h6 : 1 / 2 ≤ Real.cos t.re := by
    have := Real.one_sub_sq_div_two_le_cos (x := t.re)
    nlinarith [abs_nonneg t.re, sq_abs t.re]
  have h7 : |Real.sinh t.im| ≤ 2 / 1000 := by
    rw [abs_of_pos (by linarith)] at h2
    nlinarith [abs_nonneg (Real.sinh t.im)]
  have h8 : |t.im| ≤ 2 / 1000 := by
    refine le_trans ?_ h7
    rw [Real.abs_sinh]
    exact Real.self_le_sinh_iff.mpr (abs_nonneg _)
  linarith [Complex.norm_le_abs_re_add_abs_im t]

lemma localize (n : ℕ) (z : ℂ) (h : ‖Complex.cos (2 * Real.pi * z - n * (Real.pi / 2))‖ ≤ 1 / 1000) :
    ∃ m : ℤ, ‖z - (((n : ℤ) + 1 + 2 * m : ℤ) : ℂ) / 4‖ ≤ 1 / 100 := by
  set u : ℂ := 2 * Real.pi * z - n * (Real.pi / 2) with hu
  set j : ℤ := round ((u.re - Real.pi / 2) / Real.pi) with hj
  refine ⟨j, ?_⟩
  set t : ℂ := u - Real.pi / 2 - j * Real.pi with ht
  have hre : t.re = u.re - Real.pi / 2 - j * Real.pi := by
    rw [ht, show ((Real.pi : ℂ) / 2) = ((Real.pi / 2 : ℝ) : ℂ) by push_cast; ring,
      show ((j : ℂ) * Real.pi) = (((j : ℝ) * Real.pi : ℝ) : ℂ) by push_cast; ring]
    rw [Complex.sub_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re]
  have ha : |t.re| ≤ Real.pi / 2 := by
    have h1 := abs_sub_round ((u.re - Real.pi / 2) / Real.pi)
    rw [← hj] at h1
    have : t.re = ((u.re - Real.pi / 2) / Real.pi - j) * Real.pi := by
      rw [hre]; field_simp
    rw [this, abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos]
  have hsin : ‖Complex.sin t‖ = ‖Complex.cos u‖ := by
    have : u = t + j * Real.pi + Real.pi / 2 := by rw [ht]; ring
    rw [this, Complex.cos_add_pi_div_two, norm_neg, csin_shift, norm_mul, norm_zpow]
    simp
  have h3 := small_sin t ha (hsin ▸ h)
  have h4 : z - (((n : ℤ) + 1 + 2 * j : ℤ) : ℂ) / 4 = t / (2 * Real.pi) := by
    have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    rw [ht, hu]; push_cast; field_simp; ring
  rw [h4, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
    Complex.norm_ofNat, div_le_iff₀ (by positivity)]
  nlinarith [Real.pi_gt_three]

lemma F_deriv (n : ℕ) (hn : 1 ≤ n) (z : ℂ) : HasDerivAt (F n) (2 * Real.pi * F (n - 1) z) z := by
  have h := (((Polynomial.bernoulli n).map (algebraMap ℚ ℂ)).hasDerivAt z).const_mul
    (-(2 * Real.pi : ℂ) ^ n / (2 * n.factorial))
  refine h.congr_deriv ?_
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Polynomial.derivative_map, Polynomial.derivative_bernoulli, F, Polynomial.map_mul, Polynomial.eval_mul,
    Nat.add_sub_cancel, Nat.factorial_succ, pow_succ]
  have f1 : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have f2 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast k.succ_ne_zero
  simp
  field_simp

lemma cos_near (v : ℂ) (hv : ‖v‖ ≤ 1 / 10) : ‖Complex.cos v - 1‖ ≤ 1 / 100 := by
  have h1 := Complex.norm_exp_sub_one_sub_id_le (x := v * Complex.I) (by simp; linarith)
  have h2 := Complex.norm_exp_sub_one_sub_id_le (x := -v * Complex.I) (by simp; linarith)
  have e : Complex.cos v - 1 = ((Complex.exp (v * Complex.I) - 1 - v * Complex.I) +
      (Complex.exp (-v * Complex.I) - 1 - -v * Complex.I)) / 2 := by
    rw [Complex.cos]; ring
  rw [e, norm_div]
  have h3 := norm_add_le (Complex.exp (v * Complex.I) - 1 - v * Complex.I)
    (Complex.exp (-v * Complex.I) - 1 - -v * Complex.I)
  simp only [norm_mul, norm_neg, Complex.norm_I, mul_one] at h1 h2
  rw [Complex.norm_ofNat, div_le_iff₀ (by norm_num)]
  nlinarith [norm_nonneg v]

/-- near a zero of the cosine, `F (n-1)` is close to a sign -/
lemma F_pred (n : ℕ) (hn : 64 ≤ n) (m : ℤ) (hq : |(n : ℤ) + 1 + 2 * m| ≤ 4) (z : ℂ)
    (hz : ‖z - (((n : ℤ) + 1 + 2 * m : ℤ) : ℂ) / 4‖ ≤ 1 / 100) :
    ‖F (n - 1) z - (-1 : ℂ) ^ (m + 1)‖ ≤ 1 / 2 := by
  set c : ℂ := (((n : ℤ) + 1 + 2 * m : ℤ) : ℂ) / 4 with hc
  have hcn : ‖c‖ ≤ 1 := by
    rw [hc, norm_div, Complex.norm_intCast, Complex.norm_ofNat, div_le_one (by norm_num)]
    exact_mod_cast hq
  have hzn : ‖z‖ ≤ 11 / 10 := by
    have := norm_add_le (z - c) c
    rw [sub_add_cancel] at this; linarith
  have h1 := F_close (n - 1) (by omega) z hzn
  have h2 : Complex.cos (2 * Real.pi * z - ((n - 1 : ℕ) : ℂ) * (Real.pi / 2)) =
      (-1) ^ (m + 1) * Complex.cos (2 * Real.pi * (z - c)) := by
    rw [← ccos_shift]
    congr 1
    rw [hc, Nat.cast_sub (by omega)]; push_cast; ring
  have h3 : ‖Complex.cos (2 * Real.pi * (z - c)) - 1‖ ≤ 1 / 100 := by
    apply cos_near
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_ofNat]
    nlinarith [Real.pi_lt_d2, Real.pi_pos, norm_nonneg (z - c)]
  have e : F (n - 1) z - (-1 : ℂ) ^ (m + 1) =
      (F (n - 1) z - Complex.cos (2 * Real.pi * z - ((n - 1 : ℕ) : ℂ) * (Real.pi / 2))) +
      (-1) ^ (m + 1) * (Complex.cos (2 * Real.pi * (z - c)) - 1) := by rw [h2]; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]
  linarith

lemma F_inj (n : ℕ) (hn : 64 ≤ n) (m : ℤ) (hq : |(n : ℤ) + 1 + 2 * m| ≤ 4) (z₁ z₂ : ℂ)
    (h1 : ‖z₁ - (((n : ℤ) + 1 + 2 * m : ℤ) : ℂ) / 4‖ ≤ 1 / 100)
    (h2 : ‖z₂ - (((n : ℤ) + 1 + 2 * m : ℤ) : ℂ) / 4‖ ≤ 1 / 100)
    (hF : F n z₁ = F n z₂) : z₁ = z₂ := by
  set c : ℂ := (((n : ℤ) + 1 + 2 * m : ℤ) : ℂ) / 4 with hc
  have key := (convex_closedBall c (1 / 100)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (𝕜 := ℂ) (f := fun z => F n z - (2 * Real.pi * (-1 : ℂ) ^ (m + 1)) * z)
    (f' := fun z => 2 * Real.pi * F (n - 1) z - (2 * Real.pi * (-1 : ℂ) ^ (m + 1)) * 1) (C := Real.pi)
    (x := z₂) (y := z₁)
    (fun z _ => ((F_deriv n (by omega) z).sub ((hasDerivAt_id z).const_mul _)).hasDerivWithinAt)
    (fun z hz => by
      have := F_pred n hn m hq z (by rwa [mem_closedBall_iff_norm] at hz)
      rw [mul_one, ← mul_sub, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos, Complex.norm_ofNat]
      nlinarith [Real.pi_pos])
    (by rwa [mem_closedBall_iff_norm]) (by rwa [mem_closedBall_iff_norm])
  have e : F n z₁ - (2 * Real.pi * (-1 : ℂ) ^ (m + 1)) * z₁ - (F n z₂ - (2 * Real.pi * (-1 : ℂ) ^ (m + 1)) * z₂)
      = -((2 * Real.pi * (-1 : ℂ) ^ (m + 1)) * (z₁ - z₂)) := by rw [hF]; ring
  rw [e, norm_neg, norm_mul, norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_ofNat] at key
  have : ‖z₁ - z₂‖ ≤ 0 := by nlinarith [Real.pi_pos, norm_nonneg (z₁ - z₂)]
  exact sub_eq_zero.mp (norm_le_zero_iff.mp this)

noncomputable def G (n : ℕ) (x : ℝ) : ℝ :=
  -(2 * Real.pi) ^ n / (2 * n.factorial) * ((Polynomial.bernoulli n).map (algebraMap ℚ ℝ)).eval x

lemma F_ofReal (n : ℕ) (x : ℝ) : F n (x : ℂ) = ((G n x : ℝ) : ℂ) := by
  have : ((Polynomial.bernoulli n).map (algebraMap ℚ ℂ)).eval (x : ℂ) =
      ((((Polynomial.bernoulli n).map (algebraMap ℚ ℝ)).eval x : ℝ) : ℂ) := by
    rw [Polynomial.eval_map, Polynomial.eval_map, ← Complex.ofRealHom_eq_coe, ← Complex.ofRealHom_eq_coe, Polynomial.hom_eval₂]
    congr 1
  rw [F, G, this]; push_cast; ring

lemma G_cont (n : ℕ) : Continuous (G n) := by
  unfold G
  exact continuous_const.mul (Polynomial.continuous _)

lemma G_close (n : ℕ) (hn : 63 ≤ n) (x : ℝ) (hx : |x| ≤ 11 / 10) :
    |G n x - Real.cos (2 * Real.pi * x - n * (Real.pi / 2))| ≤ 1 / 1000 := by
  have h := F_close n hn (x : ℂ) (by rwa [Complex.norm_real])
  rw [F_ofReal, show (2 * Real.pi * (x : ℂ) - n * (Real.pi / 2)) =
    ((2 * Real.pi * x - n * (Real.pi / 2) : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cos,
    ← Complex.ofReal_sub, Complex.norm_real] at h
  exact h

lemma G_signs (n : ℕ) (hn : 63 ≤ n) (m : ℤ) (hq : |(n : ℤ) + 1 + 2 * m| ≤ 4) :
    0 < (-1 : ℝ) ^ m * G n ((((n : ℤ) + 1 + 2 * m : ℤ) : ℝ) / 4 - 1 / 100) ∧
    (-1 : ℝ) ^ m * G n ((((n : ℤ) + 1 + 2 * m : ℤ) : ℝ) / 4 + 1 / 100) < 0 := by
  set c : ℝ := (((n : ℤ) + 1 + 2 * m : ℤ) : ℝ) / 4 with hc
  have hcn : |c| ≤ 1 := by
    rw [hc, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), div_le_one (by norm_num)]
    exact_mod_cast hq
  obtain ⟨c1, c2⟩ := abs_le.mp hcn
  have hs : 4 / 100 ≤ Real.sin (2 * Real.pi / 100) := by
    have := Real.mul_le_sin (x := 2 * Real.pi / 100) (by positivity) (by nlinarith [Real.pi_pos])
    refine le_trans (le_of_eq ?_) this
    field_simp; norm_num
  have e1 : Real.cos (2 * Real.pi * (c - 1 / 100) - n * (Real.pi / 2)) = (-1) ^ m * Real.sin (2 * Real.pi / 100) := by
    rw [show 2 * Real.pi * (c - 1 / 100) - n * (Real.pi / 2) = (Real.pi / 2 - 2 * Real.pi / 100) + m * Real.pi by
      rw [hc]; push_cast; ring, Real.cos_add_int_mul_pi, Real.cos_pi_div_two_sub]
  have e2 : Real.cos (2 * Real.pi * (c + 1 / 100) - n * (Real.pi / 2)) = -((-1) ^ m * Real.sin (2 * Real.pi / 100)) := by
    rw [show 2 * Real.pi * (c + 1 / 100) - n * (Real.pi / 2) = (2 * Real.pi / 100 + Real.pi / 2) + m * Real.pi by
      rw [hc]; push_cast; ring, Real.cos_add_int_mul_pi, Real.cos_add_pi_div_two]; ring
  have g1 := abs_le.mp (G_close n hn (c - 1 / 100) (abs_le.mpr ⟨by linarith, by linarith⟩))
  have g2 := abs_le.mp (G_close n hn (c + 1 / 100) (abs_le.mpr ⟨by linarith, by linarith⟩))
  rw [e1] at g1
  rw [e2] at g2
  rcases Int.even_or_odd m with h | h
  · rw [h.neg_one_zpow] at *
    constructor <;> linarith [g1.1, g2.2]
  · rw [h.neg_one_zpow] at *
    constructor <;> linarith [g1.2, g2.1]

lemma exists_root (n : ℕ) (hn : 63 ≤ n) (m : ℤ) (hq : |(n : ℤ) + 1 + 2 * m| ≤ 4) :
    ∃ r : ℝ, |r - (((n : ℤ) + 1 + 2 * m : ℤ) : ℝ) / 4| ≤ 1 / 100 ∧ G n r = 0 := by
  obtain ⟨h1, h2⟩ := G_signs n hn m hq
  set c : ℝ := (((n : ℤ) + 1 + 2 * m : ℤ) : ℝ) / 4
  have hcont : ContinuousOn (fun x => (-1 : ℝ) ^ m * G n x) (Set.Icc (c - 1 / 100) (c + 1 / 100)) :=
    (continuous_const.mul (G_cont n)).continuousOn
  obtain ⟨r, hr, h0⟩ := intermediate_value_Icc' (by linarith) hcont ⟨h2.le, h1.le⟩
  refine ⟨r, abs_le.mpr ⟨by linarith [hr.1], by linarith [hr.2]⟩, ?_⟩
  rcases mul_eq_zero.mp h0 with h | h
  · exact absurd h (zpow_ne_zero _ (by norm_num))
  · exact h

lemma G_neg_one (n : ℕ) (hn : 63 ≤ n) (ho : Odd n) : 0 < G n (-1) := by
  have h := Polynomial.bernoulli_eval_one_add n (-1)
  have h0 : (Polynomial.bernoulli n).eval (-1 : ℚ) = -n := by
    rw [add_neg_cancel, Polynomial.bernoulli_eval_zero, bernoulli_eq_zero_of_odd ho (by omega),
      Even.neg_one_pow (by obtain ⟨k, rfl⟩ := ho; exact ⟨k, by omega⟩)] at h
    linarith
  have : ((Polynomial.bernoulli n).map (algebraMap ℚ ℝ)).eval (-1 : ℝ) = -n := by
    have h2 := Polynomial.eval_intCast_map (algebraMap ℚ ℝ) (Polynomial.bernoulli n) (-1)
    push_cast at h2
    rw [h2, h0]; simp
  have hnp : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [G, this, neg_div, neg_mul_neg]
  positivity

lemma root_neg_one (n : ℕ) (hn : 63 ≤ n) (ho : Odd n) :
    ∃ r : ℝ, |r - (-1)| ≤ 1 / 100 ∧ G n r = 0 ∧ (n % 4 = 1 → r < -1) ∧ (n % 4 = 3 → -1 < r) := by
  have hp := G_neg_one n hn ho
  obtain ⟨k, hk⟩ := ho
  have hq : ((n : ℤ) + 1 + 2 * (-(k : ℤ) - 3)) = -4 := by rw [hk]; push_cast; ring
  obtain ⟨h1, h2⟩ := G_signs n hn (-(k : ℤ) - 3) (by rw [hq]; norm_num)
  rw [hq] at h1 h2
  rcases Nat.even_or_odd k with he | ho'
  · have hz : (-1 : ℝ) ^ (-(k : ℤ) - 3) = -1 := by
      apply Odd.neg_one_zpow
      obtain ⟨j, rfl⟩ := he
      exact ⟨-(j : ℤ) - 2, by push_cast; ring⟩
    rw [hz] at h1
    obtain ⟨r, hr, h0⟩ := intermediate_value_Icc (f := G n)
      (show ((-4 : ℤ) : ℝ) / 4 - 1 / 100 ≤ -1 by norm_num) (G_cont n).continuousOn ⟨(by linarith : _ ≤ (0:ℝ)), hp.le⟩
    have hne : r ≠ -1 := by rintro rfl; linarith
    refine ⟨r, abs_le.mpr ⟨?_, ?_⟩, h0, fun _ => lt_of_le_of_ne hr.2 hne, fun h => ?_⟩
    · have := hr.1; push_cast at this; linarith
    · linarith [hr.2]
    · obtain ⟨j, rfl⟩ := he; omega
  · have hz : (-1 : ℝ) ^ (-(k : ℤ) - 3) = 1 := by
      apply Even.neg_one_zpow
      obtain ⟨j, rfl⟩ := ho'
      exact ⟨-(j : ℤ) - 2, by push_cast; ring⟩
    rw [hz] at h2
    obtain ⟨r, hr, h0⟩ := intermediate_value_Icc' (f := G n)
      (show (-1 : ℝ) ≤ ((-4 : ℤ) : ℝ) / 4 + 1 / 100 by norm_num) (G_cont n).continuousOn ⟨(by linarith : _ ≤ (0:ℝ)), hp.le⟩
    have hne : r ≠ -1 := by rintro rfl; linarith
    refine ⟨r, abs_le.mpr ⟨?_, ?_⟩, h0, fun h => ?_, fun _ => lt_of_le_of_ne hr.1 (Ne.symm hne)⟩
    · linarith [hr.1]
    · have := hr.2; push_cast at this; linarith
    · obtain ⟨j, rfl⟩ := ho'; omega

lemma F_one (n : ℕ) (hn : 63 ≤ n) (ho : Odd n) : F n 1 = 0 := by
  have h2 := Polynomial.eval_intCast_map (algebraMap ℚ ℂ) (Polynomial.bernoulli n) 1
  push_cast at h2
  rw [F, h2, Polynomial.bernoulli_eval_one, bernoulli'_eq_zero_of_odd ho (by omega)]
  simp

/-- the real zero of `F n` next to `q / 4` -/
lemma rho (n : ℕ) (hn : 64 ≤ n) (q : ℤ) (hq : |q| ≤ 4) (hp : (q - n) % 2 = 1) :
    ∃ r : ℝ, |r - (q : ℝ) / 4| ≤ 1 / 100 ∧ F n (r : ℂ) = 0 ∧
      ∀ z : ℂ, ‖z - (q : ℂ) / 4‖ ≤ 1 / 100 → F n z = 0 → z = r := by
  obtain ⟨m, hm⟩ : ∃ m : ℤ, q = (n : ℤ) + 1 + 2 * m := ⟨(q - n - 1) / 2, by omega⟩
  subst hm
  obtain ⟨r, hr, h0⟩ := exists_root n (by omega) m hq
  have hF : F n (r : ℂ) = 0 := by rw [F_ofReal, h0]; rfl
  refine ⟨r, hr, hF, fun z hz hz0 => F_inj n hn m hq z r hz ?_ (hz0.trans hF.symm)⟩
  rw [show (r : ℂ) - (((n : ℤ) + 1 + 2 * m : ℤ) : ℂ) / 4 =
    ((r - (((n : ℤ) + 1 + 2 * m : ℤ) : ℝ) / 4 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real]
  exact hr

lemma locate (n : ℕ) (hn : 64 ≤ n) (z : ℂ) (hz : ‖z‖ < 1) (h0 : F n z = 0) :
    ∃ q : ℤ, |q| ≤ 4 ∧ (q - n) % 2 = 1 ∧ ‖z - (q : ℂ) / 4‖ ≤ 1 / 100 := by
  have h := F_close n (by omega) z (by linarith)
  rw [h0, zero_sub, norm_neg] at h
  obtain ⟨m, hm⟩ := localize n z h
  refine ⟨_, ?_, by omega, hm⟩
  set q : ℤ := (n : ℤ) + 1 + 2 * m
  have h1 : ‖(q : ℂ) / 4‖ < 102 / 100 := by
    have := norm_sub_le z (z - (q : ℂ) / 4)
    rw [sub_sub_cancel] at this; linarith
  rw [norm_div, Complex.norm_intCast, Complex.norm_ofNat, div_lt_iff₀ (by norm_num)] at h1
  have : ((|q| : ℤ) : ℝ) < ((5 : ℤ) : ℝ) := by push_cast; linarith
  have := Int.cast_lt.mp this
  omega

lemma F_zero_iff (n : ℕ) (z : ℂ) :
    F n z = 0 ↔ ((Polynomial.bernoulli n).map (algebraMap ℚ ℂ)).eval z = 0 := by
  have f1 : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [F, mul_eq_zero, or_iff_right]
  exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (mul_ne_zero two_ne_zero hp))) (mul_ne_zero two_ne_zero f1)

lemma count (n : ℕ) (hn : 64 ≤ n) (Q : Finset ℤ)
    (hQ : ∀ q ∈ Q, |q| ≤ 4 ∧ (q - n) % 2 = 1)
    (h1 : ∀ q ∈ Q, ∀ z : ℂ, ‖z - (q : ℂ) / 4‖ ≤ 1 / 100 → F n z = 0 → ‖z‖ < 1)
    (h2 : ∀ q : ℤ, |q| ≤ 4 → (q - n) % 2 = 1 → q ∉ Q →
      ∀ z : ℂ, ‖z - (q : ℂ) / 4‖ ≤ 1 / 100 → F n z = 0 → ¬ ‖z‖ < 1) :
    (((Polynomial.bernoulli n).map (algebraMap ℚ ℂ)).roots.filter fun z => ‖z‖ < 1).card = Q.card := by
  classical
  set p := (Polynomial.bernoulli n).map (algebraMap ℚ ℂ) with hp
  have hp0 : p ≠ 0 := by
    intro h
    obtain ⟨r, hr, h0, hu⟩ := rho n hn (if n % 2 = 0 then 1 else 0) (by split_ifs <;> norm_num) (by split_ifs <;> omega)
    have hall : ∀ z, F n z = 0 := fun z => by rw [F_zero_iff, ← hp, h]; simp
    set c : ℂ := ((if n % 2 = 0 then 1 else 0 : ℤ) : ℂ) / 4
    have a1 := hu c (by simp [c]) (hall _)
    have a2 := hu (c + 1 / 100) (by simp [c]) (hall _)
    rw [← a1] at a2
    norm_num at a2
  have hR : ∀ q : ℤ, ∃ r : ℂ, q ∈ Q → ‖r - (q : ℂ) / 4‖ ≤ 1 / 100 ∧ F n r = 0 ∧
      ∀ z : ℂ, ‖z - (q : ℂ) / 4‖ ≤ 1 / 100 → F n z = 0 → z = r := by
    intro q
    by_cases hq : q ∈ Q
    · obtain ⟨r, hr, h0, hu⟩ := rho n hn q (hQ q hq).1 (hQ q hq).2
      refine ⟨r, fun _ => ⟨?_, h0, hu⟩⟩
      rw [show (r : ℂ) - (q : ℂ) / 4 = ((r - (q : ℝ) / 4 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real]
      exact hr
    · exact ⟨0, fun h => absurd h hq⟩
  choose R hR using hR
  have hnd : (p.roots.filter fun z => ‖z‖ < 1).Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro z
    by_cases hz : ‖z‖ < 1
    · rw [Multiset.count_filter, if_pos hz, Polynomial.count_roots]
      by_contra hlt
      push Not at hlt
      have hd := (Polynomial.one_lt_rootMultiplicity_iff_isRoot hp0).mp hlt
      have h0 : F n z = 0 := (F_zero_iff n z).mpr hd.1
      obtain ⟨q, hq, hpar, hzq⟩ := locate n hn z hz h0
      obtain ⟨m, hm⟩ : ∃ m : ℤ, q = (n : ℤ) + 1 + 2 * m := ⟨(q - n - 1) / 2, by omega⟩
      subst hm
      have hpred := F_pred n hn m hq z hzq
      have hd0 : F (n - 1) z = 0 := by
        rw [F_zero_iff]
        have := hd.2
        rw [hp, Polynomial.IsRoot, Polynomial.derivative_map, Polynomial.derivative_bernoulli, Polynomial.map_mul,
          Polynomial.eval_mul] at this
        rcases mul_eq_zero.mp this with h | h
        · simp at h; omega
        · exact h
      rw [hd0, zero_sub, norm_neg, norm_zpow, norm_neg, norm_one, one_zpow] at hpred
      norm_num at hpred
    · rw [Multiset.count_filter, if_neg hz]; exact zero_le_one
  have hset : (p.roots.filter fun z => ‖z‖ < 1).toFinset = Q.image R := by
    ext z
    rw [Multiset.mem_toFinset, Multiset.mem_filter, Polynomial.mem_roots hp0, Polynomial.IsRoot, hp, ← F_zero_iff,
      Finset.mem_image]
    constructor
    · rintro ⟨h0, hz⟩
      obtain ⟨q, hq, hpar, hzq⟩ := locate n hn z hz h0
      by_cases hqQ : q ∈ Q
      · exact ⟨q, hqQ, ((hR q hqQ).2.2 z hzq h0).symm⟩
      · exact absurd hz (h2 q hq hpar hqQ z hzq h0)
    · rintro ⟨q, hq, rfl⟩
      exact ⟨(hR q hq).2.1, h1 q hq _ (hR q hq).1 (hR q hq).2.1⟩
  rw [← Multiset.toFinset_card_of_nodup hnd, hset]
  apply Finset.card_image_of_injOn
  intro q hq q' hq' he
  have a1 := (hR q hq).1
  have a2 := (hR q' hq').1
  have he : R q = R q' := he
  rw [he] at a1
  have a3 : ‖((q : ℂ) - q') / 4‖ ≤ 2 / 100 := by
    have := norm_sub_le (R q' - (q' : ℂ) / 4) (R q' - (q : ℂ) / 4)
    rw [show R q' - (q' : ℂ) / 4 - (R q' - (q : ℂ) / 4) = ((q : ℂ) - q') / 4 by ring] at this
    linarith
  rw [← Int.cast_sub, norm_div, Complex.norm_intCast, Complex.norm_ofNat, div_le_iff₀ (by norm_num)] at a3
  have : ((|q - q'| : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by push_cast at a3 ⊢; linarith
  have := Int.cast_lt.mp this
  rw [Int.abs_lt_one_iff] at this
  omega

lemma inner (q : ℤ) (hq : |q| ≤ 3) (z : ℂ) (hz : ‖z - (q : ℂ) / 4‖ ≤ 1 / 100) : ‖z‖ < 1 := by
  have h1 : ‖(q : ℂ) / 4‖ ≤ 3 / 4 := by
    rw [norm_div, Complex.norm_intCast, Complex.norm_ofNat]
    have : ((|q| : ℤ) : ℝ) ≤ ((3 : ℤ) : ℝ) := Int.cast_le.mpr hq
    push_cast at this
    linarith
  have := norm_add_le (z - (q : ℂ) / 4) ((q : ℂ) / 4)
  rw [sub_add_cancel] at this
  linarith

lemma outer (n : ℕ) (hn : 64 ≤ n) (ho : Odd n) (z : ℂ) (hz : ‖z - ((4 : ℤ) : ℂ) / 4‖ ≤ 1 / 100) (h0 : F n z = 0) :
    ¬ ‖z‖ < 1 := by
  obtain ⟨r, -, -, hu⟩ := rho n hn 4 (by norm_num) (by obtain ⟨k, rfl⟩ := ho; push_cast; omega)
  have e1 := hu z hz h0
  have e2 := hu 1 (by norm_num) (F_one n (by omega) ho)
  rw [e1, ← e2]; simp

lemma left_root (n : ℕ) (hn : 64 ≤ n) (ho : Odd n) (z : ℂ) (hz : ‖z - ((-4 : ℤ) : ℂ) / 4‖ ≤ 1 / 100)
    (h0 : F n z = 0) : (n % 4 = 1 → ¬ ‖z‖ < 1) ∧ (n % 4 = 3 → ‖z‖ < 1) := by
  obtain ⟨r, -, -, hu⟩ := rho n hn (-4) (by norm_num) (by obtain ⟨k, rfl⟩ := ho; push_cast; omega)
  obtain ⟨s, hs, hs0, h1, h3⟩ := root_neg_one n (by omega) ho
  have e1 := hu z hz h0
  have e2 := hu (s : ℂ) (by
    rw [show (s : ℂ) - ((-4 : ℤ) : ℂ) / 4 = ((s - (-1) : ℝ) : ℂ) by push_cast; ring, Complex.norm_real]
    exact hs) (by rw [F_ofReal, hs0]; rfl)
  rw [e1, ← e2, Complex.norm_real, Real.norm_eq_abs]
  obtain ⟨a, b⟩ := abs_le.mp hs
  rw [abs_of_neg (by linarith)]
  exact ⟨fun h => by linarith [h1 h], fun h => by linarith [h3 h]⟩

theorem final (n : ℕ) (hn : 63 < n) :
    (((Polynomial.bernoulli n).map (algebraMap ℚ ℂ)).roots.filter fun z => ‖z‖ < 1).card =
      if n % 4 = 1 then 3 else 4 := by
  have hn' : 64 ≤ n := hn
  rcases Nat.even_or_odd n with he | ho
  · rw [if_neg (by obtain ⟨k, rfl⟩ := he; omega)]
    have hmod : n % 2 = 0 := Nat.even_iff.mp he
    rw [count n hn' {-3, -1, 1, 3}]
    · rfl
    · intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> exact ⟨by norm_num, by omega⟩
    · intro q hq z hz _
      refine inner q ?_ z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> norm_num
    · intro q hq hp hnot
      exfalso
      simp only [Finset.mem_insert, Finset.mem_singleton] at hnot
      rw [abs_le] at hq
      omega
  · have hmod : n % 2 = 1 := Nat.odd_iff.mp ho
    by_cases h1 : n % 4 = 1
    · rw [if_pos h1, count n hn' {-2, 0, 2}]
      · rfl
      · intro q hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl <;> exact ⟨by norm_num, by omega⟩
      · intro q hq z hz _
        refine inner q ?_ z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl <;> norm_num
      · intro q hq hp hnot z hz h0
        simp only [Finset.mem_insert, Finset.mem_singleton] at hnot
        rw [abs_le] at hq
        obtain rfl | rfl : q = 4 ∨ q = -4 := by omega
        · exact outer n hn' ho z hz h0
        · exact (left_root n hn' ho z hz h0).1 h1
    · have h3 : n % 4 = 3 := by omega
      rw [if_neg h1, count n hn' {-4, -2, 0, 2}]
      · rfl
      · intro q hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl <;> exact ⟨by norm_num, by omega⟩
      · intro q hq z hz h0
        by_cases h4 : q = -4
        · subst h4
          exact (left_root n hn' ho z hz h0).2 h3
        refine inner q ?_ z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl <;> first | omega | norm_num
      · intro q hq hp hnot z hz h0
        simp only [Finset.mem_insert, Finset.mem_singleton] at hnot
        rw [abs_le] at hq
        obtain rfl : q = 4 := by omega
        exact outer n hn' ho z hz h0

end OMA.B284849

theorem OMA.solution : type_of% @OMA.S_oeis_a284849.main := by
  intro n hn
  exact OMA.B284849.final n hn
