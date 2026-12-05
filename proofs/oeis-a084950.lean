import OMAStatements.S_oeis_a084950
import Mathlib

namespace OMA.P_oeis_a084950

open Polynomial Filter Topology
open OMA.S_oeis_a084950

/-! ### First sentence: the coefficients of the denominators -/

/-- Closed form over ℚ for the entries inside the triangle. -/
lemma T_cast (m r : ℕ) :
    ((T (2 * m + r) m : ℕ) : ℚ)
      = ((m + r).factorial : ℚ) ^ 2 / ((m.factorial : ℚ) ^ 2 * (r.factorial : ℚ)) := by
  have h1 : 2 * m + r - m = m + r := by omega
  have hm : (m.factorial : ℚ) ≠ 0 := by positivity
  have hr : (r.factorial : ℚ) ≠ 0 := by positivity
  unfold T
  rw [if_pos (by omega), h1, Nat.cast_mul,
    Nat.cast_div (Nat.factorial_dvd_factorial (by omega)) hm,
    Nat.cast_choose ℚ (by omega : m ≤ m + r), Nat.add_sub_cancel_left]
  field_simp

lemma T_zero_right (n : ℕ) : T n 0 = n.factorial := by
  simp [T]

lemma T_rec (n m : ℕ) :
    T (n + 2) (m + 1) = (n + 2) * T (n + 1) (m + 1) + T n m := by
  rcases lt_trichotomy (2 * (m + 1)) (n + 2) with h | h | h
  · -- n + 2 = 2 (m+1) + (r+1)
    obtain ⟨r, hr⟩ : ∃ r, n + 2 = 2 * (m + 1) + (r + 1) := ⟨n + 2 - 2 * (m + 1) - 1, by omega⟩
    have e1 : n + 2 = 2 * (m + 1) + (r + 1) := hr
    have e2 : n + 1 = 2 * (m + 1) + r := by omega
    have e3 : n = 2 * m + (r + 1) := by omega
    have key : ((T (n + 2) (m + 1) : ℕ) : ℚ)
        = (((n + 2) * T (n + 1) (m + 1) + T n m : ℕ) : ℚ) := by
      push_cast
      have c1 := T_cast (m + 1) (r + 1)
      have c2 := T_cast (m + 1) r
      have c3 := T_cast m (r + 1)
      rw [← e1] at c1
      rw [← e2] at c2
      rw [← e3] at c3
      rw [c1, c2, c3]
      have hn : (n : ℚ) = 2 * m + r + 1 := by rw [e3]; push_cast; ring
      rw [hn]
      have f1 : m + 1 + (r + 1) = (m + r + 1) + 1 := by ring
      have f2 : m + 1 + r = m + r + 1 := by ring
      have f3 : m + (r + 1) = m + r + 1 := by ring
      rw [f1, f2, f3]
      simp only [Nat.factorial_succ]
      push_cast
      have hm : (m.factorial : ℚ) ≠ 0 := by positivity
      have hr' : (r.factorial : ℚ) ≠ 0 := by positivity
      have hm1 : (m : ℚ) + 1 ≠ 0 := by positivity
      have hr1 : (r : ℚ) + 1 ≠ 0 := by positivity
      field_simp
      ring
    exact_mod_cast key
  · -- n + 2 = 2 (m+1)
    have e3 : n = 2 * m := by omega
    subst e3
    have a1 : T (2 * m + 2) (m + 1) = 1 := by
      have := T_cast (m + 1) 0
      have hm : (((m + 1).factorial : ℕ) : ℚ) ≠ 0 := by positivity
      simp only [add_zero, Nat.factorial_zero, Nat.cast_one, mul_one] at this
      rw [div_self (pow_ne_zero 2 hm)] at this
      have e : 2 * m + 2 = 2 * (m + 1) := by ring
      rw [e]
      exact_mod_cast this
    have a2 : T (2 * m + 1) (m + 1) = 0 := by
      unfold T; rw [if_neg (by omega)]
    have a3 : T (2 * m) m = 1 := by
      have := T_cast m 0
      have hm : ((m.factorial : ℕ) : ℚ) ≠ 0 := by positivity
      simp only [add_zero, Nat.factorial_zero, Nat.cast_one, mul_one] at this
      rw [div_self (pow_ne_zero 2 hm)] at this
      exact_mod_cast this
    rw [a1, a2, a3]; simp
  · have a1 : T (n + 2) (m + 1) = 0 := by unfold T; rw [if_neg (by omega)]
    have a2 : T (n + 1) (m + 1) = 0 := by unfold T; rw [if_neg (by omega)]
    have a3 : T n m = 0 := by unfold T; rw [if_neg (by omega)]
    rw [a1, a2, a3]; simp

lemma B_succ_succ (k : ℕ) : B (k + 2) = C ((k + 1 : ℕ) : ℤ) * B (k + 1) + X * B k := by
  rw [B]

lemma A_succ_succ (k : ℕ) : A (k + 2) = C ((k + 1 : ℕ) : ℤ) * A (k + 1) + X * A k := by
  rw [A]

lemma B_zero : B 0 = 0 := by rw [B]
lemma B_one : B 1 = 1 := by rw [B]
lemma A_zero : A 0 = 1 := by rw [A]
lemma A_one : A 1 = 0 := by rw [A]

lemma Q_coeff_aux (n : ℕ) :
    (∀ m, (Q n).coeff m = (T n m : ℤ)) ∧ (∀ m, (Q (n + 1)).coeff m = (T (n + 1) m : ℤ)) := by
  induction n with
  | zero =>
    refine ⟨fun m => ?_, fun m => ?_⟩
    · show (B 1).coeff m = _
      rw [B_one, coeff_one]
      rcases m with _ | m
      · simp [T]
      · have : T 0 (m + 1) = 0 := by unfold T; rw [if_neg (by omega)]
        simp [this]
    · show (B 2).coeff m = _
      rw [B_succ_succ, B_one, B_zero]
      rcases m with _ | m
      · simp [T]
      · have : T (0 + 1) (m + 1) = 0 := by unfold T; rw [if_neg (by omega)]
        simp [this, coeff_one]
  | succ n ih =>
    refine ⟨ih.2, fun m => ?_⟩
    show (B (n + 1 + 2)).coeff m = _
    rw [B_succ_succ]
    have h1 : ∀ m, (B (n + 2)).coeff m = (T (n + 1) m : ℤ) := ih.2
    have h0 : ∀ m, (B (n + 1)).coeff m = (T n m : ℤ) := ih.1
    rcases m with _ | m
    · rw [coeff_add, coeff_C_mul, mul_coeff_zero, coeff_X_zero, zero_mul, add_zero, h1,
        T_zero_right, T_zero_right, Nat.factorial_succ (n + 1)]
      push_cast
      ring
    · rw [coeff_add, coeff_C_mul, coeff_X_mul, h1, h0, T_rec]
      push_cast
      ring

lemma Q_coeff (n m : ℕ) : (Q n).coeff m = (T n m : ℤ) := (Q_coeff_aux n).1 m

lemma Q_eq (n : ℕ) : Q n = ∑ m ∈ Finset.range (n / 2 + 1), C (T n m : ℤ) * X ^ m := by
  ext m
  rw [Q_coeff, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq (Finset.range (n / 2 + 1)) m (fun j => ((T n j : ℕ) : ℤ))]
  split_ifs with h
  · rfl
  · rw [Finset.mem_range] at h
    have : T n m = 0 := by unfold T; rw [if_neg (by omega)]
    rw [this]; rfl

lemma Q_five : Q 5 = 120 + 96 * X + 9 * X ^ 2 := by
  rw [Q_eq]
  have t0 : T 5 0 = 120 := by decide
  have t1 : T 5 1 = 96 := by decide
  have t2 : T 5 2 = 9 := by decide
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, t0, t1, t2]
  simp

/-! ### Second sentence: convergence for w = 1 -/

/-- Values at w = 1 (shifted index). -/
noncomputable def av (k : ℕ) : ℤ := (A k).eval 1
noncomputable def bv (k : ℕ) : ℤ := (B k).eval 1

lemma av_zero : av 0 = 1 := by simp [av, A_zero]
lemma av_one : av 1 = 0 := by simp [av, A_one]
lemma bv_zero : bv 0 = 0 := by simp [bv, B_zero]
lemma bv_one : bv 1 = 1 := by simp [bv, B_one]
lemma av_rec (k : ℕ) : av (k + 2) = (k + 1) * av (k + 1) + av k := by
  simp [av, A_succ_succ]
lemma bv_rec (k : ℕ) : bv (k + 2) = (k + 1) * bv (k + 1) + bv k := by
  simp [bv, B_succ_succ]

lemma bv_bounds (k : ℕ) : 0 ≤ bv k ∧ (k : ℤ) ≤ bv (k + 1) ∧ 1 ≤ bv (k + 1) := by
  induction k with
  | zero => simp [bv_zero, bv_one]
  | succ k ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    have hk : (0 : ℤ) ≤ k := Int.natCast_nonneg k
    refine ⟨by linarith, ?_, ?_⟩
    · rw [bv_rec]; push_cast; nlinarith
    · rw [bv_rec]; nlinarith

/-- The terms of the Bessel series. -/
noncomputable def t (v j : ℕ) : ℝ := 1 / ((j.factorial : ℝ) * ((j + v).factorial : ℝ))

lemma f_eq (v : ℕ) : besselI2 v = ∑' j, t v j := rfl

lemma t_pos (v j : ℕ) : 0 < t v j := by unfold t; positivity

lemma t_le (v j : ℕ) : t v j ≤ 1 / (j.factorial : ℝ) := by
  unfold t
  apply one_div_le_one_div_of_le (by positivity)
  have h : (1 : ℝ) ≤ ((j + v).factorial : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)
  have hj : (0 : ℝ) < (j.factorial : ℝ) := by positivity
  nlinarith

lemma t_summable (v : ℕ) : Summable (t v) := by
  have h := Real.summable_pow_div_factorial 1
  simp only [one_pow] at h
  exact Summable.of_nonneg_of_le (fun j => (t_pos v j).le) (t_le v) h

lemma f_pos (v : ℕ) : 0 < besselI2 v := by
  rw [f_eq]
  exact (t_summable v).tsum_pos (fun j => (t_pos v j).le) 0 (t_pos v 0)

lemma f_le (v : ℕ) : besselI2 v ≤ besselI2 0 := by
  rw [f_eq, f_eq]
  apply (t_summable v).tsum_le_tsum _ (t_summable 0)
  intro j
  unfold t
  apply one_div_le_one_div_of_le (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact_mod_cast Nat.factorial_le (by omega)

lemma f_rec (v : ℕ) : besselI2 v = (v + 1) * besselI2 (v + 1) + besselI2 (v + 2) := by
  set g : ℕ → ℝ := fun j => (j : ℝ) / ((j.factorial : ℝ) * ((j + v + 1).factorial : ℝ)) with hg
  have h1 : ∀ j, t v j = (v + 1) * t (v + 1) j + g j := by
    intro j
    simp only [t, hg]
    rw [← add_assoc, Nat.factorial_succ (j + v)]
    push_cast
    have a1 : (j.factorial : ℝ) ≠ 0 := by positivity
    have a2 : ((j + v).factorial : ℝ) ≠ 0 := by positivity
    have a3 : (j : ℝ) + v + 1 ≠ 0 := by positivity
    field_simp
    ring
  have hgs : Summable g := by
    have : g = fun j => t v j - (v + 1) * t (v + 1) j := by
      funext j; rw [h1 j]; ring
    rw [this]
    exact (t_summable v).sub ((t_summable (v + 1)).mul_left _)
  have h2 : ∀ j, g (j + 1) = t (v + 2) j := by
    intro j
    simp only [t, hg]
    have e : j + 1 + v + 1 = j + (v + 2) := by ring
    rw [e, Nat.factorial_succ j]
    push_cast
    have a1 : (j.factorial : ℝ) ≠ 0 := by positivity
    have a2 : ((j + (v + 2)).factorial : ℝ) ≠ 0 := by positivity
    have a3 : (j : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  have h3 : ∑' j, g j = besselI2 (v + 2) := by
    rw [hgs.tsum_eq_zero_add, f_eq]
    simp only [h2]
    simp [hg]
  rw [f_eq v, ← h3, f_eq (v + 1), ← tsum_mul_left,
    ← ((t_summable (v + 1)).mul_left _).tsum_add hgs]
  exact tsum_congr h1

/-- The error identity. -/
lemma err (k : ℕ) :
    (besselI2 1 * bv k - besselI2 0 * av k = (-1) ^ (k + 1) * besselI2 k) ∧
    (besselI2 1 * bv (k + 1) - besselI2 0 * av (k + 1) = (-1) ^ (k + 2) * besselI2 (k + 1)) := by
  induction k with
  | zero =>
    simp [bv_zero, bv_one, av_zero, av_one]
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    rw [bv_rec, av_rec]
    have hr := f_rec k
    obtain ⟨i1, i2⟩ := ih
    push_cast
    have e3 : ((-1 : ℝ)) ^ (k + 1 + 2) = (-1) ^ (k + 1) := by ring
    have e2 : ((-1 : ℝ)) ^ (k + 2) = - (-1) ^ (k + 1) := by ring
    rw [e3]
    rw [e2] at i2
    have : besselI2 (k + 1 + 1) = besselI2 k - (k + 1) * besselI2 (k + 1) := by
      rw [hr]; ring
    rw [this]
    linear_combination ((k : ℝ) + 1) * i2 + i1

lemma diff_eq (n : ℕ) :
    besselI2 1 / besselI2 0 - (av (n + 1) : ℝ) / (bv (n + 1) : ℝ)
      = (-1) ^ n * (besselI2 (n + 1) / (besselI2 0 * (bv (n + 1) : ℝ))) := by
  have h0 := f_pos 0
  have hb : (0 : ℝ) < (bv (n + 1) : ℝ) := by exact_mod_cast (bv_bounds n).2.2
  have e := (err n).2
  have e2 : ((-1 : ℝ)) ^ (n + 2) = (-1) ^ n := by ring
  rw [e2] at e
  field_simp
  linear_combination e

lemma abs_diff_le (n : ℕ) (hn : 1 ≤ n) :
    |besselI2 1 / besselI2 0 - (av (n + 1) : ℝ) / (bv (n + 1) : ℝ)| ≤ 1 / (n : ℝ) := by
  have h0 := f_pos 0
  have hb1 : (1 : ℝ) ≤ (bv (n + 1) : ℝ) := by exact_mod_cast (bv_bounds n).2.2
  have hbn : (n : ℝ) ≤ (bv (n + 1) : ℝ) := by exact_mod_cast (bv_bounds n).2.1
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [diff_eq, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (div_pos (f_pos _) (by positivity))]
  rw [div_le_div_iff₀ (by positivity) hn']
  have := f_le (n + 1)
  nlinarith [f_pos (n + 1)]

lemma tendsto_conv :
    Tendsto (fun n : ℕ => (((P n).eval 1 : ℤ) : ℝ) / (((Q n).eval 1 : ℤ) : ℝ)) atTop
      (𝓝 (besselI2 1 / besselI2 0)) := by
  have hlim : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hlo : Tendsto (fun n : ℕ => besselI2 1 / besselI2 0 - 1 / (n : ℝ)) atTop
      (𝓝 (besselI2 1 / besselI2 0)) := by
    have := (tendsto_const_nhds (x := besselI2 1 / besselI2 0)).sub hlim
    simpa using this
  have hhi : Tendsto (fun n : ℕ => besselI2 1 / besselI2 0 + 1 / (n : ℝ)) atTop
      (𝓝 (besselI2 1 / besselI2 0)) := by
    have := (tendsto_const_nhds (x := besselI2 1 / besselI2 0)).add hlim
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have := abs_le.1 (abs_diff_le n hn)
    show _ ≤ (av (n + 1) : ℝ) / (bv (n + 1) : ℝ)
    linarith [this.2]
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have := abs_le.1 (abs_diff_le n hn)
    show (av (n + 1) : ℝ) / (bv (n + 1) : ℝ) ≤ _
    linarith [this.1]

/-! ### The decimal value -/

/-- Computable copy of the pair (A_(k-1)(1), A_k(1)) and (B_(k-1)(1), B_k(1)). -/
def pr : ℕ → (ℤ × ℤ) × (ℤ × ℤ)
  | 0 => ((1, 0), (0, 1))
  | (k + 1) =>
    let s := pr k
    ((s.1.2, ((k : ℤ) + 1) * s.1.2 + s.1.1), (s.2.2, ((k : ℤ) + 1) * s.2.2 + s.2.1))

lemma pr_eq (k : ℕ) : pr k = ((av k, av (k + 1)), (bv k, bv (k + 1))) := by
  induction k with
  | zero => simp [pr, av_zero, av_one, bv_zero, bv_one]
  | succ k ih =>
    rw [pr, ih, av_rec, bv_rec]

lemma val11 : av 11 = 5225670 ∧ bv 11 = 7489051 := by
  have h := pr_eq 11
  have h' : pr 11 = ((5225670, 57999271), (7489051, 83120346)) := by decide +kernel
  rw [h'] at h
  simp only [Prod.mk.injEq] at h
  exact ⟨h.1.1.symm, h.2.1.symm⟩

lemma val12 : av 12 = 57999271 ∧ bv 12 = 83120346 := by
  have h := pr_eq 11
  have h' : pr 11 = ((5225670, 57999271), (7489051, 83120346)) := by decide +kernel
  rw [h'] at h
  simp only [Prod.mk.injEq] at h
  exact ⟨h.1.2.symm, h.2.2.symm⟩

lemma decimal_lo : (0.697774657964 : ℝ) < besselI2 1 / besselI2 0 := by
  have h := diff_eq 10
  have hpos : 0 < besselI2 (10 + 1) / (besselI2 0 * (bv (10 + 1) : ℝ)) := by
    have hb : (0 : ℝ) < (bv (10 + 1) : ℝ) := by exact_mod_cast (bv_bounds 10).2.2
    exact div_pos (f_pos _) (mul_pos (f_pos 0) hb)
  have e : ((-1 : ℝ)) ^ 10 = 1 := by norm_num
  rw [e, one_mul] at h
  have h2 : (av (10 + 1) : ℝ) / (bv (10 + 1) : ℝ) < besselI2 1 / besselI2 0 := by linarith
  have v := val11
  rw [show (10 + 1 : ℕ) = 11 from rfl, v.1, v.2] at h2
  refine lt_trans ?_ h2
  norm_num

lemma decimal_hi : besselI2 1 / besselI2 0 < (0.697774657965 : ℝ) := by
  have h := diff_eq 11
  have hpos : 0 < besselI2 (11 + 1) / (besselI2 0 * (bv (11 + 1) : ℝ)) := by
    have hb : (0 : ℝ) < (bv (11 + 1) : ℝ) := by exact_mod_cast (bv_bounds 11).2.2
    exact div_pos (f_pos _) (mul_pos (f_pos 0) hb)
  have e : ((-1 : ℝ)) ^ 11 = -1 := by norm_num
  rw [e] at h
  have h2 : besselI2 1 / besselI2 0 < (av (11 + 1) : ℝ) / (bv (11 + 1) : ℝ) := by linarith
  have v := val12
  rw [show (11 + 1 : ℕ) = 12 from rfl, v.1, v.2] at h2
  refine lt_trans h2 ?_
  norm_num

end OMA.P_oeis_a084950

theorem OMA.solution : type_of% @OMA.S_oeis_a084950.main :=
  ⟨OMA.P_oeis_a084950.Q_eq, OMA.P_oeis_a084950.tendsto_conv,
    ⟨OMA.P_oeis_a084950.decimal_lo, OMA.P_oeis_a084950.decimal_hi⟩,
    OMA.P_oeis_a084950.Q_five⟩
