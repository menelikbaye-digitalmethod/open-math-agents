import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1
import Mathlib

-- Step ...R1.H3.R1.H1.R1.H2: from von Mangoldt weighted sums to sums over primes by partial
-- summation. With the weights w(1) = w(2) = 1/log 2 and w(n) = 1/log n for n >= 2, which are
-- nonnegative and nonincreasing, Abel summation bounds the sum of w(n) f(n) Lambda(n) over
-- 1 <= n <= x by M w(1) = M/log 2 when every partial sum of f Lambda is at most M in absolute
-- value. On primes w(p) f(p) Lambda(p) = f(p); the other terms have absolute value at most
-- Lambda(n)/log 2, and the sum of Lambda(n) over the non-primes up to x is psi(x) - theta(x).

namespace OMAStepE687Abel

open Finset ArithmeticFunction

/-- The partial summation identity, kept as an inequality along the induction: the error of
replacing the weighted sum by `w t` times the plain partial sum is at most `M (w 1 - w t)`. -/
theorem abel_aux (a w : ℕ → ℝ) (M : ℝ) (x : ℕ)
    (hw : ∀ n, 1 ≤ n → n < x → w (n + 1) ≤ w n)
    (hA : ∀ t ≤ x, |∑ n ∈ Icc 1 t, a n| ≤ M) :
    ∀ t, t + 1 ≤ x →
      |∑ n ∈ Icc 1 (t + 1), w n * a n - w (t + 1) * ∑ n ∈ Icc 1 (t + 1), a n|
        ≤ M * (w 1 - w (t + 1)) := by
  intro t
  induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro ht
    have h1 := ih (by omega)
    have hmono : w (t + 1 + 1) ≤ w (t + 1) := hw (t + 1) (by omega) (by omega)
    have hAt := hA (t + 1) (by omega)
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ t + 1 + 1),
      Finset.sum_Icc_succ_top (by omega : 1 ≤ t + 1 + 1)]
    have key : (∑ n ∈ Icc 1 (t + 1), w n * a n + w (t + 1 + 1) * a (t + 1 + 1)) -
        w (t + 1 + 1) * (∑ n ∈ Icc 1 (t + 1), a n + a (t + 1 + 1)) =
        (∑ n ∈ Icc 1 (t + 1), w n * a n - w (t + 1) * ∑ n ∈ Icc 1 (t + 1), a n) +
        (w (t + 1) - w (t + 1 + 1)) * ∑ n ∈ Icc 1 (t + 1), a n := by ring
    rw [key]
    have h2 : |(w (t + 1) - w (t + 1 + 1)) * ∑ n ∈ Icc 1 (t + 1), a n|
        ≤ (w (t + 1) - w (t + 1 + 1)) * M := by
      rw [abs_mul, abs_of_nonneg (by linarith)]
      exact mul_le_mul_of_nonneg_left hAt (by linarith)
    calc _ ≤ |∑ n ∈ Icc 1 (t + 1), w n * a n - w (t + 1) * ∑ n ∈ Icc 1 (t + 1), a n| +
          |(w (t + 1) - w (t + 1 + 1)) * ∑ n ∈ Icc 1 (t + 1), a n| := abs_add_le _ _
      _ ≤ M * (w 1 - w (t + 1)) + (w (t + 1) - w (t + 1 + 1)) * M := add_le_add h1 h2
      _ = M * (w 1 - w (t + 1 + 1)) := by ring

/-- Abel's inequality: nonnegative nonincreasing weights and partial sums bounded by `M`. -/
theorem abel_bound (a w : ℕ → ℝ) (M : ℝ) (x : ℕ) (hx : 1 ≤ x)
    (hw : ∀ n, 1 ≤ n → n < x → w (n + 1) ≤ w n) (hwx : 0 ≤ w x)
    (hA : ∀ t ≤ x, |∑ n ∈ Icc 1 t, a n| ≤ M) :
    |∑ n ∈ Icc 1 x, w n * a n| ≤ M * w 1 := by
  obtain ⟨t, rfl⟩ : ∃ t, x = t + 1 := ⟨x - 1, by omega⟩
  have h1 := abel_aux a w M (t + 1) hw hA t le_rfl
  have h3 : |w (t + 1) * ∑ n ∈ Icc 1 (t + 1), a n| ≤ w (t + 1) * M := by
    rw [abs_mul, abs_of_nonneg hwx]
    exact mul_le_mul_of_nonneg_left (hA (t + 1) le_rfl) hwx
  calc |∑ n ∈ Icc 1 (t + 1), w n * a n|
      = |(∑ n ∈ Icc 1 (t + 1), w n * a n - w (t + 1) * ∑ n ∈ Icc 1 (t + 1), a n) +
          w (t + 1) * ∑ n ∈ Icc 1 (t + 1), a n| := by rw [sub_add_cancel]
    _ ≤ _ := abs_add_le _ _
    _ ≤ M * (w 1 - w (t + 1)) + w (t + 1) * M := add_le_add h1 h3
    _ = M * w 1 := by ring

/-- The weights: `1/log 2` at `1`, `1/log n` from `2` on. -/
noncomputable def wt (n : ℕ) : ℝ := if n = 1 then 1 / Real.log 2 else 1 / Real.log n

theorem log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

theorem wt_nonneg (n : ℕ) : 0 ≤ wt n := by
  unfold wt
  split_ifs
  · exact div_nonneg zero_le_one log_two_pos.le
  · exact div_nonneg zero_le_one (Real.log_natCast_nonneg n)

theorem wt_le (n : ℕ) : wt n ≤ 1 / Real.log 2 := by
  unfold wt
  split_ifs with h
  · exact le_rfl
  · rcases Nat.lt_or_ge n 2 with h2 | h2
    · interval_cases n
      · simp only [Nat.cast_zero, Real.log_zero, div_zero]
        exact div_nonneg zero_le_one log_two_pos.le
      · exact absurd rfl h
    · apply one_div_le_one_div_of_le log_two_pos
      exact Real.log_le_log (by norm_num) (by exact_mod_cast h2)

theorem wt_anti (n : ℕ) (hn : 1 ≤ n) : wt (n + 1) ≤ wt n := by
  unfold wt
  rw [if_neg (by omega)]
  split_ifs with h
  · subst h
    norm_num
  · have hn2 : 2 ≤ n := by omega
    apply one_div_le_one_div_of_le (Real.log_pos (by exact_mod_cast (by omega : 1 < n)))
    exact Real.log_le_log (by positivity) (by push_cast; linarith)

theorem psi_sub_theta (x : ℕ) :
    Chebyshev.psi x - Chebyshev.theta x =
      ∑ n ∈ (Icc 1 x).filter (fun n => ¬ n.Prime), Λ n := by
  have hI : Icc 1 x = Ioc 0 x := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.psi, Nat.floor_natCast,
    Nat.primesLE_eq_filter_Ioc_zero, hI,
    ← Finset.sum_filter_add_sum_filter_not (Ioc 0 x) Nat.Prime (fun n => Λ n)]
  have hp : ∑ n ∈ (Ioc 0 x).filter Nat.Prime, Λ n =
      ∑ p ∈ (Ioc 0 x).filter Nat.Prime, Real.log p :=
    Finset.sum_congr rfl fun p hp => vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2
  rw [hp]
  ring

theorem main (x : ℕ) (f : ℕ → ℝ) (M : ℝ) (hx : 2 ≤ x)
    (hf : ∀ n ≤ x, |f n| ≤ 1)
    (hM : ∀ t ≤ x, |∑ n ∈ Icc 1 t, f n * (Λ n : ℝ)| ≤ M) :
    |∑ p ∈ Nat.primesLE x, f p| ≤
      (M + (Chebyshev.psi x - Chebyshev.theta x)) / Real.log 2 := by
  have habel := abel_bound (fun n => f n * (Λ n : ℝ)) wt M x (by omega)
    (fun n hn _ => wt_anti n hn) (wt_nonneg x) hM
  have hw1 : wt 1 = 1 / Real.log 2 := by simp [wt]
  rw [hw1] at habel
  have hsplit := Finset.sum_filter_add_sum_filter_not (Icc 1 x) Nat.Prime
    (fun n => wt n * (f n * (Λ n : ℝ)))
  have hprimes : ∑ n ∈ (Icc 1 x).filter Nat.Prime, wt n * (f n * (Λ n : ℝ)) =
      ∑ p ∈ Nat.primesLE x, f p := by
    rw [Nat.primesLE_eq_filter_Icc_one]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpp : p.Prime := (Finset.mem_filter.mp hp).2
    have hp1 : p ≠ 1 := hpp.one_lt.ne'
    have hlogp : Real.log p ≠ 0 := (Real.log_pos (by exact_mod_cast hpp.one_lt)).ne'
    simp only [wt, if_neg hp1, vonMangoldt_apply_prime hpp]
    field_simp
  have hnon : |∑ n ∈ (Icc 1 x).filter (fun n => ¬ n.Prime), wt n * (f n * (Λ n : ℝ))| ≤
      (Chebyshev.psi x - Chebyshev.theta x) / Real.log 2 := by
    rw [psi_sub_theta, Finset.sum_div]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n hn => ?_)
    have hnx : n ≤ x := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
    have hL : 0 ≤ (Λ n : ℝ) := vonMangoldt_nonneg
    rw [abs_mul, abs_mul, abs_of_nonneg (wt_nonneg n), abs_of_nonneg hL]
    calc wt n * (|f n| * Λ n) ≤ (1 / Real.log 2) * (1 * Λ n) := by
          apply mul_le_mul (wt_le n) _ (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right (hf n hnx) hL
      _ = Λ n / Real.log 2 := by ring
  rw [hprimes] at hsplit
  have heq : ∑ p ∈ Nat.primesLE x, f p =
      ∑ n ∈ Icc 1 x, wt n * (f n * (Λ n : ℝ)) -
        ∑ n ∈ (Icc 1 x).filter (fun n => ¬ n.Prime), wt n * (f n * (Λ n : ℝ)) := by
    rw [← hsplit]
    ring
  rw [heq]
  calc _ ≤ |∑ n ∈ Icc 1 x, wt n * (f n * (Λ n : ℝ))| +
        |∑ n ∈ (Icc 1 x).filter (fun n => ¬ n.Prime), wt n * (f n * (Λ n : ℝ))| :=
        abs_sub _ _
    _ ≤ M * (1 / Real.log 2) + (Chebyshev.psi x - Chebyshev.theta x) / Real.log 2 :=
        add_le_add habel hnon
    _ = (M + (Chebyshev.psi x - Chebyshev.theta x)) / Real.log 2 := by ring

end OMAStepE687Abel

theorem OMA.solution :
    OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1.H2 :=
  fun x f M hx hf hM => OMAStepE687Abel.main x f M hx hf hM
