import OMAStatements.S_mo_383675
import Mathlib

open Real (log log_mul log_pos log_pow)

/-!
# MO 383675: every natural number is reached from `1` by doublings and divisions by `3`

Doubling `a` times and then dividing by `3` (rounding down) `b` times gives `⌊2^a / 3^b⌋`. It is
enough to find `a, b` with `n · 3^b ≤ 2^a < (n + 1) · 3^b`, i.e.
`a log 2 - b log 3 ∈ [log n, log (n + 1))`. This interval has length `w > 0`.

By Dirichlet's approximation theorem applied to `log 2 / log 3`, there are naturals `k ≥ 1`, `j`
with `|δ| < w` for `δ = k log 2 - j log 3`. Also `δ ≠ 0`, since `2^k ≠ 3^j`.
- If `δ > 0`, the multiples `m δ` with `m = ⌈log n / δ⌉` land in the interval.
- If `δ < 0`, start from `n log 2 ≥ log (n + 1)` and add `δ` until the value drops below
  `log (n + 1)`.

`n = 0` is reached by `[false]` and `n = 1` by `[true, true, false]`.
-/

namespace OMA.P383675

open OMA.S_mo_383675

lemma foldl_true (a x : ℕ) : (List.replicate a true).foldl step x = 2 ^ a * x := by
  induction a generalizing x with
  | zero => simp
  | succ a ih =>
    rw [List.replicate_succ, List.foldl_cons, ih]
    show 2 ^ a * (2 * x) = 2 ^ (a + 1) * x
    ring

lemma foldl_false (b x : ℕ) : (List.replicate b false).foldl step x = x / 3 ^ b := by
  induction b generalizing x with
  | zero => simp
  | succ b ih =>
    rw [List.replicate_succ, List.foldl_cons, ih]
    show x / 3 / 3 ^ b = x / 3 ^ (b + 1)
    rw [Nat.div_div_eq_div_mul, pow_succ, mul_comm]

lemma run_eq (a b : ℕ) :
    run (List.replicate a true ++ List.replicate b false) = 2 ^ a / 3 ^ b := by
  unfold run
  rw [List.foldl_append, foldl_true, foldl_false, mul_one]

lemma of_log {n a b : ℕ} (hn : 1 ≤ n)
    (h1 : log n ≤ a * log 2 - b * log 3)
    (h2 : a * log 2 - b * log 3 < log (n + 1)) :
    n * 3 ^ b ≤ 2 ^ a ∧ 2 ^ a < (n + 1) * 3 ^ b := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have e2 : log ((2 : ℝ) ^ a) = a * log 2 := by rw [log_pow]
  have e3 : log ((3 : ℝ) ^ b) = b * log 3 := by rw [log_pow]
  constructor
  · have h : log ((n : ℝ) * 3 ^ b) ≤ log ((2 : ℝ) ^ a) := by
      rw [log_mul hn'.ne' (by positivity), e2, e3]; linarith
    have := (Real.log_le_log_iff (by positivity) (by positivity)).1 h
    exact_mod_cast this
  · have h : log ((2 : ℝ) ^ a) < log (((n : ℝ) + 1) * 3 ^ b) := by
      rw [log_mul (by positivity) (by positivity), e2, e3]; linarith
    have := (Real.log_lt_log_iff (by positivity) (by positivity)).1 h
    exact_mod_cast this

lemma key (n : ℕ) (hn : 1 ≤ n) :
    ∃ a b : ℕ, n * 3 ^ b ≤ 2 ^ a ∧ 2 ^ a < (n + 1) * 3 ^ b := by
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  have hl3 : 0 < log 3 := log_pos (by norm_num)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hlogn : 0 ≤ log n := Real.log_nonneg (by exact_mod_cast hn)
  have hw : log n < log (n + 1) := Real.log_lt_log hn' (by linarith)
  obtain ⟨N, hN⟩ := exists_nat_gt (log 3 / (log (n + 1) - log n))
  obtain ⟨j, k, hk0, -, hjk⟩ :=
    Real.exists_int_int_abs_mul_sub_le (log 2 / log 3) (n := N + 1) (by omega)
  push_cast at hjk
  have hwpos : 0 < log (n + 1) - log n := by linarith
  have hNpos : (0 : ℝ) < N := lt_trans (div_pos hl3 hwpos) hN
  have hξ : 0 < log 2 / log 3 := div_pos hl2 hl3
  have hε : (1 : ℝ) / ((N : ℝ) + 1 + 1) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk0
  have hj0 : 0 ≤ j := by
    have h1 := (abs_le.1 hjk).2
    have : (0 : ℝ) < k * (log 2 / log 3) := by positivity
    have : (-1 : ℝ) < j := by linarith
    have : (-1 : ℤ) < j := by exact_mod_cast this
    omega
  lift k to ℕ using hk0.le
  lift j to ℕ using hj0
  push_cast at hjk hk1
  set δ : ℝ := k * log 2 - j * log 3 with hδ
  have hδe : δ = log 3 * (k * (log 2 / log 3) - j) := by
    rw [hδ]; field_simp
  have hδsmall : |δ| < log (n + 1) - log n := by
    rw [hδe, abs_mul, abs_of_pos hl3]
    calc log 3 * |k * (log 2 / log 3) - j|
        ≤ log 3 * (1 / ((N : ℝ) + 1 + 1)) := mul_le_mul_of_nonneg_left hjk hl3.le
      _ < log (n + 1) - log n := by
        rw [mul_one_div, div_lt_iff₀ (by positivity)]
        rw [div_lt_iff₀ hwpos] at hN
        nlinarith
  have hδne : δ ≠ 0 := by
    intro h0
    have h : log ((2 : ℝ) ^ k) = log ((3 : ℝ) ^ j) := by
      rw [log_pow, log_pow]; linarith
    have h' : (2 : ℝ) ^ k = 3 ^ j :=
      Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity)) h
    have h'' : 2 ^ k = 3 ^ j := by exact_mod_cast h'
    have hk' : k ≠ 0 := by rintro rfl; norm_num at hk1
    have : 2 ∣ 3 ^ j := h'' ▸ dvd_pow_self 2 hk'
    have := Nat.Prime.dvd_of_dvd_pow Nat.prime_two this
    omega
  rcases lt_or_gt_of_ne hδne with hneg | hpos
  · -- δ < 0: start at `n log 2 ≥ log (n + 1)` and add `δ` until below `log (n + 1)`
    have hA : log (n + 1) ≤ n * log 2 := by
      rw [← log_pow]
      apply Real.log_le_log (by positivity)
      have : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
      exact_mod_cast this
    set t : ℝ := (n * log 2 - log (n + 1)) / (-δ) with ht
    have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
    set m : ℕ := ⌊t⌋₊ + 1 with hm
    have hm1 : t < m := by rw [hm]; push_cast; exact Nat.lt_floor_add_one t
    have hm2 : ((m : ℝ) - 1) ≤ t := by rw [hm]; push_cast; simpa using Nat.floor_le ht0
    have e1 : t * (-δ) = n * log 2 - log (n + 1) := by
      rw [ht]; field_simp
    refine ⟨n + m * k, m * j, of_log hn ?_ ?_⟩
    · push_cast
      have : ((m : ℝ) - 1) * (-δ) ≤ t * (-δ) := mul_le_mul_of_nonneg_right hm2 (by linarith)
      have habs : -δ < log (n + 1) - log n := by
        rw [abs_of_neg hneg] at hδsmall; linarith
      nlinarith
    · push_cast
      have : t * (-δ) < (m : ℝ) * (-δ) := mul_lt_mul_of_pos_right hm1 (by linarith)
      nlinarith
  · -- δ > 0: take `m = ⌈log n / δ⌉`
    set m : ℕ := ⌈log n / δ⌉₊ with hm
    have hm1 : log n / δ ≤ m := Nat.le_ceil _
    have hm2 : (m : ℝ) < log n / δ + 1 := Nat.ceil_lt_add_one (div_nonneg hlogn hpos.le)
    have e1 : log n / δ * δ = log n := by field_simp
    refine ⟨m * k, m * j, of_log hn ?_ ?_⟩
    · push_cast
      have : log n / δ * δ ≤ (m : ℝ) * δ := mul_le_mul_of_nonneg_right hm1 hpos.le
      nlinarith
    · push_cast
      have : (m : ℝ) * δ < (log n / δ + 1) * δ := mul_lt_mul_of_pos_right hm2 hpos
      rw [abs_of_pos hpos] at hδsmall
      nlinarith

theorem main' : ∀ n : ℕ, ∃ l : List Bool, l ≠ [] ∧ run l = n := by
  intro n
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n
    · exact ⟨[false], by simp, rfl⟩
    · exact ⟨[true, true, false], by simp, rfl⟩
  · obtain ⟨a, b, h1, h2⟩ := key n (by omega)
    have ha : a ≠ 0 := by
      rintro rfl
      have : 1 ≤ 3 ^ b := Nat.one_le_pow _ _ (by norm_num)
      simp only [pow_zero] at h1
      nlinarith
    refine ⟨List.replicate a true ++ List.replicate b false, by simp [ha], ?_⟩
    rw [run_eq]
    exact Nat.div_eq_of_lt_le h1 h2

end OMA.P383675

theorem OMA.solution : type_of% @OMA.S_mo_383675.main := OMA.P383675.main'
