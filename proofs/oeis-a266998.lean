import OMAStatements.S_oeis_a266998
import Mathlib

namespace OMA.P_oeis_a266998

open OMA.S_oeis_a266998

/-- Triangular number. -/
def T (d : ℕ) : ℕ := d * (d + 1) / 2

/-- The digit map on numbers below 1000, written with explicit digits. -/
def h3 (n : ℕ) : ℕ := T (n % 10) + T (n / 10 % 10) + T (n / 100 % 10)

theorem f_zero : f 0 = 0 := by simp [f]

theorem f_rec (n : ℕ) (hn : 0 < n) : f n = T (n % 10) + f (n / 10) := by
  unfold f
  rw [Nat.digits_def' (by norm_num) hn]
  simp [T]

theorem T_le : ∀ d : ℕ, d < 10 → T d ≤ 45 := by decide

theorem T_pos : ∀ d : ℕ, d < 10 → d ≠ 0 → 1 ≤ T d := by decide

theorem T_zero : T 0 = 0 := by decide

theorem f_eq_h3 (n : ℕ) (hn : n < 1000) : f n = h3 n := by
  unfold h3
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0; simp [f_zero, T_zero]
  rw [f_rec n h0]
  rcases Nat.eq_zero_or_pos (n / 10) with h1 | h1
  · have h2 : n / 100 = 0 := by omega
    rw [h1, h2]; simp [f_zero, T_zero]
  rw [f_rec _ h1]
  have e : n / 10 / 10 = n / 100 := by omega
  rw [e]
  rcases Nat.eq_zero_or_pos (n / 100) with h2 | h2
  · rw [h2]; simp [f_zero, T_zero]
  rw [f_rec _ h2]
  have e2 : n / 100 / 10 = 0 := by omega
  have e3 : n / 100 % 10 = n / 100 := by omega
  rw [e2, f_zero, e3]; omega

theorem h3_lt (n : ℕ) : h3 n < 1000 := by
  unfold h3
  have h1 := T_le (n % 10) (Nat.mod_lt _ (by norm_num))
  have h2 := T_le (n / 10 % 10) (Nat.mod_lt _ (by norm_num))
  have h3 := T_le (n / 100 % 10) (Nat.mod_lt _ (by norm_num))
  omega

theorem iter_eq (k : ℕ) : ∀ n : ℕ, n < 1000 → f^[k] n = h3^[k] n := by
  induction k with
  | zero => intro n _; rfl
  | succ k ih =>
    intro n hn
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, f_eq_h3 n hn]
    exact ih _ (h3_lt n)

theorem small_lt : ∀ n : ℕ, n < 600 → 60 ≤ n → h3 n < n := by decide +kernel

theorem small_reach : ∀ n : ℕ, n < 60 → 1 ≤ n → ∃ k : ℕ, k < 16 ∧ h3^[k] n = 1 := by
  decide +kernel

theorem f_lt : ∀ n : ℕ, 60 ≤ n → f n < n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.lt_or_ge n 600 with h | h
    · rw [f_eq_h3 n (by omega)]
      exact small_lt n h hn
    · rw [f_rec n (by omega)]
      have h1 := T_le (n % 10) (Nat.mod_lt _ (by norm_num))
      have h2 := ih (n / 10) (by omega) (by omega)
      omega

theorem f_pos : ∀ n : ℕ, 1 ≤ n → 1 ≤ f n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rw [f_rec n (by omega)]
    by_cases h : n % 10 = 0
    · have := ih (n / 10) (by omega) (by omega)
      omega
    · have := T_pos (n % 10) (Nat.mod_lt _ (by norm_num)) h
      omega

theorem reach : ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, f^[k] n = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.lt_or_ge n 60 with h | h
    · obtain ⟨k, _, hk⟩ := small_reach n h hn
      exact ⟨k, by rw [iter_eq k n (by omega)]; exact hk⟩
    · obtain ⟨k, hk⟩ := ih (f n) (f_lt n h) (f_pos n hn)
      exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩

end OMA.P_oeis_a266998

theorem OMA.solution : type_of% @OMA.S_oeis_a266998.main := by
  intro n hn
  exact OMA.P_oeis_a266998.reach n hn
