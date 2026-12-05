import OMAStatements.S_mo_457613
import Mathlib

open OMA.S_mo_457613

theorem OMA.g457613_0 : ∀ n : ℕ, gamma 0 n = 1
  | 0 => rfl
  | n + 1 => by
    have e : gamma 0 (n + 1) = gamma 0 n * gamma 0 n := by simp [gamma]
    rw [e, OMA.g457613_0 n]

theorem OMA.g457613_1 : ∀ n : ℕ, (gamma 1 n : ℚ) = 1
  | 0 => by norm_num [gamma]
  | n + 1 => by
    have e : gamma 1 (n + 1) = gamma 0 n * gamma 1 n := by simp [gamma, Finset.sum_range_succ]
    rw [e]
    push_cast
    rw [OMA.g457613_0 n, OMA.g457613_1 n]
    push_cast
    ring

theorem OMA.g457613_2 : ∀ n : ℕ, (gamma 2 n : ℚ) = (n : ℚ)
  | 0 => by norm_num [gamma]
  | n + 1 => by
    have e : gamma 2 (n + 1) = gamma 0 n * gamma 2 n + gamma 1 n * gamma 1 n := by simp [gamma, Finset.sum_range_succ]
    rw [e]
    push_cast
    rw [OMA.g457613_0 n, OMA.g457613_1 n, OMA.g457613_2 n]
    push_cast
    ring

theorem OMA.g457613_3 : ∀ n : ℕ, (gamma 3 n : ℚ) = ((n : ℚ) - 1) * n / 2
  | 0 => by norm_num [gamma]
  | n + 1 => by
    have e : gamma 3 (n + 1) = gamma 0 n * gamma 3 n + gamma 1 n * gamma 2 n := by simp [gamma, Finset.sum_range_succ]
    rw [e]
    push_cast
    rw [OMA.g457613_0 n, OMA.g457613_1 n, OMA.g457613_2 n, OMA.g457613_3 n]
    push_cast
    ring

theorem OMA.g457613_4 : ∀ n : ℕ, (gamma 4 n : ℚ) = ((n : ℚ) - 1) ^ 2 * n / 2
  | 0 => by norm_num [gamma]
  | n + 1 => by
    have e : gamma 4 (n + 1) = gamma 0 n * gamma 4 n + gamma 1 n * gamma 3 n + gamma 2 n * gamma 2 n := by simp [gamma, Finset.sum_range_succ]
    rw [e]
    push_cast
    rw [OMA.g457613_0 n, OMA.g457613_1 n, OMA.g457613_2 n, OMA.g457613_3 n, OMA.g457613_4 n]
    push_cast
    ring

theorem OMA.g457613_5 : ∀ n : ℕ, (gamma 5 n : ℚ) = ((n : ℚ) - 2) * ((n : ℚ) - 1) ^ 2 * n / 4
  | 0 => by norm_num [gamma]
  | n + 1 => by
    have e : gamma 5 (n + 1) = gamma 0 n * gamma 5 n + gamma 1 n * gamma 4 n + gamma 2 n * gamma 3 n := by simp [gamma, Finset.sum_range_succ]
    rw [e]
    push_cast
    rw [OMA.g457613_0 n, OMA.g457613_1 n, OMA.g457613_2 n, OMA.g457613_3 n, OMA.g457613_4 n, OMA.g457613_5 n]
    push_cast
    ring

theorem OMA.g457613_6 : ∀ n : ℕ, (gamma 6 n : ℚ) = ((n : ℚ) - 2) * ((n : ℚ) - 1) * n * (8 * (n : ℚ) ^ 2 - 21 * n + 11) / 40
  | 0 => by norm_num [gamma]
  | n + 1 => by
    have e : gamma 6 (n + 1) = gamma 0 n * gamma 6 n + gamma 1 n * gamma 5 n + gamma 2 n * gamma 4 n + gamma 3 n * gamma 3 n := by simp [gamma, Finset.sum_range_succ]
    rw [e]
    push_cast
    rw [OMA.g457613_0 n, OMA.g457613_1 n, OMA.g457613_2 n, OMA.g457613_3 n, OMA.g457613_4 n, OMA.g457613_5 n, OMA.g457613_6 n]
    push_cast
    ring

theorem OMA.g457613_7 : ∀ n : ℕ, (gamma 7 n : ℚ) = ((n : ℚ) - 2) * ((n : ℚ) - 1) * n * (14 * (n : ℚ) ^ 3 - 69 * (n : ℚ) ^ 2 + 100 * n - 37) / 120
  | 0 => by norm_num [gamma]
  | n + 1 => by
    have e : gamma 7 (n + 1) = gamma 0 n * gamma 7 n + gamma 1 n * gamma 6 n + gamma 2 n * gamma 5 n + gamma 3 n * gamma 4 n := by simp [gamma, Finset.sum_range_succ]
    rw [e]
    push_cast
    rw [OMA.g457613_0 n, OMA.g457613_1 n, OMA.g457613_2 n, OMA.g457613_3 n, OMA.g457613_4 n, OMA.g457613_5 n, OMA.g457613_6 n, OMA.g457613_7 n]
    push_cast
    ring

theorem OMA.solution : type_of% @OMA.S_mo_457613.main := by
  refine ⟨?_, fun n => ⟨OMA.g457613_1 n, OMA.g457613_2 n, OMA.g457613_3 n, OMA.g457613_4 n,
    OMA.g457613_5 n, OMA.g457613_6 n, OMA.g457613_7 n⟩⟩
  decide +kernel
