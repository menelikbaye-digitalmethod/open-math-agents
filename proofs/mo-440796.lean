import OMAStatements.S_mo_440796
import Mathlib

open OMA.S_mo_440796

theorem N_eq (n k : ℕ) : N n k = (n.choose k : ℚ) * ((n + 1).choose k : ℚ) / ((k : ℚ) + 1) := by
  unfold N
  split_ifs with h
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

theorem gen (j m : ℕ) : (((j + 1 + (m + 1)) + 3).choose 2 : ℚ) * N ((j + 1 + (m + 1)) + 1) (j + 1) =
      ((2 * ((j + 1 + (m + 1)) + 1) + 2 - (j + 1)).choose 2 : ℚ) * N (j + 1 + (m + 1)) j +
      (((j + 1 : ℕ) : ℚ) + 1) * (2 * (((j + 1 + (m + 1) : ℕ) : ℚ) + 1) + 1 - ((j + 1 : ℕ) : ℚ)) * N (j + 1 + (m + 1)) (j + 1) +
      (((j + 1) + 2).choose 2 : ℚ) * N (j + 1 + (m + 1)) (j + 1 + 1) := by
  simp only [N_eq]
  simp (disch := omega) only [Nat.cast_choose]
  rw [show j + 1 + (m + 1) + 3 - 2 = j + m + 3 by omega]
  rw [show j + 1 + (m + 1) + 1 + 1 - (j + 1) = m + 3 by omega]
  rw [show j + 1 + (m + 1) + 1 - (j + 1) = m + 2 by omega]
  rw [show 2 * (j + 1 + (m + 1) + 1) + 2 - (j + 1) - 2 = j + 2 * m + 5 by omega]
  rw [show 2 * (j + 1 + (m + 1) + 1) + 2 - (j + 1) = j + 2 * m + 7 by omega]
  rw [show j + 1 + (m + 1) + 1 - j = m + 3 by omega]
  rw [show j + 1 + (m + 1) - j = m + 2 by omega]
  rw [show j + 1 + (m + 1) + 1 - (j + 1 + 1) = m + 1 by omega]
  rw [show j + 1 + (m + 1) - (j + 1 + 1) = m by omega]
  rw [show j + 1 + (m + 1) - (j + 1) = m + 1 by omega]
  rw [show j + 1 + 2 - 2 = j + 1 by omega]
  rw [show j + 1 + (m + 1) + 3 = j + m + 5 by omega]
  rw [show j + 1 + (m + 1) + 1 + 1 = j + m + 4 by omega]
  rw [show j + 1 + (m + 1) + 1 = j + m + 3 by omega]
  rw [show j + 1 + (m + 1) = j + m + 2 by omega]
  rw [show j + 1 + 2 = j + 3 by omega]
  simp only [Nat.factorial_succ]
  push_cast
  field_simp
  ring

theorem gen2 (j : ℕ) : (((j + 1) + 3).choose 2 : ℚ) * N ((j + 1) + 1) (j + 1) =
      ((2 * ((j + 1) + 1) + 2 - (j + 1)).choose 2 : ℚ) * N (j + 1) j +
      (((j + 1 : ℕ) : ℚ) + 1) * (2 * (((j + 1 : ℕ) : ℚ) + 1) + 1 - ((j + 1 : ℕ) : ℚ)) * N (j + 1) (j + 1) +
      (((j + 1) + 2).choose 2 : ℚ) * N (j + 1) (j + 1 + 1) := by
  have h0 : N (j + 1) (j + 1 + 1) = 0 := by unfold N; rw [if_neg (by omega)]
  rw [h0]
  simp only [N_eq]
  simp (disch := omega) only [Nat.cast_choose]
  rw [show j + 1 + 3 - 2 = j + 2 by omega]
  rw [show j + 1 + 1 + 1 - (j + 1) = 2 by omega]
  rw [show j + 1 + 1 - (j + 1) = 1 by omega]
  rw [show 2 * (j + 1 + 1) + 2 - (j + 1) - 2 = j + 3 by omega]
  rw [show 2 * (j + 1 + 1) + 2 - (j + 1) = j + 5 by omega]
  rw [show j + 1 + 1 - j = 2 by omega]
  rw [show j + 1 - j = 1 by omega]
  rw [show j + 1 - (j + 1) = 0 by omega]
  rw [show j + 1 + 2 - 2 = j + 1 by omega]
  rw [show j + 1 + 3 = j + 4 by omega]
  rw [show j + 1 + 1 + 1 = j + 3 by omega]
  rw [show j + 1 + 1 = j + 2 by omega]
  simp only [Nat.factorial_succ, Nat.factorial_zero]
  push_cast
  field_simp
  ring

theorem gen3 (n : ℕ) : ((n + 3).choose 2 : ℚ) * N (n + 1) (n + 1) =
      ((2 * (n + 1) + 2 - (n + 1)).choose 2 : ℚ) * N n n +
      (((n + 1 : ℕ) : ℚ) + 1) * (2 * ((n : ℚ) + 1) + 1 - ((n + 1 : ℕ) : ℚ)) * N n (n + 1) +
      ((n + 1 + 2).choose 2 : ℚ) * N n (n + 1 + 1) := by
  have h0 : N n (n + 1 + 1) = 0 := by unfold N; rw [if_neg (by omega)]
  have h1 : N n (n + 1) = 0 := by unfold N; rw [if_neg (by omega)]
  rw [h0, h1]
  simp only [N_eq]
  simp (disch := omega) only [Nat.cast_choose]
  rw [show n + 3 - 2 = n + 1 by omega]
  rw [show n + 1 + 1 - (n + 1) = 1 by omega]
  rw [show n + 1 - (n + 1) = 0 by omega]
  rw [show 2 * (n + 1) + 2 - (n + 1) - 2 = n + 1 by omega]
  rw [show 2 * (n + 1) + 2 - (n + 1) = n + 3 by omega]
  rw [show n - n = 0 by omega]
  rw [show n + 1 - n = 1 by omega]
  rw [show n + 1 + 1 = n + 2 by omega]
  simp only [Nat.factorial_succ, Nat.factorial_zero]
  push_cast
  field_simp
  ring

theorem OMA.solution : type_of% @OMA.S_mo_440796.main := by
  refine ⟨fun k => ?_, fun n k => ?_⟩
  · rcases k with _ | k
    · simp [N]
    · simp [N]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [N_eq]
    simp [Nat.cast_choose_two]
    ring
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [if_neg (by omega), show j + 1 - 1 = j by omega]
  rcases Nat.lt_or_ge (j + 1) n with h | h
  · obtain ⟨m, rfl⟩ : ∃ m, n = j + 1 + (m + 1) := ⟨n - (j + 2), by omega⟩
    exact gen j m
  rcases Nat.eq_or_lt_of_le h with h | h
  · subst h
    exact gen2 j
  rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt h) with h | h
  · rw [show j = n by omega]
    exact gen3 n
  · have z : ∀ a b : ℕ, a < b → N a b = 0 := fun a b hab => by unfold N; rw [if_neg (by omega)]
    rw [z (n + 1) (j + 1) (by omega), z n j (by omega), z n (j + 1) (by omega), z n (j + 1 + 1) (by omega)]
    ring
