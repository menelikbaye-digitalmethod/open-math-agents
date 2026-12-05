import OMAStatements.S_mo_445506
import Mathlib

open OMA.S_mo_445506

theorem OMA.solution : type_of% @OMA.S_mo_445506.main := by
  intro p hp
  rcases hp with rfl | rfl
  · refine Set.infinite_of_injective_forall_mem
      (f := fun n : ℕ => ((1 : ℚ) / ((n : ℚ) + 2), 1 - 1 / ((n : ℚ) + 2))) ?_ ?_
    · intro m n h
      simp only [Prod.mk.injEq] at h
      have h1 := h.1
      have hm : (0 : ℚ) < (m : ℚ) + 2 := by positivity
      have hn : (0 : ℚ) < (n : ℚ) + 2 := by positivity
      field_simp at h1
      exact_mod_cast (by linarith : (n : ℚ) = m).symm
    · intro n
      have hn : (0 : ℚ) < (n : ℚ) + 2 := by positivity
      have hn2 : (1 : ℚ) < (n : ℚ) + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℚ) ≤ n)]
      have a1 : (0 : ℚ) < 1 / ((n : ℚ) + 2) := by positivity
      have a2 : 1 / ((n : ℚ) + 2) < 1 := by rw [div_lt_one hn]; exact hn2
      simp only [Set.mem_setOf_eq, Real.rpow_one]
      refine ⟨a1, a2, by linarith, by linarith, ?_⟩
      push_cast; ring
  · refine Set.infinite_of_injective_forall_mem
      (f := fun n : ℕ => ((((n : ℚ) + 2) ^ 2 - 1) / (((n : ℚ) + 2) ^ 2 + 1),
        2 * ((n : ℚ) + 2) / (((n : ℚ) + 2) ^ 2 + 1))) ?_ ?_
    · intro m n h
      simp only [Prod.mk.injEq] at h
      have h1 := h.1
      have hm : (0 : ℚ) < ((m : ℚ) + 2) ^ 2 + 1 := by positivity
      have hn : (0 : ℚ) < ((n : ℚ) + 2) ^ 2 + 1 := by positivity
      rw [div_eq_div_iff hm.ne' hn.ne'] at h1
      have h2 : ((m : ℚ) + 2) ^ 2 = ((n : ℚ) + 2) ^ 2 := by nlinarith
      have h3 : (m : ℚ) + 2 = (n : ℚ) + 2 := by
        have := (sq_eq_sq₀ (by positivity) (by positivity)).1 h2
        exact this
      exact_mod_cast (by linarith : (m : ℚ) = n)
    · intro n
      have t0 : (0 : ℚ) ≤ n := Nat.cast_nonneg n
      have hD : (0 : ℚ) < ((n : ℚ) + 2) ^ 2 + 1 := by positivity
      simp only [Set.mem_setOf_eq, Real.rpow_two]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · apply div_pos _ hD; nlinarith
      · rw [div_lt_one hD]; linarith
      · apply div_pos _ hD; linarith
      · rw [div_lt_one hD]; nlinarith
      · push_cast
        have hD' : ((n : ℝ) + 2) ^ 2 + 1 ≠ 0 := by positivity
        field_simp
        ring
