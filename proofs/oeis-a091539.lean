import OMAStatements.S_oeis_a091539
import Mathlib

-- Original Lean proof by @treybeathard-jpg.
open OMA.S_oeis_a091539 in
theorem OMA.solution : type_of% @OMA.S_oeis_a091539.main := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have scaled (m : ℕ) : 60 * a (m+2) = block (m+2) * numerator (m+2) := by
    have d : 6 * rescaled (m+2) = numerator (m+2) := Int.mul_ediv_cancel' (by
      obtain ⟨u, hu⟩ : (2:ℤ) ∣ q (m+2) := by
        simp [q, Finset.prod_range_succ']
        exact dvd_mul_of_dvd_right (by decide) _
      obtain ⟨v, hv⟩ : (2:ℤ) ∣ (m+2).factorial := mod_cast Nat.dvd_factorial two_pos (by omega)
      exact ⟨3^(m+1)*v-u, by rw [numerator, hu, hv]; ring⟩)
    have e : 10 * factor (m+2) = block (m+2) := Int.mul_ediv_cancel' (by
      simp [block, Finset.prod_range_succ', mul_assoc])
    rw [← e, ← d, a]
    ring
  refine mul_left_cancel₀ (by decide : (60:ℤ) ≠ 0) ?_
  simp only [Nat.reduceSubDiff, mul_sub, mul_add, mul_left_comm (60 : ℤ), mul_zero,
    scaled (k+2), scaled (k+1), scaled k]
  simp [numerator, block, q, Finset.prod_range_succ, Nat.factorial_succ]
  ring
