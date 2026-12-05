import OMAStatements.S_oeis_a114280
import Mathlib

open OMA.S_oeis_a114280

theorem entry_diag (k : ℕ) : entry k k = 1 := by
  unfold entry
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j hjr hj
    have := Finset.mem_range.mp hjr
    rw [Nat.choose_eq_zero_of_lt (show k - j < k by omega), mul_zero]
  · intro h; simp at h

theorem T_zero (k : ℕ) : T k 0 = 1 := by
  unfold T gould
  simp [entry_diag]

open Matrix in
theorem OMA.solution : type_of% @OMA.S_oeis_a114280.main := by
  intro n
  set M := corner n with hM
  have hcol : M *ᵥ (Pi.single 0 1) = fun _ => 1 := by
    funext i
    rw [mulVec_single_one]
    simp [hM, corner, T_zero]
  have hsum : ∑ j : Fin (n + 1), M⁻¹ (Fin.last n) j = (M⁻¹ *ᵥ (fun _ => (1 : ℚ))) (Fin.last n) := by
    simp [mulVec, dotProduct]
  rw [hsum]
  by_cases hu : IsUnit M.det
  · rw [← hcol, mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0; simp
    · rw [Pi.single_apply, if_neg]
      · rw [zero_pow (by omega)]
      · intro h
        have := congrArg Fin.val h
        simp at this
        omega
  · rw [nonsing_inv_apply_not_isUnit _ hu, zero_mulVec]
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · exfalso
      apply hu
      subst h0
      simp [Matrix.det_fin_one, hM, corner, T_zero]
    · rw [zero_pow (by omega)]
      rfl
