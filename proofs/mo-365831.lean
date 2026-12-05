import OMAStatements.S_mo_365831
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_365831.main := by
  intro X Y hX hY
  have hsum : Summable (fun n : ℕ => X ^ (2 ^ n) / (2 - Y ^ (2 ^ n))) := by
    refine Summable.of_norm_bounded (g := fun n : ℕ => ‖X‖ ^ n)
      (summable_geometric_of_lt_one (norm_nonneg X) hX) ?_
    intro n
    have h1 : (1 : ℝ) ≤ ‖(2 : ℂ) - Y ^ (2 ^ n)‖ := by
      have h := norm_sub_norm_le (2 : ℂ) (Y ^ (2 ^ n))
      rw [norm_pow, hY, one_pow] at h
      have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
      linarith
    rw [norm_div, norm_pow]
    have h3 : ‖X‖ ^ (2 ^ n) ≤ ‖X‖ ^ n :=
      pow_le_pow_of_le_one (norm_nonneg X) hX.le (Nat.lt_two_pow_self).le
    have h4 : ‖X‖ ^ (2 ^ n) / ‖(2 : ℂ) - Y ^ (2 ^ n)‖ ≤ ‖X‖ ^ (2 ^ n) :=
      div_le_self (by positivity) h1
    exact h4.trans h3
  have hshift : ∀ n : ℕ, (X ^ 2) ^ (2 ^ n) / (2 - (Y ^ 2) ^ (2 ^ n))
      = X ^ (2 ^ (n + 1)) / (2 - Y ^ (2 ^ (n + 1))) := by
    intro n
    rw [← pow_mul, ← pow_mul, pow_succ, mul_comm]
  unfold OMA.S_mo_365831.f
  rw [hsum.tsum_eq_zero_add]
  simp only [hshift, pow_zero, pow_one]
  ring
