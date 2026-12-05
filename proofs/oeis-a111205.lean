import OMAStatements.S_oeis_a111205
-- Credit: @joce

open OMA.S_oeis_a111205

theorem OMA.solution : type_of% @OMA.S_oeis_a111205.main := by
  refine Set.infinite_of_forall_exists_gt fun t => ?_
  let r := 3 * t + 4
  have hr : t + 4 ≤ r := by dsimp [r]; omega
  have hs : r ≤ r ^ 2 := by
    simpa [pow_two] using Nat.mul_le_mul_left r (show 1 ≤ r by omega)
  have h₁ : 3 ∣ r ^ 2 + 2 := ⟨3 * t ^ 2 + 8 * t + 6, by dsimp [r]; ring⟩
  have h₂ : 3 ∣ 2 * r + 1 := ⟨2 * t + 3, by dsimp [r]; ring⟩
  refine ⟨r ^ 2 + 2, ⟨by omega, Nat.not_prime_of_dvd_of_lt h₁ (by decide) (by omega),
    r, by omega, by nlinarith, ?_⟩, by omega⟩
  have := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (by omega)) (Nat.dvd_gcd h₁ h₂)
  omega
