import FormalConjectures.Books.BugeaudDistributionModuloOne.Problem10_9

/-! Mahler: each floor of `x * (3 / 2) ^ n` determines the next one for a Z-number, so the first floor
determines the Z-number. Hence there are only countably many. -/

open Int
lemma q {x} (u : IsZNumber x) (n) : ⌊x * (3 / 2) ^ (n + 2)⌋ = (3 * ⌊x * (3 / 2) ^ (n + 1)⌋ + 1) / 2 := by
  have h := u.2 (n + 1) (by simp)
  have k := u.2 (n + 2) (by simp)
  rw [pow_succ _ (n + 1), ← mul_assoc, fract] at *
  generalize x * (3 / 2) ^ (n + 1) = y at *
  have := floor_le y
  have := floor_le (y * (3 / 2))
  have a : (3 * ⌊y⌋ : ℝ) < 2 * ⌊y * (3 / 2)⌋ + 1 := by linarith
  have b : (2 * ⌊y * (3 / 2)⌋ : ℝ) < 3 * ⌊y⌋ + 2 := by linarith
  norm_cast at a b
  omega
theorem OMA.solution : type_of% @Bugeaud09.problem_10_9.variants.measure_zero := by
  refine (Set.countable_of_injective_of_countable_image (f := fun x : ℝ => ⌊x * (3 / 2) ^ 1⌋) (fun a u b v h => ?_) (Set.to_countable _)).measure_zero _
  have e n : ⌊a * (3 / 2) ^ (n + 1)⌋ = ⌊b * (3 / 2) ^ (n + 1)⌋ := by
    induction n with
    | zero => exact h
    | succ n i => rw [q u, q v, i]
  by_contra c
  have d := abs_pos.2 (sub_ne_zero.2 c)
  obtain ⟨n, w⟩ := pow_unbounded_of_one_lt |a - b|⁻¹ (by norm_num : (1 : ℝ) < 3 / 2)
  have z := abs_sub_lt_one_of_floor_eq_floor (e n)
  rw [← sub_mul, abs_mul, abs_of_pos (a := _ ^ _) (by positivity), pow_succ] at z
  rw [inv_lt_iff_one_lt_mul₀ d] at w
  nlinarith
