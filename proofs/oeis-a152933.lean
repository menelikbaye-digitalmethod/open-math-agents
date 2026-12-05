import OMAStatements.S_oeis_a152933

open OMA.S_oeis_a152933 PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a152933.main := by
  have hs : √4525 ^ 2 = 4525 := Real.sq_sqrt (by norm_num)
  have h0 : √4525 ≠ 0 := by positivity
  have E : ∀ k, a (k + 1) = (9 + 594 / √4525) * ((67 + √4525) / 2) ^ k + (9 - 594 / √4525) * ((67 - √4525) / 2) ^ k := fun k => by
    norm_num [a, RR, SS, lamb, delt, dd, aa, bb, cc, lucR, fibR, Nat.fib_add_two]
    rw [show 2 * ((67 + √4525) * (1 / 2)) - 46 - 21 = √4525 by ring]; field_simp; ring
  have R : ∀ k, a (k + 3) = 67 * a (k + 2) + 9 * a (k + 1) := fun k => by
    rw [E, E, E]
    linear_combination ((9 + 594 / √4525) * ((67 + √4525) / 2) ^ k + (9 - 594 / √4525) * ((67 - √4525) / 2) ^ k) / 4 * hs
  have a1 : a 1 = 18 := by rw [show 1 = 0 + 1 from rfl, E]; ring
  have a2 : a 2 = 1197 := by rw [show 2 = 1 + 1 from rfl, E]; field_simp; ring
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    simpa using R k
  rw [show (1 - 67 * X - 9 * X ^ 2 : ℝ⟦X⟧) = 1 - X ^ 1 * 67 - X ^ 2 * 9 by ring, show (9 * X * (2 - X) : ℝ⟦X⟧) = X ^ 1 * 18 - X ^ 2 * 9 by ring]
  simp only [← map_ofNat (C (R := ℝ))]
  ext (_ | _ | _ | m) <;>
    simp only [mul_sub, mul_one, ← mul_assoc, map_sub, coeff_mul_C, coeff_mul_X_pow', coeff_X_pow, coeff_mk]
  all_goals try (norm_num [a1, a2, show a 0 = 0 from if_pos rfl]; done)
  rw [show m + 1 + 1 + 1 = m + 3 from rfl]; simp; rw [R]; ring
