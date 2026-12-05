import OMAStatements.S_oeis_a249916

open OMA.S_oeis_a249916 PowerSeries

private theorem K (n : ℕ) :
    (n % 6 = 0 ∧ a n = 2 * (n : ℤ) + 1) ∨ (n % 6 = 1 ∧ a n = 2 * (n : ℤ) - 1) ∨
    (n % 6 = 2 ∧ a n = 2 * (n : ℤ) + 1) ∨ (n % 6 = 3 ∧ a n = 2 * (n : ℤ) + 1) ∨
    (n % 6 = 4 ∧ a n = 2 * (n : ℤ) + 3) ∨ (n % 6 = 5 ∧ a n = 2 * (n : ℤ) + 1) := by
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  rcases n with _ | _ | _ | k
  any_goals simp [a]
  have := ih k (by omega)
  omega

private theorem R (m : ℕ) : a (m + 5) = 2 * a (m + 4) - a (m + 3) - a (m + 2) + 2 * a (m + 1) - a m := by
  simp [a]; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a249916.main := by
  refine ⟨fun n hn => ?_, ?_, fun m => ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    simpa using R m
  · rw [show ((1 - X) ^ 2 * (1 + X ^ 3) : ℤ⟦X⟧) = 1 - X ^ 1 - X ^ 1 + X ^ 2 + X ^ 3 - X ^ 4 - X ^ 4 + X ^ 5 by ring,
      show (1 - X + 4 * X ^ 2 - X ^ 3 + X ^ 4 : ℤ⟦X⟧) = 1 - X + X ^ 2 * 4 - X ^ 3 + X ^ 4 by ring]
    simp only [← map_ofNat (C (R := ℤ))]
    ext (_ | _ | _ | _ | _ | m) <;>
      simp only [mul_sub, mul_add, mul_one, map_add, map_sub, coeff_mul_C, coeff_mul_X_pow', coeff_X_pow, coeff_X, coeff_one, coeff_mk]
    all_goals try (norm_num [a]; done)
    rw [show m + 1 + 1 + 1 + 1 + 1 = m + 5 from rfl]; simp; linarith [R m]
  · split_ifs with h1 h2
    · rcases h1 with h | h
      · rw [show {n | a n = (m : ℤ)} = {(m - 1) / 2, (m + 1) / 2} from Set.ext fun n => by simp; have := K n; omega,
          Set.ncard_pair (by omega)]
      · rw [show {n | a n = (m : ℤ)} = {(m - 3) / 2, (m - 1) / 2} from Set.ext fun n => by simp; have := K n; omega,
          Set.ncard_pair (by omega)]
    · rw [show {n | a n = (m : ℤ)} = {(m - 1) / 2} from Set.ext fun n => by simp; have := K n; omega, Set.ncard_singleton]
    · rw [show {n | a n = (m : ℤ)} = ∅ from Set.ext fun n => by simp; have := K n; omega, Set.ncard_empty]
