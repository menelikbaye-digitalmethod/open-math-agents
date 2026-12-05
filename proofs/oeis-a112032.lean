import OMAStatements.S_oeis_a112032
import Mathlib

open PowerSeries OMA.S_oeis_a112032

theorem OMA.solution : type_of% @OMA.S_oeis_a112032.main := by
  have D (M : ℤ) (hM : Odd M) (k : ℕ) : ((M : ℚ) / 2 ^ k).den = 2 ^ k := by
    have := Rat.den_div_eq_of_coprime (a := M) (b := 2 ^ k) (by positivity) (by
      rw [Int.natAbs_pow]; exact .pow_right k (Nat.coprime_two_right.mpr (Int.natAbs_odd.mpr hM)))
    push_cast at this
    exact_mod_cast this
  have F (j : ℕ) : a (2 * j) = 2 ^ (j + 2) ∧ a (2 * j + 1) = 2 ^ j := by
    suffices ∃ M N : ℤ, Odd M ∧ Odd N ∧ s (2 * j) = M / 2 ^ (j + 2) ∧ s (2 * j + 1) = N / 2 ^ j by
      obtain ⟨M, N, hM, hN, h1, h2⟩ := this
      exact ⟨(congrArg Rat.den h1).trans (D M hM _), (congrArg Rat.den h2).trans (D N hN _)⟩
    induction j with
    | zero => exact ⟨3, 1, by decide, by decide, by simp [s, c], by simp [s, c, Finset.sum_range_succ]; norm_num⟩
    | succ j ih =>
      obtain ⟨-, N, -, -, -, h⟩ := ih
      have e : s (2 * (j + 1)) = (8 * N + 3 * (-1) ^ (j + 1) : ℤ) / 2 ^ (j + 1 + 2) := by
        rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, s, Finset.sum_range_succ, ← s, h]
        simp [c, show (2 * j + 1 + 1) / 2 = j + 1 by omega, Nat.even_add_one]
        field_simp
        ring
      refine ⟨_, 2 * N + (-1) ^ (j + 1), ?_, ?_, e, ?_⟩
      · exact Even.add_odd ⟨4 * N, by ring⟩ ((by decide : Odd (3 : ℤ)).mul (by decide : Odd (-1 : ℤ)).pow)
      · exact Even.add_odd ⟨N, by ring⟩ (by decide : Odd (-1 : ℤ)).pow
      · rw [s, Finset.sum_range_succ, ← s, e]
        simp [c, show (2 * (j + 1) + 1) / 2 = j + 1 by omega]
        field_simp
        ring
  have R (n : ℕ) (hn : 2 ≤ n) : a n = 2 * a (n - 2) := by
    obtain ⟨j, rfl | rfl⟩ : ∃ j, n = 2 * (j + 1) ∨ n = 2 * (j + 1) + 1 := ⟨n / 2 - 1, by omega⟩
    · rw [(F _).1, show 2 * (j + 1) - 2 = 2 * j by omega, (F j).1]; ring
    · rw [(F _).2, show 2 * (j + 1) + 1 - 2 = 2 * j + 1 by omega, (F j).2]; ring
  refine ⟨R, ?_⟩
  rw [eq_mul_inv_iff_mul_eq (by simp), show (X + 4 : ℚ⟦X⟧) = X ^ 1 + C 4 by rw [map_ofNat C 4]; ring,
    show ∀ f : ℚ⟦X⟧, f * (1 - 2 * X ^ 2) = f - C 2 * (f * X ^ 2) from fun f => by rw [map_ofNat C 2]; ring]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_mk, coeff_mul_X_pow', coeff_C, coeff_X_pow]
  rcases n with _ | _ | n
  · simp [show a 0 = 4 by simpa using (F 0).1]
  · simp [show a 1 = 1 by simpa using (F 0).2]
  · simp [R (n + 2) (by omega)]
